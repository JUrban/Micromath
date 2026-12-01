"""Durable proof-prefix journal for producer checkpoints (never proof evidence).

Frames are independent zstd streams. A state becomes resumable only when all
preceding bytes and the state files have been hashed, fsynced and committed.
Both unchanged checkers replay the journal from the original challenge.
"""
import hashlib
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import uuid


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''): h.update(block)
    return h.hexdigest()


def sync(path):
    fd = os.open(path, os.O_RDONLY)
    try: os.fsync(fd)
    finally: os.close(fd)


def atomic(path, value):
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('w') as f:
        json.dump(value, f, indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
    temporary.replace(path); sync(path.parent)

STATE_PARTS = ('kernel.zst', 'theory.zst', 'record.zst', 'consumers.zst', 'lemmas.zst')

# The M8 provider fix changes lemma keys only. The optional exporter change
# adds a bounded test entry point, with no change to production handle layout.
PROVIDER_SOURCE = 'prover/four-color/experiment/structure-proof.cpp'
EXPORTER_SOURCE = 'prover/four-color/experiment/flip-certificate.cpp'
STAGE2_SOURCE_EDITS = {
    PROVIDER_SOURCE: ('201fa5458dac28749d198d9405dc03061584c50e0007d716c31a6d9db291e793',
                      'bbfa7bd9a285e5d61a59abd2e22441b5f02de184138321e5a912230f3d2fbb60'),
    EXPORTER_SOURCE: ('56d8f8d16e9d17b03d2e9b1855bcf1887a510111096048d1d77640617cece7d6',
                      '0044d3570e266202e4bff108713b451f699f989beac7cc9cb0b0b12c447de461'),
}


def stage2_provider_predecessor(latest, old_inventory, current_sources):
    def native(sources):
        return {name: row['sha256'] for name, row in sources.items()
                if name == 'Makefile' or Path(name).suffix in ('.c', '.h', '.cpp', '.inc')}

    if latest.get('version') != 2 or latest.get('stage') != 2:
        raise ValueError('the provider fix can resume only a version-2 stage-2 checkpoint')
    producer = old_inventory['binaries']['build/four-color/flip-certificate']['sha256']
    if latest.get('identity', {}).get('producer_sha256') != producer:
        raise ValueError('the stage-2 producer does not match the previous run inventory')
    old, new = native(old_inventory['sources']), native(current_sources)
    changed = {name: (old.get(name), new.get(name)) for name in old.keys() | new.keys()
               if old.get(name) != new.get(name)}
    unsupported = {name for name, pair in changed.items() if pair != STAGE2_SOURCE_EDITS.get(name)}
    if changed.get(PROVIDER_SOURCE) != STAGE2_SOURCE_EDITS[PROVIDER_SOURCE]:
        unsupported.add(PROVIDER_SOURCE)
    if unsupported:
        shown = ', '.join(sorted(unsupported)[:6])
        raise ValueError('the stage-2 provider fix requires the audited native source changes; unexpected: ' + shown)
    return producer


def verify_chunks(directory, rows, total, stored):
    offset = compressed = 0
    names = set()
    for row in rows:
        name = row['name']
        if (not re.fullmatch(r'chunk-[0-9a-f]{32}\.zst', name) or name in names
                or row['offset'] != offset or type(row['bytes']) is not int or row['bytes'] <= 0):
            raise ValueError('invalid checkpoint chunk order or offset')
        names.add(name)
        path = directory / name
        if path.is_symlink() or not path.is_file() or path.stat().st_size != row['stored_bytes']:
            raise ValueError(f'checkpoint artifact missing or changed: {name}')
        offset += row['bytes']
        compressed += row['stored_bytes']
    if offset != total or compressed != stored:
        raise ValueError('checkpoint journal length mismatch')


def state_directory(directory, value):
    stage, name = value['stage'], value['directory']
    if type(stage) is not int or not 0 <= stage <= 10 or not re.fullmatch(fr'stage-{stage}-[0-9]+', name):
        raise ValueError('invalid producer checkpoint directory or stage')
    state = directory / name
    if state.is_symlink() or not state.is_dir():
        raise ValueError('checkpoint state directory missing or changed')
    return state


def verify_prefix(directory, expected, identity):
    prefix = directory / 'prefix.umd'
    if (prefix.is_symlink() or not prefix.is_file() or digest(prefix) != expected
            or (identity and identity.get('challenge_sha256', expected) != expected)):
        raise ValueError('checkpoint original challenge changed')


class Journal:
    frame_limit = 64 * 1024**2

    def __init__(self, directory, resume=False, identity=None, prefix=None, stage2_predecessor=None):
        self.directory = Path(directory).resolve()
        self.directory.mkdir(parents=True, exist_ok=True)
        self.lock = (self.directory / '.lock').open('a')
        try: fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            self.lock.close()
            raise ValueError('checkpoint journal is already in use') from None
        self.latest = None
        self.chunks = []
        self.committed = 0
        self.total = 0
        self.process = self.output = self.path = None
        self.frame_bytes = 0
        self.identity = identity
        self.prefix = Path(prefix) if prefix else None
        latest = self.directory / 'latest.json'
        if resume:
            if not latest.is_file(): raise ValueError('no committed proof checkpoint; use --reuse-inputs for this old run')
            self.latest = json.loads(latest.read_text())
            if self.latest.get('version') != 2:
                raise ValueError('unsupported producer checkpoint version; use --reuse-inputs')
            if self.latest.get('identity') != identity:
                if (not stage2_predecessor or self.latest['stage'] != 2 or
                        self.latest.get('identity') != dict(identity, producer_sha256=stage2_predecessor)):
                    raise ValueError('checkpoint inputs or export settings changed')
            self.chunks = list(self.latest['chunks'])
            self.committed = len(self.chunks)
            self.total = self.latest['bytes']
            verify_chunks(self.directory, self.chunks, self.total, self.latest['stored_bytes'])
            verify_prefix(self.directory, self.latest['prefix_sha256'], identity)
            state = state_directory(self.directory, self.latest)
            if sorted(r['name'] for r in self.latest['state_files']) != sorted(
                    state.name + '/' + part for part in STATE_PARTS):
                raise ValueError('checkpoint state does not belong to the committed stage')
            for row in self.chunks: self.verify(row)
            for row in self.latest['state_files']: self.verify(row, nested=True)
            for row in self.latest.get('reports', []):
                report_dir = state / 'reports'
                if report_dir.is_symlink() or Path(row['name']).parent != Path(state.name) / 'reports':
                    raise ValueError('checkpoint report does not belong to the committed stage')
                self.verify(row, nested=True)
                if self.prefix:
                    suffix = row['suffix']
                    if not suffix.startswith(('.', '-')) or Path(suffix).name != suffix:
                        raise ValueError('invalid checkpoint report suffix')
                    shutil.copyfile(self.directory / row['name'], Path(str(self.prefix) + suffix))
        elif latest.exists() or any(p.name!='.lock' for p in self.directory.iterdir()):
            raise ValueError('checkpoint directory is not empty; use resume or a fresh directory')
        # Only artifacts owned by this journal, not user inputs. Uncommitted
        # output is unusable without a matching producer state.
        keep = {r['name'] for r in self.chunks}
        for path in self.directory.glob('chunk-*'):
            if path.name not in keep: path.unlink()
        (self.directory / 'pending.json').unlink(missing_ok=True)
        (self.directory / 'complete.json').unlink(missing_ok=True)
        self.previous = None
        old = self.directory / 'previous.json'
        if old.exists(): self.previous = json.loads(old.read_text())
        states = {m['directory'] for m in (self.latest, self.previous) if m}
        for path in self.directory.glob('stage-*'):
            if path.name not in states and path.is_dir(): shutil.rmtree(path)

    def verify(self, row, nested=False):
        name = Path(row['name'])
        if name.is_absolute() or '..' in name.parts or (not nested and len(name.parts) != 1):
            raise ValueError('invalid checkpoint artifact path')
        path = self.directory / name
        if path.is_symlink() or not path.is_file() or digest(path) != row['sha256']:
            raise ValueError(f'checkpoint artifact missing or changed: {name}')

    def environment(self):
        result = {'MM4CT_CHECKPOINT_DIR': str(self.directory)}
        if self.latest:
            result.update(MM4CT_RESUME_STATE=str(self.directory / self.latest['directory']),
                          MM4CT_RESUME_STAGE=str(self.latest['stage']),
                          MM4CT_RESUME_BYTES=str(self.latest['bytes']))
        return result

    def replay(self):
        for row in self.chunks[:self.committed]:
            p = subprocess.Popen(['zstd', '-q', '-d', '-c', str(self.directory / row['name'])], stdout=subprocess.PIPE)
            count = 0
            try:
                for block in iter(lambda: p.stdout.read(256 * 1024), b''):
                    count += len(block); yield block
                if p.wait() or count != row['bytes']: raise ValueError('damaged checkpoint proof frame')
            finally:
                p.stdout.close()
                if p.poll() is None: p.kill()
                p.wait()

    def _open(self):
        self.path = self.directory / ('chunk-' + uuid.uuid4().hex + '.zst.part')
        self.output = self.path.open('wb')
        self.process = subprocess.Popen(['zstd', '-q', '-3', '-c'], stdin=subprocess.PIPE, stdout=self.output)
        self.frame_bytes = 0

    def _finish(self):
        if not self.process: return
        self.process.stdin.close()
        status = self.process.wait(); self.process = None
        self.output.flush(); os.fsync(self.output.fileno()); self.output.close(); self.output = None
        if status: raise RuntimeError(f'checkpoint compression failed ({status})')
        final = self.path.with_suffix(''); self.path.replace(final); self.path = None
        self.chunks.append(dict(name=final.name, offset=self.total - self.frame_bytes,
                                bytes=self.frame_bytes, stored_bytes=final.stat().st_size,
                                sha256=digest(final)))
        self.frame_bytes = 0

    def write(self, data):
        while data:
            if not self.process: self._open()
            n = min(len(data), self.frame_limit - self.frame_bytes)
            self.process.stdin.write(data[:n]); self.frame_bytes += n; self.total += n; data = data[n:]
            if self.frame_bytes == self.frame_limit: self._finish()

    def commit_ready(self):
        pending = self.directory / 'pending.json'
        if not pending.exists(): return
        value = json.loads(pending.read_text())
        if value['bytes'] > self.total: return
        if value['bytes'] != self.total: raise ValueError('producer checkpoint is not at the journal boundary')
        state = state_directory(self.directory, value)
        name = state.name
        if self.latest and value['stage'] <= self.latest['stage']:
            raise ValueError('producer checkpoint stage did not advance')
        self._finish()
        files = []
        for part in STATE_PARTS:
            path = state / part
            files.append(dict(name=name + '/' + part, sha256=digest(path)))
        reports = []
        if self.prefix:
            report_dir = self.directory / name / 'reports'; report_dir.mkdir()
            # Small diagnostic reports are needed to assemble the final summary
            # after the original temporary directory has disappeared.
            for source in self.prefix.parent.glob(self.prefix.name + '*'):
                if not source.is_file() or source.is_symlink(): continue
                suffix = source.name[len(self.prefix.name):]
                if not suffix.endswith(('.json', '.assumptions', '-assumptions', '.proved-laws.tsv')): continue
                if source.stat().st_size > 16 * 1024**2: raise ValueError('unexpectedly large checkpoint report')
                target = report_dir / source.name; shutil.copyfile(source, target); sync(target)
                reports.append(dict(name=str(target.relative_to(self.directory)), suffix=suffix, sha256=digest(target)))
            sync(report_dir)
            sync(report_dir.parent)
        sync(self.directory / 'prefix.umd')
        value.update(version=2, chunks=list(self.chunks), state_files=files,
                     stored_bytes=sum(row['stored_bytes'] for row in self.chunks),
                     reports=reports, identity=self.identity,
                     prefix_sha256=digest(self.directory / 'prefix.umd'),
                     scope='Untrusted producer state; only final replay from the original prefix proves the challenge.')
        if self.latest: atomic(self.directory / 'previous.json', self.latest)
        atomic(self.directory / 'latest.json', value)
        self.previous, self.latest = self.latest, value
        self.committed = len(self.chunks)
        pending.unlink()
        accepted = self.directory / name / 'accepted'
        with accepted.open('w') as f: f.write('durable\n'); f.flush(); os.fsync(f.fileno())
        sync(accepted.parent)
        keep = {m['directory'] for m in (self.latest, self.previous) if m}
        for path in self.directory.glob('stage-*'):
            if path.name not in keep and path.is_dir(): shutil.rmtree(path)
        print(f'Proof checkpoint committed: stage {value["stage"]}, {self.total:,} bytes', flush=True)

    def finish(self, sha256):
        self._finish()
        stored = sum(row['stored_bytes'] for row in self.chunks)
        prefix = digest(self.directory / 'prefix.umd')
        verify_prefix(self.directory, prefix, self.identity)
        atomic(self.directory / 'complete.json', dict(
            version=2, bytes=self.total, stored_bytes=stored, chunks=self.chunks, checked=True,
            sha256=sha256, prefix_sha256=prefix, identity=self.identity,
            stage=self.latest['stage'] if self.latest else None))
        return stored

    def close(self, success=False):
        if success:
            self.lock.close()
            return
        if self.process:
            self.process.kill()
            try: self.process.stdin.close()
            except BrokenPipeError: pass
            self.process.wait(); self.process = None
        if self.output: self.output.close(); self.output = None
        if self.path: self.path.unlink(missing_ok=True); self.path = None
        for row in self.chunks[self.committed:]: (self.directory / row['name']).unlink(missing_ok=True)
        self.lock.close()
