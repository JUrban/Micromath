"""Small provenance records and temporary-file retention for 4CT runs.

These records are diagnostics, never mathematical evidence. The proof still
checks every supplied computational witness against the fixed prefix.
"""
import hashlib
from contextlib import contextmanager
import json
import multiprocessing
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'build/four-color'


def workspace_limit():
    limit=int(os.environ.get('UM4CT_WORKSPACE_MIB','4096'))*1024**2
    if limit<=0:raise ValueError('positive workspace limit required')
    return limit


def workspace_usage(directory=ROOT):
    """Allocated bytes, tolerating only files removed during du's traversal.

    Concurrent TemporaryDirectory cleanup can make GNU du return 1 despite
    producing its size summary. Keep that summary (and enforce its limit),
    but never suppress unreadable directories, I/O errors or a missing root.
    Explicit units/locale make this independent of the server environment.
    """
    directory=Path(directory)
    directory.stat() # A missing workspace itself is not a cleanup race.
    result=subprocess.run(['du','-sk','--',directory],capture_output=True,text=True,
                          timeout=30,env=dict(os.environ,LC_ALL='C'))
    directory.stat()
    diagnostics=result.stderr.splitlines()
    vanished=(result.returncode==1 and bool(diagnostics) and all(
        line.startswith(('du: cannot access ', 'du: cannot read directory '))
        and line.endswith(': No such file or directory') for line in diagnostics))
    if result.returncode and not vanished:
        raise RuntimeError('cannot measure workspace usage: '+result.stderr.strip())
    fields=result.stdout.split()
    if not fields or not fields[0].isdigit():
        raise RuntimeError('cannot measure workspace usage: missing du summary')
    return int(fields[0])*1024


@contextmanager
def workspace_guard(directory=ROOT, *, limit_bytes=None, interval=1.0):
    """Interrupt preparation before accumulated files exhaust the workspace.

    The default 4 GiB stop leaves 1 GiB below the local workspace ceiling for
    writes between polls. This is a watchdog, not a filesystem quota. A server
    run can set UM4CT_WORKSPACE_MIB explicitly. Interrupted child wrappers must
    reap their process groups; the surrounding TemporaryDirectory then cleans
    the run's files. Sources are never removed by this guard.
    """
    if limit_bytes is None:
        limit_bytes=workspace_limit()
    if limit_bytes<=0 or interval<=0:raise ValueError('positive workspace limit and polling interval required')
    def check():
        used=workspace_usage(directory)
        if used>limit_bytes:
            raise RuntimeError(f'workspace limit exceeded: {used} bytes > {limit_bytes}; prune generated artifacts or use a larger server workspace')
    check()
    # Use a process, not a thread: exporter wrappers use preexec_fn to apply
    # resource limits, which must not fork from a multithreaded Python parent.
    context=multiprocessing.get_context('fork')
    stop=context.Event();receive,send=context.Pipe(duplex=False);parent=os.getpid()
    def watch():
        while not stop.wait(interval):
            try:check()
            except Exception as error:
                send.send(str(error))
                if not stop.is_set():os.kill(parent,signal.SIGINT)
                return
    worker=context.Process(target=watch,daemon=True);worker.start();send.close()
    try:
        yield
    except KeyboardInterrupt:
        if receive.poll():raise RuntimeError(receive.recv()) from None
        raise
    finally:
        stop.set();worker.join();receive.close()


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def files(paths):
    return {str(name): dict(bytes=path.stat().st_size, sha256=digest(path))
            for name, path in paths.items()}


def verify_reference(directory=BASE / 'reference',
                     pins=ROOT / 'prover/four-color/data/reference.sha256'):
    result = {}
    for line in pins.read_text().splitlines():
        expected, name = line.split()
        if Path(name).name != name:
            raise ValueError('invalid reference filename: ' + name)
        actual = digest(directory / name)
        if actual != expected:
            raise ValueError('reference checksum mismatch: ' + name)
        result[name] = actual
    return result


def retain(directory, paths):
    """Discard only this run's generated files; keep exact future replay inputs."""
    keep = {path.resolve() for path in paths}
    if any(path.parent != directory.resolve() or not path.is_file() for path in keep):
        raise ValueError('retained input must be an existing file in the case directory')
    removed = 0
    for path in directory.iterdir():
        if path.resolve() in keep:
            continue
        if path.is_dir() and not path.is_symlink():
            removed += sum(p.stat().st_size for p in path.rglob('*') if p.is_file())
            shutil.rmtree(path)
        else:
            removed += path.lstat().st_size
            path.unlink()
    return dict(retained_bytes=sum(path.stat().st_size for path in keep),
                discarded_bytes=removed)


def source_inventory(root=ROOT):
    # Include uncommitted and new source files: a git revision alone does not
    # identify this working tree. Avoid external checkouts and generated data.
    # Enumerate the source directories directly: bundles have no Git, and a
    # bundle unpacked inside an ignored directory of another repository must
    # not accidentally receive an empty source fingerprint from git ls-files.
    candidates=[p for p in root.iterdir() if p.is_file()]
    for base in ('definitions','prover','sat'):
        for directory,dirs,files_here in os.walk(root/base):
            dirs[:]=[d for d in dirs if d not in ('.git','build','cadical','__pycache__')]
            candidates.extend(Path(directory)/name for name in files_here)
    names=b'\0'.join(str(p.relative_to(root)).encode() for p in candidates)
    sources = {}
    for raw in set(names.split(b'\0')):
        if not raw:
            continue
        name = raw.decode(); path = root / name
        if (path.is_file() and path.suffix in ('.c', '.h', '.cpp', '.inc', '.py')
                and (len(path.relative_to(root).parts) == 1 or
                     name.startswith(('definitions/', 'prover/', 'sat/')))
                and not name.startswith('sat/cadical/')):
            sources[name] = path
    sources['Makefile'] = root / 'Makefile'
    return files(dict(sorted(sources.items())))


def write(output, command, *, reference=False):
    binaries = [BASE / 'flip-certificate', BASE / 'bulk', BASE / 'swap-cost', BASE / 'family-blocks',
                ROOT / 'sat/cadical/build/cadical', ROOT / 'check-solution',
                BASE / 'independent-check']
    binaries += [BASE/name for name in ('quiz-search.so','host-preparation.so') if (BASE/name).is_file()]
    result = dict(command=list(map(str, command)), cwd=str(ROOT), python=sys.version,
                  binaries=files({str(p.relative_to(ROOT)): p for p in binaries}),
                  native_environment={key:value for key,value in sorted(os.environ.items())
                                      if key.startswith('UM4CT_') or key.startswith('MICROMATH_PROOF_WINDOW_')},
                  scope='Run provenance only; not proof evidence')
    if reference:
        result['reference'] = verify_reference()
    result['sources'] = source_inventory()
    # This describes rebuilding now, not an assertion about historical flags
    # used for the existing executable. Exact binary hashes above are decisive.
    plan = subprocess.check_output(['make', '-n', '-B', 'four-color-replay-tools'], cwd=ROOT)
    (output / 'rebuild-commands.txt').write_bytes(plan)
    result['rebuild_commands'] = dict(sha256=hashlib.sha256(plan).hexdigest(),
        scope='Current Make configuration; existing binary build flags are not attested')
    (output / 'run-inventory.json').write_text(json.dumps(result, indent=2) + '\n')


def finish(output):
    """Pin the retained prefix, assumption bodies and checked-result reports."""
    paths = {path.name: path for path in output.iterdir()
             if path.is_file() and (path.name in ('challenge.umd', 'summary.json',
                'prepared-inputs.json', 'run-inventory.json', 'stream-resources.json')
                or path.name.endswith('.assumptions'))}
    (output / 'result-files.json').write_text(json.dumps(files(paths), indent=2) + '\n')
