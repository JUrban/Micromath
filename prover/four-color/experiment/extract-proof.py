#!/usr/bin/env python3
"""Extract a completed checkpoint journal into one uncompressed Micromath proof.

Uses complete.json order, checks compressed hashes and decompressed lengths,
and streams with bounded memory. Extraction is not a logical proof check.
"""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

_spec = importlib.util.spec_from_file_location('checkpoint_journal', Path(__file__).with_name('checkpoint-journal.py'))
_journal = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_journal)


def digest(path):
    value = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(block)
    return value.hexdigest()


def manifest(directory):
    path = directory / 'complete.json'
    try:
        value = json.loads(path.read_text())
    except json.JSONDecodeError as error:
        raise ValueError(f'invalid {path}: {error.msg}') from None
    if not isinstance(value, dict) or value.get('checked') is not True:
        raise ValueError(f'{path} does not record a completed, checked run')
    rows = value.get('chunks')
    total = value.get('bytes')
    if type(total) is not int or total <= 0 or not isinstance(rows, list) or not rows:
        raise ValueError(f'invalid byte count or chunk list in {path}')
    seen = set()
    for row in rows:
        if not isinstance(row, dict):
            raise ValueError(f'invalid chunk entry in {path}')
        name = row.get('name')
        if (not isinstance(name, str) or not name or Path(name).name != name
                or name in ('.', '..') or name in seen):
            raise ValueError(f'unsafe or duplicate chunk name in {path}: {name!r}')
        seen.add(name)
        if type(row.get('bytes')) is not int or row['bytes'] <= 0:
            raise ValueError(f'invalid byte count for {name}')
        if not isinstance(row.get('sha256'), str) or not re.fullmatch('[0-9a-f]{64}', row['sha256']):
            raise ValueError(f'invalid SHA-256 for {name}')
        chunk = directory / name
        if chunk.is_symlink() or not chunk.is_file():
            raise ValueError(f'checkpoint chunk missing or not a regular file: {chunk}')
    if sum(row['bytes'] for row in rows) != total:
        raise ValueError(f'chunk byte counts do not add up in {path}')
    if value.get('version') == 2:
        _journal.verify_chunks(directory, rows, total, value['stored_bytes'])
        _journal.verify_prefix(directory, value['prefix_sha256'], value['identity'])
    return value


def extract(directory, output):
    directory = Path(directory).resolve()
    output = Path(output).absolute()
    # Share the producer's lock, without opening Journal (which mutates state).
    with (directory / '.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError('checkpoint journal is in use; wait for the run to finish') from None
        data = manifest(directory)
        if output.exists() or output.is_symlink():
            raise FileExistsError(f'refusing to overwrite {output}')
        sha = hashlib.sha256()
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode='wb', prefix='.' + output.name + '.',
                                             suffix='.part', dir=output.parent, delete=False) as stream:
                temporary = Path(stream.name)
                for row in data['chunks']:
                    chunk = directory / row['name']
                    if digest(chunk) != row['sha256']:
                        raise ValueError(f'checkpoint chunk SHA-256 mismatch: {chunk}')
                    # stderr is inherited so zstd's actual diagnostic is visible.
                    process = subprocess.Popen(['zstd', '-q', '-d', '-c', '--', str(chunk)],
                                               stdout=subprocess.PIPE)
                    count = 0
                    try:
                        while block := process.stdout.read(256 * 1024):
                            count += len(block)
                            if count > row['bytes']:
                                raise ValueError(f'decompressed chunk exceeds recorded size: {chunk}')
                            stream.write(block)
                            sha.update(block)
                        if process.wait():
                            raise ValueError(f'zstd could not decompress {chunk}')
                        if count != row['bytes']:
                            raise ValueError(f'decompressed chunk size mismatch: {chunk}')
                    finally:
                        if process.poll() is None:
                            process.kill()
                        process.stdout.close()
                        process.wait()
                stream.flush()
                os.fsync(stream.fileno())
            if data.get('version') == 2 and sha.hexdigest() != data['sha256']:
                raise ValueError('reconstructed proof SHA-256 mismatch')
            # Atomic, no-overwrite publication, including if another process
            # creates output while we are extracting. No second full-size copy.
            os.link(temporary, output)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
        return dict(file=str(output), bytes=data['bytes'], sha256=sha.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='checkpoint directory containing complete.json')
    parser.add_argument('-o', '--output', type=Path, required=True, help='new uncompressed .ump file; never overwritten')
    args = parser.parse_args()
    result = extract(args.directory, args.output)
    print(f'Written {result["file"]}: {result["bytes"]:,} bytes\nSHA-256: {result["sha256"]}')


if __name__ == '__main__':
    spec = importlib.util.spec_from_file_location('cli_errors', Path(__file__).with_name('cli-errors.py'))
    cli = importlib.util.module_from_spec(spec); spec.loader.exec_module(cli)
    cli.main(main)
