"""Compact command-line failures; full diagnostics are opt-in or saved to disk."""
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback


class ReportedFailure(Exception):
    """A child CLI already printed the cause; do not repeat it at each layer."""


def run(command, **kwargs):
    result = subprocess.run(list(map(str, command)), **kwargs)
    if result.returncode:
        if result.returncode < 0:
            print(f'error: {Path(str(command[0])).name} terminated by signal '
                  f'{-result.returncode}', file=sys.stderr)
        raise ReportedFailure()


def main(callback):
    try:
        callback()
    except ReportedFailure:
        raise SystemExit(1) from None
    except Exception as error:
        if os.environ.get('UM4CT_DEBUG') == '1':
            raise
        # Detailed tracebacks can contain enormous argv lists. Keep them out of
        # the terminal, but retain one in an existing run directory for debugging.
        saved = None
        if '--output' in sys.argv:
            index = sys.argv.index('--output') + 1
            if index < len(sys.argv) and Path(sys.argv[index]).is_dir():
                saved = Path(sys.argv[index]) / 'error-details.txt'
                try:
                    saved.write_text(traceback.format_exc())
                except OSError:
                    saved = None
        if isinstance(error, subprocess.CalledProcessError):
            command = error.cmd
            program = command[0] if isinstance(command, (list, tuple)) else command
            message = f'{program} failed (exit {error.returncode})'
        elif isinstance(error, json.JSONDecodeError):
            message = f'invalid JSON: {error.msg} at line {error.lineno}, column {error.colno}'
        else:
            message = str(error) or type(error).__name__
        print('error: ' + message, file=sys.stderr)
        # Native failures already identify their log. Show a bounded tail so
        # the actual exporter error is visible without another manual command.
        if '; see ' in message:
            path = Path(message.rsplit('; see ', 1)[1])
            try:
                with path.open('rb') as stream:
                    stream.seek(0, 2)
                    stream.seek(max(0, stream.tell() - 4096))
                    lines = stream.read().decode(errors='replace').splitlines()[-8:]
                print('Last log lines:\n' + '\n'.join('  ' + line[:500] for line in lines), file=sys.stderr)
            except OSError:
                pass
        if saved:
            print(f'Details: {saved}', file=sys.stderr)
        else:
            print('Set UM4CT_DEBUG=1 for a Python traceback.', file=sys.stderr)
        raise SystemExit(1) from None
