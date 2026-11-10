"""Ignored certificate CNF is scanned with bounded memory and full lexing."""
from pathlib import Path
import resource
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (128*1024**2,)*2)

with tempfile.TemporaryDirectory(prefix='micromath-certificate-reader-') as directory:
    path = Path(directory)/'certificate.sexp'
    def read(mode='certificate', ok=True):
        p = subprocess.run([root/'build/tests/test-certificate-reader', mode, path],
                           capture_output=True, text=True, preexec_fn=limits)
        assert (p.returncode == 0) == ok, (mode, p.stdout, p.stderr)
        return p.stdout if ok else p.stderr

    path.write_text('(primo-conflicts (cnf (clause p)) (conflicts))')
    assert read('both') == '10\n7\n10\n'
    for head in ('|cnf|', '"cnf"'):
        path.write_text(f'(primo-conflicts ({head} (clause p)) (conflicts))')
        assert read('both') == '10\n10\n10\n'
    path.write_text('(primo-conflicts (cnf (clause p)) (cnf (clause q)) (conflicts))')
    assert read() == '9\n'  # Keep both headers so the caller rejects duplicates.
    path.write_text('(primo-conflicts (conflicts (cnf (clause p))))')
    full, selected, again = read('both').splitlines()
    assert full == selected == again  # Only the direct CNF section is ignored.
    path.write_text('(primo-conflicts (cnf ; ) ignored comment\n (clause |a(b)| "a""b)")) (conflicts))')
    assert read() == '7\n'
    for body, error in [
        ('(clause p)', 'unclosed expression'),
        ('|unfinished', 'unclosed quoted token'),
        ('"unfinished', 'unclosed quoted token'),
        ('|a\\b|', 'backslash in quoted identifier'),
        ('\x00', 'NUL byte'),
        ('('*514+'p'+')'*514, 'nesting exceeds 512'),
    ]:
        path.write_text('(primo-conflicts (cnf '+body)
        assert error in read(ok=False)
    with path.open('w') as f:
        f.write('(primo-conflicts (cnf\n')
        for _ in range(500):
            f.write('(clause (or p q))\n'*1000)
        f.write(') (conflicts))\n')
    assert read() == '7\n'
    assert 'out of memory' in read('full', ok=False)
print('Certificate reader: 500k clauses under 128 MiB; lexical errors, scope and ordinary reads checked')
