"""Registry completeness and isolated recompilation using the real Make rules."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

root=Path(__file__).resolve().parents[1]
registry=(root/'definitions/jordan/catalogue.h').read_text()
ids=re.findall(r'^JORDAN_CHALLENGE\((\w+)\)$',registry,re.M)
assert len(ids)==len(set(ids)) and ids
bodies=[]
for path in (root/'definitions/jordan').glob('*.c'):
    text=path.read_text()
    bodies+=re.findall(r'^JORDAN_(?:BINDER_)?LAW\([\s\S]*?,\s*(\w+)\);$',text,re.M)
    assert '#include "prover/' not in text and not re.search(r'#include\s+".*\.c"',text),path
assert len(bodies)==len(set(bodies))==len(ids) and set(bodies)==set(ids)
assert '#include "prover/' not in (root/'definitions/jordan/internal.h').read_text()

with tempfile.TemporaryDirectory(prefix='jordan-modules-') as temp:
    tree=Path(temp)
    for directory in ['tools','tests','definitions/jordan']:(tree/directory).mkdir(parents=True)
    for path in ['Makefile','tools/build-flags.mk']:shutil.copyfile(root/path,tree/path)
    (tree/'tests/Makefile').write_text('''fixture: $(JORDAN_DEFINITIONS) build/main.o
\t$(CC) $(CFLAGS) $^ -o $@
''')
    (tree/'definitions/jordan/catalogue.h').write_text('#define FIRST 1\n')
    (tree/'definitions/jordan.c').write_text('#include "jordan/catalogue.h"\nint order(void) {return FIRST;}\n')
    (tree/'definitions/jordan/a.c').write_text('int a(void) {return 1;}\n')
    (tree/'definitions/jordan/b.c').write_text('int b(void) {return 2;}\n')
    (tree/'main.c').write_text('int a(void),b(void),order(void);int main(void) {return a()+b()+order()==4?0:1;}\n')
    objects=['build/definitions/jordan.o','build/definitions/jordan/a.o','build/definitions/jordan/b.o','build/main.o']
    def build():
        p=subprocess.run(['make','-j2','fixture'],cwd=tree,capture_output=True,text=True)
        assert p.returncode==0,(p.stdout,p.stderr)
        return {n:(tree/n).stat().st_mtime_ns for n in objects}
    def edit(path):
        time.sleep(.01)
        with (tree/path).open('a') as f:f.write('/* edit */\n')
    original=build()
    assert subprocess.run([str(tree/'fixture')]).returncode==0
    assert build()==original
    edit('definitions/jordan/a.c');local=build()
    assert {n for n in objects if local[n]!=original[n]}=={'build/definitions/jordan/a.o'}
    edit('definitions/jordan/catalogue.h');catalogue=build()
    assert {n for n in objects if catalogue[n]!=local[n]}=={'build/definitions/jordan.o'}
    (tree/'definitions/jordan/new.c').write_text('int new_statement(void) {return 3;}\n')
    assert build()==catalogue and (tree/'build/definitions/jordan/new.o').exists()
print('Jordan modules: complete registry, unchanged units on local edits, registry isolation and new module discovery passed')
