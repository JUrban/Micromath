"""Bounded fixture extraction preserves the source table representation."""
import importlib.util
import io
from pathlib import Path

HERE=Path(__file__).resolve().parents[1]/'prover/four-color/experiment'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result)
    return result

diagnostic=module('analyze-charge-cancellation')
parts=module('parts-input')
encoded='s p l 2 p n 1 n 2 p n 3 n 4 n 0'
value=diagnostic.ArchiveReader(io.StringIO(encoded)).value()
assert parts.encode(value)==encoded
reader=diagnostic.ArchiveReader(io.StringIO(encoded+' n 7'))
assert reader.value(False) is None and reader.value()==7
print('Diagnostic extraction preserves canonical source tables and skip boundaries.')
