"""Bounded, inert archives of untrusted presentation witnesses (never proofs)."""
import gzip
import hashlib
import importlib.util
import json
from contextlib import nullcontext
from pathlib import Path

HEADER='UM4CT-SCOPED-PRESENTATION-1'
_spec=importlib.util.spec_from_file_location('archive_host',Path(__file__).with_name('host-preparation.py'))
_host=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_host)
_native=_host.load()

def chunks(value, *, native=True):
    if native and _native is not None:
        yield from _native.archive_chunks(value)
        return
    stack=[value];pieces=[]
    while stack:
        v=stack.pop()
        if getattr(v,'_canonical_tables',False):pieces.append('s ');v=tuple(v)
        if isinstance(v,int):
            # An archive preserves a host proposal, even if a replay backend
            # cannot yet handle its size. Do not lose a long search at save.
            if v<0:raise ValueError('negative proposal numeral')
            pieces.append(f'n {v} ')
        elif isinstance(v,tuple) and len(v)==2:
            pieces.append('p ');stack.extend(reversed(v))
        elif isinstance(v,list):
            pieces.append(f'l {len(v)} ');stack.extend(reversed(v))
        else:raise ValueError('unexpected proposal constructor')
        if len(pieces)>=16384:yield ''.join(pieces).encode();pieces=[]
    if pieces:yield ''.join(pieces).encode()

def save(directory,degree,case,selected,search):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=False)
    digest=hashlib.sha256();size=0
    with gzip.open(directory/'presentation.gz','wb',compresslevel=1) as stream:
        for data in (f'{HEADER} 1\n'.encode(),):
            stream.write(data);digest.update(data);size+=len(data)
        for data in chunks(case):stream.write(data);digest.update(data);size+=len(data)
    report=dict(version=1,degree=degree,configuration_sources=selected,search=search,
                input_sha256=digest.hexdigest(),input_bytes=size,
                compressed_bytes=(directory/'presentation.gz').stat().st_size,
                scope='Untrusted complete presentation proposal; no kernel theorem')
    (directory/'plan.json').write_text(json.dumps(report,indent=2)+'\n')
    return report

def manifest(directory, degree):
    report=json.loads((Path(directory)/'plan.json').read_text())
    if report.get('version')!=1 or report.get('degree')!=degree:
        raise ValueError('archive version/degree mismatch (old statistics-only plans cannot be replayed)')
    if type(report.get('input_bytes')) is not int or report['input_bytes']<=0:
        raise ValueError('invalid presentation archive size')
    return report

def load(directory,degree,output,max_bytes=1024**3):
    # output=None verifies the complete gzip/header/hash without expanding it
    # onto disk (inventory and portable-package preflight).
    directory=Path(directory);output=Path(output) if output is not None else None
    report=manifest(directory,degree)
    max_bytes=min(max_bytes,report['input_bytes'])
    size=0;digest=hashlib.sha256();head=b'';created=False
    try:
        with (output.open('xb') if output is not None else nullcontext(None)) as dest:
            created=output is not None
            with gzip.open(directory/'presentation.gz','rb') as source:
                while data:=source.read(1024**2):
                    size+=len(data)
                    if size>max_bytes:raise ValueError('presentation exceeds decompression limit')
                    if not head:head=data[:256]
                    digest.update(data)
                    if dest is not None:dest.write(data)
        # Verify the actual first field, not just the manifest's degree label.
        if head.split()[:5]!=[HEADER.encode(),b'1',b'p',b'n',str(degree).encode()]:
            raise ValueError('presentation root degree/header mismatch')
        if size!=report['input_bytes'] or digest.hexdigest()!=report['input_sha256']:
            raise ValueError('presentation archive checksum/size mismatch')
    except BaseException:
        if created:output.unlink(missing_ok=True)
        raise
    return report
