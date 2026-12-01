"""Report which registered imports a native certificate uses and exports."""

import argparse
import json
import mmap
from pathlib import Path
import struct


def prefix_imports(dump, inventory):
    names = []
    terms = {}
    for line in inventory.read_text().splitlines():
        name, *operands = line.rsplit(maxsplit=4)
        body = tuple(map(int, operands))
        if len(body) != 4:
            raise ValueError(f'invalid import record {line!r}')
        bit = 1 << len(names)
        names.append(name)
        terms[body] = terms.get(body, 0) | bit

    slots = {}
    found = 0
    with dump.open('rb') as data:
        if data.read(8) != b'MiMATH\x00\x04':
            raise ValueError('unsupported challenge format')
        _, count = struct.unpack('<QQ', data.read(16))
        for slot in range(count):
            body = struct.unpack('<QQQQ', data.read(32))
            if body in terms:
                slots[slot] = terms[body]
                found |= terms[body]
    if found != (1 << len(names)) - 1:
        missing = [name for i, name in enumerate(names) if not found & (1 << i)]
        raise ValueError(f'import records absent from the challenge prefix: {missing}')
    return names, slots


def dependencies(certificate, slots):
    widths = {1: 1, 2: 5, 3: 3, 4: 3, 5: 2, 6: 5, 7: 5}
    with certificate.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if data[:8] != b'MiPROOF\x01':
            raise ValueError('unsupported proof format')
        offset = 8
        used = final = 0
        while offset < len(data):
            opcode = data[offset]
            offset += 1
            if opcode == 0:
                if offset != len(data):
                    raise ValueError('trailing proof data')
                return used, final
            if opcode not in widths:
                raise ValueError(f'invalid proof opcode {opcode}')
            args = []
            for _ in range(widths[opcode]):
                value = 0
                for shift in range(0, 70, 7):
                    if offset == len(data):
                        raise ValueError('truncated proof operand')
                    byte = data[offset]
                    offset += 1
                    if shift == 63 and byte > 1:
                        raise ValueError('proof operand is too large')
                    value |= (byte & 127) << shift
                    if byte < 128:
                        break
                args.append(value)
            if opcode == 1:
                continue
            final = 0
            if opcode in (6, 7):
                for source in args[:4]:
                    final |= slots.get(source, 0)
                used |= final
            if final:
                slots[args[-1]] = final
            else:
                slots.pop(args[-1], None)
    raise ValueError('proof end marker is missing')


def audit(prefix):
    names, slots = prefix_imports(prefix.with_suffix('.umd'), prefix.with_suffix('.assumptions'))
    used, final = dependencies(prefix.with_suffix('.ump'), slots)

    def decode(bits):
        return sorted(name for i, name in enumerate(names) if bits & (1 << i))

    return dict(registered=sorted(names), used=decode(used), exported=decode(final))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prefix', type=Path, help='path without .umd, .ump or .assumptions suffix')
    args = parser.parse_args()
    print(json.dumps(audit(args.prefix), indent=2))
