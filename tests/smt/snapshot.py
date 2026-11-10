"""Read snapshot contents for independent format and semantics checks."""
import struct


class Snapshot:
    def __init__(self, data):
        assert data[:8] == b'MiMATH\0\4'
        self.last, count = struct.unpack_from('<QQ', data, 8)
        self.bodies = [struct.unpack_from('<4Q', data, 24 + 32*i) for i in range(count)]
        offset = 24 + 32*count
        roles = struct.unpack_from('<3Q', data, offset)
        offset += 32

        def table():
            nonlocal offset
            count, = struct.unpack_from('<Q', data, offset)
            offset += 8
            result = {}
            for _ in range(count):
                symbol, size = struct.unpack_from('<QQ', data, offset)
                offset += 16
                result[data[offset:offset+size].decode()] = symbol
                offset += size
            return result

        self.names = table()
        self.names.update({k: s for k, s in zip(('true', 'false', 'challenge'), roles) if s})
        self.infix = table()
        self.properties = table()
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8 + 10*count
        self.ids = table()
        self.theorems = table()
        assert offset == len(data)
        self.defs = {}
        for out, f, a, b in self.bodies:
            if out > max(f, a, b):
                self.defs.setdefault(out, (f, a, b))

