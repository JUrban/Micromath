"""ctypes adapter for the untrusted exact-arity candidate search."""
import ctypes
from pathlib import Path

BINARY = Path(__file__).resolve().parents[3] / 'build/four-color/quiz-search.so'
Integer = ctypes.c_int32
Pointer = ctypes.POINTER(Integer)


def integers(values):
    values = list(values)
    if any(type(value) is not int or not -(2**31) <= value < 2**31 for value in values):
        raise ValueError('quiz search integer out of range')
    return (Integer * len(values))(*values)


class QuizSearch:
    def __init__(self, prepared):
        self.library = ctypes.CDLL(str(BINARY))
        self.search = self.library.um_quiz_search
        self.search.argtypes = [Pointer, Pointer, Pointer, Integer, Pointer, Integer, Pointer]
        self.search.restype = Integer
        rows, offsets, roots = [], [], []
        for quiz, a, b in prepared:
            if not (0 <= a < len(quiz) and 0 <= b < len(quiz)):
                raise ValueError('quiz roots outside traversal')
            offsets.append(len(rows) // 4)
            roots.extend((a, b))
            for index, (tag, arity, left, right, _, _) in enumerate(quiz):
                if not 0 <= tag <= 6 or arity < 0:
                    raise ValueError('unsupported quiz row')
                if tag in (2, 4, 5) and not 0 <= left < index:
                    raise ValueError('quiz left child must precede its parent')
                if tag in (3, 4, 6) and not 0 <= right < index:
                    raise ValueError('quiz right child must precede its parent')
                rows.extend((tag, arity, left, right))
            if quiz[a][0] == 0 or quiz[b][0] == 0:
                raise ValueError('quiz search requires arity-constrained roots')
        self.rows = integers(rows)
        self.offsets = integers(offsets)
        self.roots = integers(roots)
        self.count = len(prepared)

    def match(self, box, n):
        if type(n) is not int or not 2 <= n <= 14 or len(box) != 5*n:
            raise ValueError('unsupported quiz search box')
        intervals = integers(bound for interval in box for bound in interval)
        if len(intervals) != 10*n:raise ValueError('quiz search interval must have two bounds')
        selected = (Integer * 2)()
        index = self.search(self.rows, self.offsets, self.roots, self.count,
                            intervals, n, selected)
        return None if index < 0 else (index, tuple(divmod(z,n) for z in selected))
