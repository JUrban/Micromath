#!/usr/bin/python

import argparse

def check_prefix(prefix_fname, full_fname):
    with open(prefix_fname, 'rb') as f1:
        with open(full_fname, 'rb') as f2:
            i = 0
            while True:
                i += 1
                c1 = f1.read(1)
                c2 = f2.read(1)
                if not c1: return True
                if c1 != c2:
                    if not c2: return False
                    for _ in range(8):
                        if c1 != b'\x00': return False
                        c1 = f1.read(1)
                        if not c1: return True
                    return False

if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        prog='check_prefix',
        description='Checks whether a binary file is a prefix of another, except for last up to 8 zeros in the prefix file.')

    parser.add_argument('prefix')
    parser.add_argument('full')

    args = parser.parse_args()

    if check_prefix(args.prefix, args.full):
        print("Valid Micromath prefix")
    else:
        print("Not a prefix")
        exit(1)
