# Micromath showcase implementations

The purpose of this directory is to provide demo standalone Micromath implementations in different programming languages. If you write your implementation in your favorite language, I am happy to add it here. Meant for human implementations, so people can understand it as well. For coding AI's, this task is a little too easy ;-).

This demo has two programs:
1. `check`: A program which reads a challenge dump from `challenge.umd`, and a binary proof from the standard input, and verifies whether the challenge has been proven.
2. `build_challenge`: A program which generates a binary file `challenge.umd` with 7384 bytes. This file represents the default axioms, and the statement of Cantor-Bernstein theorem. Since this is only a showcase, the file lacks the metadata present in the standard files, so a the standard prover is not able to build a proof on top of it. Nevertheless, an already built proof can be replayed. Each implementation is supposed to build the exact same file.

To test this out, first prepare the standard Cantor-Bernstein challenge in the Micromath root directory:
```sh
make build-axioms
make definitions/build-cantor-bernstein-challenge
make prover/prove-cantor-bernstein

# build axioms
./build-axioms axioms.umd

# build the challenge on top of the axioms
./definitions/build-cantor-bernstein-challenge axioms.umd cantor-bernstein.umd

# build the proof
./prover/prove-cantor-bernstein cantor-bernstein.umd cantor-bernstein.ump
```
Then in this directory `implementations`:
```sh
# create a local challenge.umd
$ ./build_challenge.py
Saved to: challenge.umd

# check whether the built challenge is matching the official challenge
$ ./check_prefix.py challenge.umd ../cantor-bernstein.umd
Valid Micromath prefix

# Check the proof with the local checker
$ cat ../cantor-bernstein.ump | ./check.py
challenge proven
```

## Implementations

So far, there is a demo implementation in Python, and C. Human contributions are welcome, send me an e-mail to mirek at olsak dot net.

The following table summarizes the lines of code per programming language.

| Language  |   check         |  build_challenge          |
|-----------|-----------------|---------------------------|
| Python    | [102](check.py) | [216](build_challenge.py) |
| C         | [215](check.c)  | [421](build_challenge.c)  |
