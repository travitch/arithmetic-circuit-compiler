# Overview

This repository implements a demonstration compiler from arithmetic circuits to a polynomial constraint representation.  This compiler is intended for learning purposes.  Starting from an arithmetic circuit specified in the code (see `main`), the compiler:

1. Decomposes the circuit into a list of arithmetic gates
2. Compiles the list of gates into a Rank-1 Constraint System (R1CS)
3. Calculates the witness from the secret input value
4. Translates the R1CS into a Quadratic Arithmetic Program (QAP) using polynomial interpolation
5. Demonstrates computational integrity checks of the QAP on the witness and a corrupted witness

The compiler renders its intermediate states into SVG files to visualize the compilation process.

# Usage

```
Compile an arithmetic program into an R1CS system and the QAP it implies

Usage: zk-calculator [OPTIONS]

Options:
  -o, --image-dir <DIR>
          Directory to write generated images to
```

Example:

```
cargo run --release -- -o zk-image-dir
```

Where `zk-image-dir` is a directory to store the visualized intermediate compilation states.

# Experimentation

The compiler includes a hard-coded circuit for demonstration purposes that is defined at the start of `main`.  You can alter that circuit to see how the intermediate states change.  You can also change the values in `private_inputs` to see different witness values.
