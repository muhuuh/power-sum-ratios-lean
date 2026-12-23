# Checking the four power-sum theorems

The [statement file](lean/Statement.lean) defines the power sum and states the four theorems. Read it first. Its four deliberate `sorry` placeholders are the comparison targets. The [main proof](lean/Proof.lean), the [strict version](lean/Strict.lean) and the [disproof of the second conjecture](lean/Second.lean) do not import it.

## Prepare the checkout

Use a fresh checkout on Linux with [Elan](https://github.com/leanprover/elan) and Bubblewrap, as an unprivileged user. The Lean version is pinned in [lean-toolchain](lean-toolchain), and Mathlib in [lakefile.toml](lakefile.toml). From the repository root, download the prebuilt Mathlib:

```sh
lake exe cache get
```

## Compare the statements with the proofs

Run Comparator before you build the proofs, so that it compiles them in its own sandbox:

```sh
lake comparator --json
```

[comparator.json](comparator.json) names the four theorems and the permitted axioms.

## Print the axiom reports

```sh
python3 verify.py
```

The script builds all modules, checks that each of the four theorems uses only `propext`, `Classical.choice` and `Quot.sound`, and prints the hashes of the source files.

## The published edition

The [original instructions](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/VERIFY.md) and the saved results in [verification](verification/lean-linux.txt) refer to Lean 4.33.1. That edition is the one to cite.
