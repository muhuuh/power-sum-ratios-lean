# Reproduce the Lean check

These steps rebuild the merged proof with the upstream checker. The target is `OMA.S_mo_107534.main` and the proof is `OMA.solution`. The checker confirms that `OMA.solution` has exactly the target's type and reports the axioms the proof uses. [Upstream verification guide](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/VERIFY.md) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/217918) · [Passing CI check](https://github.com/lefttosolve2/open-math-agents/actions/runs/47715236241/job/146289841364)

## Pinned sources

| Component | Pin |
|---|---|
| Left to Solve merge | `ecd663804e6821255d77df52102e548bbfb5ebed` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

| Bundled file | SHA-256 |
|---|---|
| [`lean/Statement.lean`](lean/Statement.lean) | `52fc8283a9fbc5c53eb3fc1e358a534f0eb6874842b395897f5a36cb35e45738` |
| [`lean/Proof.lean`](lean/Proof.lean) | `cfea6d3a73a4c47bb389da1abb8f9e619128a7e4f78c944e56edae62f80c4e3d` |

The files come from [the pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/statements/mo-107534.lean) and [the pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/proofs/mo-107534.lean). The statement module contains the catalog's placeholder for the target type. The axiom report for `OMA.solution` checks that the proof does not depend on that placeholder.

The hashes are for the repository bytes with LF line endings. On Windows, compare against the raw blobs or use a checkout with `core.autocrlf=false`.

## Run the upstream checker

You need Bash, plus Git, Python 3, GNU coreutils (including `timeout`), and Elan on your `PATH`. On Windows, run the same commands in WSL. The commands below use the upstream directory layout and checker. The Mathlib cache requires several gigabytes of disk space. [Elan](https://github.com/leanprover/elan) · [Upstream verification guide](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/VERIFY.md)

```bash
git clone --config core.autocrlf=false --filter=blob:none https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
git checkout --detach ecd663804e6821255d77df52102e548bbfb5ebed

git clone https://github.com/google-deepmind/formal-conjectures.git .oma/formal-conjectures
git -C .oma/formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .oma/formal-conjectures && lake exe cache get)

bash tools/check.sh proofs/mo-107534.lean verdict-mo-107534.json
python3 -m json.tool verdict-mo-107534.json
```

**What the checker does.** `tools/check.sh` lints the file (for example, it rejects `sorry`). It builds the catalog's statements as the Lean library `OMAStatements` inside the formal-conjectures checkout, which is how `import OMAStatements.S_mo_107534` resolves. It then appends a guard, `example : type_of% @_root_.OMA.S_mo_107534.main := _root_.OMA.solution`, and `#print axioms OMA.solution` to a copy of the proof. It compiles that copy with a 30-minute limit and accepts only if there are no errors and every axiom is one of `propext`, `Classical.choice`, and `Quot.sound`.

The expected verdict is `accepted`. The final theorem should depend only on `propext`, `Classical.choice`, and `Quot.sound`. A warning about the placeholder in the separate statement module is part of the upstream layout. Some comments in the proof are left over from its assembly. In particular, the heading "OPEN SLOTS (the only unproved steps of this draft)" at line 9422 refers to an earlier draft: every slot below it is filled by a `WCP107534Fill` lemma earlier in the file, and the axiom report confirms that no unproved step remains. Rely on the declarations and the axiom report, not on the comments.

## Rebuild without the upstream checker

On 7 December 2026 we compiled the unmodified statement as a fresh temporary module, appended the two lines below to a temporary copy of the proof, and ran Lean on it. The native Windows build used the pinned Lean and Mathlib versions above and took 539.9 seconds with the Mathlib cache available. The upstream linter, at the pinned revision, also passed. We did not record peak memory use.

```lean
example : type_of% @_root_.OMA.S_mo_107534.main := _root_.OMA.solution
#print axioms OMA.solution
```

Lean reported:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Not yet done

We have not run an external kernel replay, for example with `lean4checker`. The proof relies on 191 `decide +kernel` certificate checks. The Lean kernel evaluates them during the build, and a replay would recheck the finished proof terms independently of the elaborator.
