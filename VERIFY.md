# Verify the power-sum results

[Homepage](README.md) · [Illustrated guide](ONE_PAGER.md) · [Mathematical proof](PROOF.md) · [History and credit](HISTORY.md)

## Choose a check

| Goal | Start here |
|---|---|
| Inspect the statements | [Upstream target](lean/Statement.lean#L45) · [Strict version and consequences](lean/Strict.lean#L268-L305) · [Second conjecture](lean/Second.lean#L72) |
| See the automatic check | [Latest runs on GitHub](https://github.com/muhuuh/power-sum-ratios-lean/actions/workflows/lean.yml) · [What it does](#automatic-check) |
| Read the recorded results | [Local run](verification/lean.txt) · [Upstream CI](https://github.com/lefttosolve2/open-math-agents/actions/runs/47715236241/job/146289841364) |
| Rebuild all bundled files | [Standalone instructions](#run-the-bundled-check) |
| Reproduce the upstream submission | [Original checker](#run-the-upstream-checker) |

## Run the bundled check

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. Allow several gigabytes for Mathlib. In a terminal with Bash, run the following commands. Use a fresh directory or an existing cached checkout of the exact Mathlib revision.

```bash
git clone --config core.autocrlf=false https://github.com/muhuuh/power-sum-ratios-lean.git
cd power-sum-ratios-lean
elan toolchain install leanprover/lean4:v4.33.1
git clone --config core.autocrlf=false --branch v4.33.1 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib-power-sums
git -C ../mathlib-power-sums rev-parse HEAD
(cd ../mathlib-power-sums && lake exe cache get)
python3 verify.py ../mathlib-power-sums
```

To check the archived version, download and extract `power-sum-ratios-lean-1.0.0.zip` from Zenodo ([DOI 10.5281/zenodo.25569539](https://doi.org/10.5281/zenodo.25569539)). Open the extracted `power-sum-ratios-lean-1.0.0` folder and start at `elan toolchain install` in the commands above. The archive includes checksums for all files.

The revision must match the pin below. You can also pass the Mathlib directory from an existing Lake project to [verify.py](verify.py). On Windows, use `python -X utf8 verify.py PATH_TO_MATHLIB` with the same cached dependencies. Keep LF line endings for the Lean files.

The script checks the hashes and compiles fresh copies of the statement, the main proof and the strict version, in that order. It then checks that `OMA.solution` has the type of the upstream target. It does not use an existing build of this solution. The expected result is a type match for `OMA.solution`, and exactly the axioms `Classical.choice`, `Quot.sound` and `propext` for each of the six listed theorems.

**Why is there a `sorry` in the statement file?** The upstream framework separates the target from its solution. The guard checks the type of the target. An appeal to the placeholder as a proof would introduce `sorryAx`. The script rejects that and every other unexpected axiom.

**Scope of the run.** On 23 December 2026 the bundled check passed on Windows, with fresh copies of the three files, a new compilation directory and a previously built Mathlib cache. It took 768 seconds while other jobs were running on the same laptop. Lean printed 276 linter and deprecation warnings for `Proof.lean` and none for `Strict.lean`. This run did not test a fresh installation of Mathlib. The [automatic check](#automatic-check) on Linux does.

## Automatic check

GitHub runs the same script on a fresh Linux machine whenever the Lean files, the script or the workflow change. It installs the pinned Lean version, downloads the prebuilt Mathlib cache and compiles all files. It then runs `leanchecker`, the replay tool that comes with Lean. The tool loads the compiled files and has the kernel check every declaration in `Proof.lean`, `Strict.lean` and `Second.lean` again, including the 191 certificate checks. To do the same on your computer, add `--replay` to the last command [above](#run-the-bundled-check). A green badge on the [homepage](README.md) means that the latest run passed. [Workflow](.github/workflows/lean.yml) · [Runs and logs](https://github.com/muhuuh/power-sum-ratios-lean/actions/workflows/lean.yml)

## Upstream record

The steps under [Run the upstream checker](#run-the-upstream-checker) rebuild the merged main proof. The target is `OMA.S_mo_107534.main` and the proof is `OMA.solution`. They do not cover `Strict.lean` or `Second.lean`. [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/217918) · [Passing CI check](https://github.com/lefttosolve2/open-math-agents/actions/runs/47715236241/job/146289841364)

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
| [`lean/Strict.lean`](lean/Strict.lean) | `a3c5b6959604f1b11c2ea31367a484a7bf036e9d14b1213f1e0268f4a1f4f918` |
| [`lean/Second.lean`](lean/Second.lean) | `f2ccdb553e8781d17593dd15b67918c282b5935b8e97180bc5b43f2e6fa4abfc` |

The first two files come from [the pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/statements/mo-107534.lean) and [the pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/ecd663804e6821255d77df52102e548bbfb5ebed/proofs/mo-107534.lean). The statement module contains the catalog's placeholder for the target type. The axiom report for `OMA.solution` checks that the proof does not depend on that placeholder.

`Strict.lean` is not part of the upstream repository. It imports the main proof and derives the strict version from it. `Second.lean` disproves the second conjecture. It was added after version 1.0.0, so the archived version does not contain it.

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

The expected verdict is `accepted`. The final theorem should depend only on `propext`, `Classical.choice`, and `Quot.sound`. A warning about the placeholder in the separate statement module is part of the upstream layout. Some comments in the proof are left over from its assembly and mention unproved steps. The axiom report confirms that none remain. [Stale comments](PROOF.md#layout-of-prooflean)

## Our runs

| Run | Result |
|---|---|
| Upstream CI on the pull request, 6 December 2026 | `success` |
| Main proof on a laptop, 7 December 2026 | Type match, three standard axioms, 539.9 s |
| All three files on a laptop, 23 December 2026 | Type match, three standard axioms for each theorem, 768 s. [Record](verification/lean.txt) |
| All three files on GitHub, 23 December 2026, Linux, fresh download of Mathlib | Type match, three standard axioms for each theorem, 776 s. [Record](verification/lean-linux.txt) |
| The same check followed by a replay of both proof files, on GitHub, 23 December 2026 | Passed, 382 s. [Run](https://github.com/muhuuh/power-sum-ratios-lean/actions/runs/51337366851) |

## Not yet done

The replay uses the same kernel as the build. We have not run a separate implementation, such as [nanoda](https://github.com/ammkrn/nanoda_lib) or [lean4lean](https://github.com/digama0/lean4lean). Mathlib itself was not replayed.
