# MLIRSem

A denotational semantics, in Lean 4, for a fragment of [MLIR](https://mlir.llvm.org/):
the `arith`, `vector`, `scf` and `memref` dialects, built on the
[LeanMLIR](https://github.com/opencompl/lean-mlir) framework. Programs are written
in MLIR's generic syntax, parsed into Lean, and given a meaning as Lean functions.
Four case studies prove properties of concrete MLIR programs, ending with a
proof that a 200×400×300 integer matrix multiplication computes `C + A·B`.

The project lives in `SSA/Projects/MLIRSem/` of this repository (a fork of
LeanMLIR).

## Requirements

- [elan](https://github.com/leanprover/elan#installation), the Lean version manager.
  It installs the Lean version pinned in `lean-toolchain`
  (`leanprover/lean4:nightly-2025-12-01`) automatically.
- `git`, an internet connection for the first build, and several GB of free
  disk space (mostly the precompiled Mathlib cache).

Alternatively, open the repository in the provided dev container
(`.devcontainer/`, e.g. with VS Code or GitHub Codespaces), which installs
everything and downloads the Mathlib cache on creation.

## Tested versions

The build was tested with:

| Component | Version | Pinned by |
| --- | --- | --- |
| Lean | `leanprover/lean4:nightly-2025-12-01` | `lean-toolchain` (elan installs it automatically) |
| Mathlib | `2100ee662d0d4b3233534f70716a04f15f74c300` | `lake-manifest.json` |
| Batteries | `9eab46cb0b18faa48a241f2e03f7304d4e19ebe0` | `lake-manifest.json` |
| This repository | commit `e55e8cab239c7416625b8c0dabe8894899ea90c2` | — |
| OS | macOS, local Lean installation (no dev container) | — |

Lean and all Lean dependencies are pinned by files in the repository, so
building at the commit above reproduces this setup. To build exactly that
version, run `git checkout e55e8cab2` after cloning.

## Building

```bash
git clone https://github.com/luis-hr/lean-mlir.git
cd lean-mlir
lake exe cache get                  # download precompiled Mathlib (avoids hours of compiling)
lake build SSA.Projects.MLIRSem     # build the semantics and all case studies
```

Only build the target above: a plain `lake build` builds all of LeanMLIR,
which takes much longer and is not needed.

The build succeeds with warnings (unused simp arguments, linter notes) and
some `#eval` output; there are no errors. Two test files are not part of the
`SSA.Projects.MLIRSem` target because their definitions clash with other test
files; build them separately if needed:

```bash
lake build SSA.Projects.MLIRSem.Combined.Programs SSA.Projects.MLIRSem.Memref.test
```

## Checking the proofs

```bash
lake env lean SSA/Projects/MLIRSem/Axioms.lean
```

prints the axioms each main theorem depends on. Every theorem should depend
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
none should list `sorryAx`.

## Main results

| Theorem | File | Statement |
| --- | --- | --- |
| `Arith.addiPoison_assoc` | `Arith/theorems.lean` | `arith.addi` is associative when the `nsw` flag is unset |
| `Arith.addiPoison_nsw_not_assoc` | `Arith/theorems.lean` | with `nsw`, it is not (a counterexample in `i8`) |
| `MLIRSem.addition_prog_associative` | `Combined/addition_assoc.lean` | `(a + b) + c` and `a + (b + c)` as MLIR programs have the same denotation |
| `MLIRSem.dotLoop_eq_dotRed` | `Combined/DotTheorems.lean` | a vectorized dot product (`muli` + `vector.reduction`) equals the `scf.for` loop version |
| `MLIRSem.arraySum_correct` | `Combined/array_sum.lean` | summing a 400-element `memref` returns the sum of its elements and leaves memory unchanged |
| `MLIRSem.matmul_correct` | `Combined/MatmulTheorem.lean` | the matmul program computes `C + A·B` without undefined behavior, changing only `C` |
| `MatmulLoops.matmulLoops_run` | `Combined/MatmulLoops.lean` | the loop nest is correct for matrices of any size |

## Layout

```
SSA/Projects/MLIRSem/
  Builtin/    types (integers, index, vectors, memrefs) and their denotations
  Arith/      arith.addi, muli, divsi, constant: poison and overflow flags
  VectorD/    vector.reduction, vector.extract
  Scf/        scf.for, including the trip count and no-overflow rules
  Memref/     memref.load, memref.store over a heap of buffers
  Memory.lean, EffectM.lean   heap, undefined behavior, the MemM monad
  Combined/   all dialects together, the parser entry point, and the case studies
  Axioms.lean prints the axioms of the main theorems
```

Changes outside this folder: `LeanMLIR/LeanMLIR/MLIRSyntax/TransformRegions.lean`
(parsing operations with nested regions, such as `scf.for`) and
`HVector.split` in `LeanMLIR/LeanMLIR/HVector.lean`.

## Notes on the programs

- Programs are written in MLIR's generic form, with memref types as strings,
  e.g. `!"memref<?x400xi32>"`.
- LeanMLIR regions are isolated from above, so values a loop body uses from the
  enclosing scope are passed to `scf.for` as extra operands and block arguments.
- The matmul program is Polygeist output for `int` matrices, with the `nsw`
  flags removed so that arithmetic wraps around, and the `llvm.linkage`
  attribute dropped.
- The model covers integers only (no floats or tensors), and memory has no
  allocation or views: all buffers are provided by the caller.
