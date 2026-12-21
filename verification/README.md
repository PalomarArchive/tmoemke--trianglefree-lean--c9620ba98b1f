# Verification of version 2.0.0

The local build on 20 December 2026 used Lean 4.37.0. It compiled the
project from source in an isolated directory and reused the compiled
external dependencies at the revisions in the [Lake manifest](../lake-manifest.json).
It completed the proof audit and matched all seven independently stated
theorems. The LP library also passed a separate build.

| Record | Contents |
| --- | --- |
| [Build plan](plan.json) | Lean revision, pinned dependencies, module list and SHA-256 digests of the local Lean sources and comparison files |
| [Full build](verification.log) | Compilation, axiom checks and statement comparison |
| [Axiom audit](CheckAxioms.log) | 10,765 theorem declarations in 1,325 local modules, including generated and private declarations |
| [Statement comparison](Compare.log) | Seven matching theorem statements and 312 compared declaration records |
| [Standalone LP build](LP.log) | 177 theorem declarations in 22 local modules |

The audit allows only `propext`, `Classical.choice` and `Quot.sound`.
The [specification](../Challenge.lean) contains the seven intentional
placeholders. The verifier compiles it separately and excludes it from
the proof imports. The build directory names in the logs are normalized.

To repeat the checks from the repository root with the pinned toolchain,
run the following commands. See the [build guide](../BUILD.md) for
dependency setup and the option to reuse existing external builds.

```sh
python3 verify.py
python3 verify.py --lp-only
```

These logs record local Lean verification. For the proof accompanying
the first version of the paper, see the
[v1.0.1 verification record](https://github.com/tmoemke/trianglefree-lean/tree/v1.0.1/verification).
