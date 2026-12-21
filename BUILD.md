# Rebuilding the Lean proofs

The graph proof, the rational linear feasibility algorithm and the
machine proof are all included in this snapshot. The public Lean
dependencies are pinned in [lake-manifest.json](lake-manifest.json).
No other research repository is needed.

## Complete verification

Use Python 3.9 or later, Git and Lean 4.37.0 including Lake. With Elan
installed, run these commands from the directory containing this file.

```sh
elan toolchain install leanprover/lean4:v4.37.0
python3 verify.py
```

Lake obtains the pinned public packages on first use and builds the
external modules that the release imports. This needs network access
unless the dependencies have already been installed. The initial build
can take considerable time and disk space. A local Mathlib cache helps.
To fetch precompiled Mathlib objects separately, use
`lake exe cache get` before verification. Keep the supplied manifest.

The verifier uses a new directory and prints its location at startup.
To choose it yourself and limit local Lean compilations to one at a time,
run the following command with a directory that does not yet exist.

```sh
python3 verify.py --output /tmp/trianglefree-build -j 1
```

The default is two parallel local Lean processes. Each uses one Lean
thread. The verifier clears the ambient Lean import paths and excludes
this project's previous Lake objects. Only external package artifacts
can be reused. It checks each dependency revision and rejects tracked
changes. It stages the local source files and builds them directly with
Lean, with automatic implicit variables disabled and warnings treated as
errors. This includes the graph tests and audit, both sets of machine
regressions, the public solution, the StrongFace extension, and the two supplementary modules
[Protocol](Protocol.lean) and [Manuscript](Manuscript.lean).

A final Lean check traverses the proof dependencies of every local
theorem declaration, including generated and private proofs. It rejects
local axioms and any theorem that depends on axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. The output contains

* `plan.json` with the toolchain, package revisions, build order and
  SHA-256 digest of each local Lean source,
* `src/` with the staged proof and generated `CheckAxioms.lean`,
* `lib/` with the newly built Lean objects,
* `logs/` with per-module logs, the transitive axiom audit and the
  independent statement check,
* `challenge/` with the isolated comparator specification.

Success ends with `Verified RationalLP, triangle-free optimization, separation and StrongFace`.

## Rational LP only

```sh
python3 verify.py --lp-only
```

This checks [RationalLP](RationalLP.lean) and [LPTests](LPTests.lean)
without importing the graph or matching development. The public results
are `RationalLP.qfeas_spec`, `RationalLP.qfeas_time` and
`RationalLP.turing_machine`. Success ends with `Verified RationalLP`.

## Statement comparison

The [configuration](comparator.json) pairs [Challenge.lean](Challenge.lean)
with the proofs imported by [StrongFace.lean](StrongFace.lean). The
challenge contains 20 theorem placeholders and three definition
placeholders. No proof imports it. It is the only module compiled
with warnings allowed.

The full verifier runs [compare.py](compare.py) on two temporary exports.
It uses Lean 4.37's `Lake.Check.compareAt` and `Lake.Check.checkAxioms`
to check the statements, their dependencies, the three implementation
types and the permitted axioms. Allow approximately 0.5 GB of additional
temporary disk space for the exports, on top of the build. To run the
comparison in an existing Lake workspace, use

```sh
lake build Challenge StrongFace
python3 compare.py
```

The [verification record](verification/README.md) describes the separate
Lean kernel and con-ron replay. The full verifier compiles the proofs
and compares their exports. It does not submit anything to Palomar.

## Other build options

* `python3 verify.py --dry-run` checks the local import graph without
  downloading packages or invoking Lean. It can be combined with
  `--lp-only`. It performs no proof verification.
* `--reuse-dependencies` skips the external build for an already provisioned
  Lake workspace. This trusts the existing external objects. All public
  source revisions are still checked, and the local proof is rebuilt.
* `lake build` uses normal incremental Lake builds. For the LP library
  alone use `lake build RationalLP LPTests`. The additional transitive
  audit in `verify.py` is separate from the ordinary Lake build.
