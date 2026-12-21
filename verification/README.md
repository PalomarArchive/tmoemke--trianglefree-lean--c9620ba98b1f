# Local verification of version 2.0.0

These checks used Lean 4.37.0 on 21 December 2026. We compiled the
1,325 underlying modules and then the 36 additional modules for real
optimization in a separate build directory with cached dependencies.
The [manifest](../lake-manifest.json) pins the public dependencies.
The [build plan](plan.json) records their revisions, the local source
digests and the comparison files for this version.

| Record | Result |
| --- | --- |
| [Source checks](SourceCheck.json) | All 1,362 Lean files including the isolated specification passed the module header and line count checks. |
| [Axiom audit](CheckAxioms.log) | 12,515 theorem declarations across 1,361 local modules, including generated and private declarations. |
| [Graph audit and combined log](verification.log) | The graph audit explicitly imported all 1,242 graph modules and checked 9,675 theorems. |
| [Standalone LP audit](LP.log) | 177 theorem declarations in 22 local modules. |
| [Statement comparison](Compare.log) | All 20 statements and the types of three implementations matched. |
| [Lake comparator](ComparatorReport.json) | The statement comparison, axiom checks and Lean kernel replay accepted the combined export. |
| [Independent con-ron replay](ConRon.log) | Accepted 44,789 declarations including imported dependencies. |
| [Finite regression tests](Stress.log) | 7,070 exhaustive cases, one determinant test and 400 seeded examples. |

Only `propext`, `Classical.choice` and `Quot.sound` were permitted.
The [specification](../Challenge.lean) has 20 theorem placeholders and
three implementation placeholders. The implementations are the bit
machine, the mixed query protocol and the compiled array program.
The proof modules do not import the specification.

Lean 4.37 compares numerical unfolding priorities and generated names in
definitions used by the statements. The type aliases inside the three
placeholders reproduce these priorities. The challenge keeps the generated
pattern matchers for `Mixed.trace` and `Code.meter` distinct from those of
other functions. Reserving an unused private name for the latter produces
an auxiliary-name linter warning. The challenge also exceeds Palomar's
preferred review size and fits its hard size limits.

## Scope of the local run

The local checks used the [Palomar verifier snapshot](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663).
The host could not start the nested bubblewrap sandbox. We ran the
comparator directly on previously built exports with the inner sandbox
disabled. The challenge was compiled separately under a randomized
module alias using only external imports. The build and export steps
therefore appear as skipped in the JSON report. These records establish
local results only. Hosted Palomar verification is a separate step.

## Reproduction

Run `python3 verify.py` from the repository root to rebuild and audit the
proofs and compare the statements. Run `python3 verify.py --lp-only` for
the LP library. See [BUILD.md](../BUILD.md) for setup.

To replay the same combined target list in a Bash shell with the
pinned toolchain, run the following commands at the repository root.
The export includes dependencies and occupies about 425 MiB.

```bash
(
  set -eu
  lake build StrongFace
  work=$(mktemp -d)
  read -r -a names < verification/targets.txt
  lake env leanexport StrongFace -- "${names[@]}" > "$work/solution.ndjson"
  lake env leanchecker --from-export "$work/solution.ndjson"
  lake env con-ron --jobs=2 --verified "$work/solution.ndjson"
)
```

Run `python3 stress.py` for the [finite tests](../stress.py). They
enumerate every subfamily of the binary cube and every ternary objective
in dimensions zero through three, then test a nonunit determinant example
and seeded examples with several weight scales.

For the proof accompanying the first version of the paper, see the
[v1.0.1 verification record](https://github.com/tmoemke/trianglefree-lean/tree/v1.0.1/verification).
