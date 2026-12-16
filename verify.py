# SPDX-License-Identifier: Apache-2.0
"""Rebuild, execute the examples, and audit the named theorems with Lean."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)


def run(*args):
    print("$", *args, flush=True)
    proc = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)
    return proc.stdout


def inventory():
    names = []
    modules = set()
    for path in sorted(Path("TriangleFree").glob("*.lean")) + [Path("TriangleFree.lean")]:
        modules.add(".".join(path.with_suffix("").parts))
        stack = []
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", source):
            sys.exit(f"Review forbidden proof marker in {path}")
        for line in source.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif re.match(r"^(?:noncomputable )?section\b", line):
                stack.append(None)
            elif re.match(r"^end(?: |$)", line):
                stack.pop()
            elif match := re.match(r"^(?:@\[.*?\] )?(?:private )?(?:theorem|lemma) (\S+)", line):
                names.append(".".join([*(entry for entry in stack if entry), match[1]]))
        if stack:
            sys.exit(f"Unclosed section in {path}")
    if not names or len(names) != len(set(names)):
        sys.exit("Missing or repeated theorem names")
    return modules, set(names)


modules, expected = inventory()
run("lake", "build")
# The original audit needs Lean's non-module mode to inspect private
# declarations; the regression guards also use the non-module interpreter.
# Keep these exact test fixtures out of the publication proof modules.
def fixture(name):
    target = ROOT / ".lake" / "verification" / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes((ROOT / "verification" / "fixtures" / (name + ".in")).read_bytes())
    return str(target.relative_to(ROOT))

run("lake", "env", "lean", "-DwarningAsError=true", fixture("Tests.lean"))
report = run("lake", "env", "lean", "-DwarningAsError=true", fixture("Audit.lean"))
loaded = set(re.findall(r"^MODULE (\S+)$", report, re.MULTILINE))
if loaded != modules:
    sys.exit(f"Module coverage mismatch {sorted(modules ^ loaded)}")
audited = re.findall(r"^AUDITED (\d+)$", report, re.MULTILINE)
if len(audited) != 1 or int(audited[0]) < len(expected):
    sys.exit("Missing or incomplete proof audit")
allowed = {"Classical.choice", "propext", "Quot.sound"}
found = set()
for name, raw in re.findall(r"^THEOREM (\S+) #\[([^\]]*)\]$", report, re.MULTILINE):
    found.add(name)
    axioms = {entry.strip() for entry in raw.split(",") if entry.strip()}
    if not axioms <= allowed:
        sys.exit(f"Unexpected dependencies of {name} {axioms - allowed}")
if expected - found:
    sys.exit(f"Missing proofs {sorted(expected - found)}")
print(f"Verified {len(expected)} named theorems with only the allowed standard axioms.")
print(f"Checked {len(modules)} modules and {audited[0]} theorem declarations including generated proofs.")

# Verify and audit the publication-facing proofs as well. The Challenge
# is a separate specification with deliberate holes, never imported here.
wrapper_names = [
    "TriangleFreePublication.exact_bounded_incumbent_cone",
    "TriangleFreePublication.exact_optimization_with_lp_programs",
]
wrapper_names += [
    "TriangleFreePublication.Driver.faithful_matching",
    "TriangleFreePublication.Driver.faithful_factor",
    "TriangleFreePublication.exactService_iff",
    "TriangleFreePublication.exists_exactService",
    "TriangleFreePublication.concrete_optimization",
    "TriangleFreePublication.Protocol.replay",
    "TriangleFreePublication.Protocol.faithful",
    "TriangleFreePublication.Protocol.first_request",
    "TriangleFreePublication.Protocol.correct",
    "TriangleFreePublication.Protocol.service_cost",
    "TriangleFree.Search.Position.Ordered.row_bound",
    "TriangleFree.Search.laminar_real",
    "TriangleFree.Dual.terminal_certificate",
    "TriangleFree.Graph.nearest_extension",
    "TriangleFree.Graph.all_restrictions",
]
wrapper = ROOT / ".lake" / "verification" / "WrapperAudit.lean"
wrapper.write_text("import Protocol\nimport Manuscript\n" + "".join(
    "#print axioms " + name + "\n" for name in wrapper_names), encoding="utf-8")
wrapper_report = run("lake", "env", "lean", "-DwarningAsError=true",
                     str(wrapper.relative_to(ROOT)))
for name in wrapper_names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]",
                      wrapper_report)
    if not match:
        sys.exit(f"Missing publication theorem audit for {name}")
    axioms = {entry.strip() for entry in match[1].split(",") if entry.strip()}
    if not axioms <= allowed:
        sys.exit(f"Unexpected dependencies of {name}: {axioms - allowed}")
print(f"Verified the dependencies of all {len(wrapper_names)} publication theorems.")


# These finite checks are separate from the Lean audit. Their reduction
# arguments and their exact scope are in SQUARE_SHORT.md and SQUARE.md.
run(sys.executable, "-B", "-S", "verify_short_square.py")
run(sys.executable, "-B", "-S", "verify_square.py")
