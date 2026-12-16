# Verification evidence

All original proof modules are unchanged from the standalone
Release 74 archive verified on 2026-12-16. The original source commit was
`5f3d899fc7cb874e31cf3fff75190fd79b460bbe`.

Original standalone archive:
* Filename: `trianglefree-lean-74-apache-2.0.zip`
* SHA-256: `69823886fcd59bdc048eef77e4d8f0b70898c7c4d95cbd9fea09d2bf90071537`
* Size: 2,060,377 bytes; 1,279 files.

The exact [recorded verification JSON](release74-verification.json),
[build and axiom audit log](release74-verification.log), and [source
manifest](release74-source-manifest.json) are preserved here. Paths in
these historical records refer to the original development layout.

The original verifier ran in independent source and standalone build
roots with pinned dependency sources. Both checks passed. The separately
recorded finite checks are supplemental and are not relied upon for
the Lean proof.

In preparing the public repository, the original source archive was
checked against its recorded SHA-256; every proof module was retained
byte-for-byte. The two original non-module test harnesses were moved
unchanged to `fixtures/*.lean.in` to satisfy the registry's module-source
requirements while preserving the original private-declaration audit.
The verifier stages them under `.lake/verification/` before invoking Lean.

The new Challenge and Solution modules were checked with the pinned Lean
toolchain and the previously verified Release 74 library. Both named
theorems in Solution compiled with warnings treated as errors, and
Lean exports of both modules succeeded. `#print axioms` reported only
`propext`, `Classical.choice`, and `Quot.sound` for each Solution theorem.
The unchanged tests and full original axiom audit were rerun against the
previously verified build products and passed (9,723 declarations).

## Additional results for the manuscript

The revised package adds Protocol and Manuscript. Challenge, Solution and
the comparator configuration are unchanged. The local verifier passed for
both the original publication package and the revised copy using the
cached Release 74 build products and pinned dependencies. Lake compiled
the additional modules with warnings treated as errors. The revised check
covers the original audit, two registry statements and thirteen additional
public results. See the [interface audit](interface-audit.txt).

The registry's independent Comparator run remains pending. For a local
build and verification, follow the root README.
