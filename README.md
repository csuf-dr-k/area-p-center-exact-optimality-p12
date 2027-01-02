# Area p-Center Problem: Exact Global Optimality for p = 12

## Obtaining the repository

Clone the repository using Git, then follow the
independent verification instructions below.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p12.git
cd area-p-center-exact-optimality-p12
```

Git, Elan and internet access for obtaining the pinned
Lean and Mathlib dependencies are required. The clone
downloads about 1.6 GB and takes about 13 GB on disk.

## Mathematical Results

### Exact Global Optimality

The minimum radius required to cover the closed unit square
with twelve congruent closed disks is exactly

$$
R_{12}=\sqrt{t^*}\approx 0.20227588920818008037,
$$

where the algebraic number $t^*$ is characterized by the
unique solution of a polynomial system within a certified
rational box.

The system has 45 equations of degree at most two in
45 unknowns. It describes a layout that is symmetric about
the center of the square.
The certified bracket is

$$
0.20227588920818008037<R_{12}<0.20227588920818008038.
$$

The proof establishes a constructive upper bound and a
global lower bound, with disk centers unrestricted in
the Euclidean plane.

The layout and its radius agree with the best covering
reported by Nurmela and Östergård (2000), which was found
numerically.

### Finite Non-Attainment

For every finite subset $V$ of the closed unit square $Q$,

$$
\rho(12,V)<\rho(12,Q)=R_{12}.
$$

Consequently, no finite demand set contained in the unit
square attains the continuous 12-center optimal radius.

Uniqueness of the optimal layout is not claimed.

## Formal Verification

The principal Lean theorems are:

| Theorem | Mathematical result |
|---|---|
| `P12.p12_claims` | All results above in one statement |
| `P12.p12_main` | Exact global optimality, finite non-attainment and the far-field statement |
| `P12.lowerBound` | Global lower bound |
| `P12.U` | Constructive upper bound |
| `P12.C0` | Existence and uniqueness of the algebraic root |
| `P12.R12_bracket` | Numerical bracket of the optimal radius |
| `P12.N1` | Strict improvement for finite demand sets |

Verification status:

- All 8,155 Lean library modules: PASS
- Strict verification of principal theorems: PASS
- Axiom audits: PASS
- Unauthorized axioms: None
- Independent researcher review: Pending

The principal theorems depend only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Proof Methodology

The proof combines analytical geometry, certified
algebraic root isolation, an exact stress identity,
near-field analysis, and a kernel-checked far-field
branch-and-bound certificate. Configurations that come close
to the optimal radius are excluded by relaxation certificates
based on moving witness points.

The computational certificate includes:

- 3,338 frontier regions
- 536,490 relaxation certificates (the report counts the
  536,129 of the search tasks; 336 more are in the skeleton
  and 25 more come from certificates that were split again)
- 8,155 Lean library modules
- 11.47 GB of Lean source

The certificate generators are untrusted. Certificate
validity is established by proved-sound Lean checkers
and verified by the Lean kernel.

## Repository Structure

| Path | Description |
|---|---|
| `cert/P12Cert/` | Complete formally verified certificate library |
| `cert/P12Cert/Final.lean` | Principal mathematical theorems |
| `cert/P12Cert/Base.lean` | Definitions, supporting proofs and certificate checkers |
| `generators/` | Generators of the supporting proofs |
| `parts/`, `leaf/` | Sources of the supporting proofs and checkers |
| `discovery/` | Far-field search, certificate programs and recorded search data |
| `handoff/data/` | Numerical input data |
| `REGENERATION.md` | How to generate the certificates again |
| `REPORT.md` | Detailed mathematical and verification report |
| `verification/` | Original strict checks and axiom audits |
| `provenance/` | Library manifest and build records |
| `scripts/Audit.lean` | Theorem and axiom inspection |
| `verify.sh` | Complete automated check |
| `PUBLICATION_SHA256SUMS` | SHA-256 source integrity manifest |

## Reproducibility

- Lean: v4.37.0-rc1
- Mathlib: v4.37.0-rc1
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

After installing Lean through Elan, the intended
verification commands are:

    lake exe cache get
    lake build P12Cert.Final

Building `P12Cert.Final` verifies the principal exact global
optimality and finite non-attainment theorems, not just
the supporting localization certificates.

The script `verify.sh` runs the same build together with the
source integrity check and the axiom audit:

    bash verify.sh

The complete certificate library is computationally
expensive to build. The original build took about 2,590 hours
summed over all modules, or about six days on 38 cores, and
wrote 61 GB of build products. Peak memory per module was
15.7 GiB at the median and 79 GiB at most.

A plain `lake build` starts many modules at once and can
exhaust memory. The original build ran
`lake build P12Cert.<module>:olean` with one module per job,
and at most 20 jobs in parallel inside a 330 GiB memory limit.

The researcher confirmed the replicability of this proof on
December 31, 2026; see [PROVENANCE.md](PROVENANCE.md). The
programs that generated the certificates are included, but are
not required for Lean kernel verification.


### Independent theorem and axiom inspection

After building `P12Cert.Final`, the principal theorems
can be inspected directly by importing that module.

The commands use a temporary Lean file and leave the
original verified source unchanged.

```bash
(
    set -e
    AUDIT=$(mktemp --suffix=.lean AuditXXXXXX)
    trap 'rm -f "$AUDIT"' EXIT
    printf 'import P12Cert.Final\n' > "$AUDIT"

    cat >> "$AUDIT" <<'LEAN'

#check P12.p12_claims
#check P12.p12_main

#print axioms P12.p12_claims
#print axioms P12.p12_main
#print axioms P12.lowerBound
LEAN

    lake env lean "$AUDIT"
)
```

The expected axiom dependencies for the principal theorems are:

```text
[propext, Classical.choice, Quot.sound]
```

No additional axioms or admitted proof obligations are expected.
In particular, an occurrence of `sorryAx` in the principal theorem
dependencies must not be accepted as a successful verification.

The `#check` commands display the formal mathematical statements.
The `#print axioms` commands report their transitive axiom
dependencies.

An ordinary compilation may produce no output when successful.
Check the process exit status and review any errors or warnings.
The axiom audit provides an additional independent check of the
assumptions underlying the stated results.


### Source Integrity

From the repository root, execute:

    sha256sum --strict --quiet -c PUBLICATION_SHA256SUMS

This manifest covers the build configuration, the verification
scripts, the research report, the certificate programs and the
publication documents. The Lean library has its own manifest:

    (cd cert && sha256sum --strict --quiet -c ../provenance/P12Cert_MANIFEST.sha256)

Alternatively, `bash verify.sh --hashes` checks both.

Verified SHA-256 of `P12Cert/Final.lean`:

    01340e73fc659f6602f2b65bdd335d132af659d5b842ce668ef3ea0578968806

## Computational certificate regeneration

The repository also contains the programs and data that
produced the certificates:

- Generators of the supporting proofs.
- The far-field search program and its options.
- The exact replay of the search output and the writer of the
  Lean modules.
- A list of all 3,338 tasks of the search.

These programs are untrusted and are not needed for formal
verification. They use only files of this repository.

[REGENERATION.md](REGENERATION.md) gives the commands, the tests
and the original cost. As a quick check, the following commands
regenerate 5 random tasks and compare them with the
published library:

    cd discovery
    python3 reproduce12.py --random 5

They need Python 3 and a C++ compiler.

On December 31, 2026 the supporting proofs, the constants, the
acceptance boxes, the search skeleton and 49 of the
3,338 tasks were generated again in a separate folder.
All of them were identical to the published files. The full
search, about 669 hours of processor time, was not repeated.

## Research Provenance

- Researcher: Pawel Kalczynski
- Institution: California State University, Fullerton
- Original repository: MathResearch
- Original project: Research/ExactOptimalityP12
- Final verified step: S0007
- First complete verification: December 23, 2026, 14:54:00 UTC
- Original research report: December 23, 2026

The verified proof sources were preserved without modification.

The original research report is retained as a historical
record. Its remarks on archive status and pending steps
describe the situation when it was written.

## Publication scope and independent reproducibility

This repository is an academic reproducibility supplement,
not a complete chronological archive of the research process.

The authoritative mathematical sources and their required Lean
certificate modules have been preserved without modification.

The original research repositories and their historical Git
commits are maintained separately and privately.

Independent formal verification requires only Lean, Mathlib,
Lake, and the supplied Lean source files. Python, commercial
optimization solvers, AI systems, and custom verification
scripts are not required.

The optional computational generators and data are retained
for transparency and certificate regeneration. The complete
search has not been repeated.

The research report and comments in the source files may
refer to other projects of the authors, intermediate files or
original execution logs that are not included. Such references
do not imply additional requirements for formal verification or
for certificate regeneration.

The original successful compilation and axiom-audit records
are supplied under the verification directories.

The researcher confirmed the replicability of this proof on December 31, 2026. Independent human mathematical review remains separate.

## Literature

See [REFERENCES.md](REFERENCES.md) for DOI links and
institutional publication records.

## Publication source integrity

The Lean sources are byte-for-byte those that were verified
on December 23, 2026. To check them against the manifest of the
original library, execute from the repository root:

```bash
(cd cert && sha256sum --strict --quiet -c ../provenance/P12Cert_MANIFEST.sha256)
```

The SHA-256 of the manifest itself is

    93ad61552e51ad8365370a22d04e860d23ac1eb37d997b8ce39404b71ec0d3c3

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please cite both the research note and the archived proof artifact when using these results:

- **Research note:** Kalczynski, P., Drezner, Z., and Brimberg, J. (2027).
  *Exact Optimality and Finite Nonattainment of the Planar p-Center Problem in the Unit Square for p = 11, 12, 13*.
  ProofForum, version 1. [PF:2027.000072](https://www.proofforum.org/abs/PF:2027.000072/v1).
- **Proof archive:** Version 1.0.0, [DOI: 10.5281/zenodo.25836245](https://doi.org/10.5281/zenodo.25836245),
  corresponding to Git commit `cc26e1f9d213d02320577efa6efeb47b737a0b7d` and tag `v1.0.0`.
- **Related research note for p &le; 10:** Kalczynski, P., Drezner, Z., and Brimberg, J. (2026).
  *Exact Optimality and Finite Attainment of the Planar p-Center Problem in the Unit Square for p &le; 10*.
  arXiv:2612.20036v1. [DOI: 10.48550/arXiv.2612.20036](https://doi.org/10.48550/arXiv.2612.20036).

[CITATION.cff](CITATION.cff) supplies citation metadata for the archived
software and identifies the research note as the preferred academic citation.
The current branch contains post-release citation documentation; the original
release and its archived proof files remain unchanged.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The replication of the proof is recorded in [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
