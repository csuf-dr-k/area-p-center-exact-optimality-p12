# Area p-Center Problem: Exact Global Optimality for p = 12

A Lean 4 proof of the exact minimum radius needed to cover the closed unit square with twelve
congruent closed disks, and of the fact that no finite set of demand points attains it.

> **Status.** Kernel-checked and axiom-audited on the authors' development machine on 2026-12-23.
> Independent clean-room rebuild: **pending**. Researcher review: **pending**. Not peer reviewed.

## Results

Let `Q = [0,1]²` and let `ρ(p, S)` be the smallest radius for which `p` closed Euclidean disks with
centers in `Q` cover `S`.

**Exact global optimality.** The minimum radius for twelve disks is

$$
R_{12}=\sqrt{t^*}\approx 0.20227588920818008037,
$$

where `t*` is one coordinate of the unique solution, inside an explicit rational box, of a system of
45 polynomial equations of degree at most two in 45 unknowns. The proof gives

- 0.20227588920818008037 < R₁₂ < 0.20227588920818008038;
- an explicit covering at radius R₁₂ with all centers in `Q`;
- the lower bound: any twelve closed disks of equal radius `r` that cover `Q`, with centers anywhere in the
  plane, have `R₁₂ ≤ r`.

The optimal layout found here agrees numerically with the best covering reported by Nurmela and
Östergård (2000); see [REFERENCES.md](REFERENCES.md).

**Finite non-attainment.** For every finite `V ⊆ Q`, including the empty set, `ρ(12, V) < ρ(12, Q) = R₁₂`.

**Not claimed:** uniqueness of the optimal layout, or anything about infinite proper subsets of `Q`.

## Formal statements

All theorems are in [`cert/P12Cert/Final.lean`](cert/P12Cert/Final.lean) and have no hypotheses.

| Theorem | Content |
|---|---|
| `P12.p12_claims` | All results above in one statement |
| `P12.p12_main` | `ρ(12, Q) = R₁₂`, minimality of `R₁₂`, finite non-attainment |
| `P12.lowerBound` | The lower bound, centers unrestricted |
| `P12.farFieldO` | The far-field statement established by the certificate library |

```lean
theorem p12_claims :
    (∃! z : Fin 45 → ℝ, z ∈ Bx ∧ sysR z = 0) ∧
    ((20227588920818008037 / 10 ^ 20 : ℝ) < R12 ∧ R12 < 20227588920818008038 / 10 ^ 20) ∧
    (∃ F : Fin 12 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R12) ∧
    (∀ (F : Fin 12 → Pt) (r : ℝ), Cover Q F r → R12 ≤ r) ∧
    rho 12 Q = R12 ∧
    IsLeast {r : ℝ | ∃ F : Fin 12 → Pt, Cover Q F r} R12 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 12 (V : Set Pt) < R12) ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 12 (V : Set Pt) < rho 12 Q)
```

Each of the four theorems depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. [REPORT.md](REPORT.md) describes the definitions, the proof and the verification record.

## Repository contents

| Path | Description |
|---|---|
| `cert/P12Cert/` | The complete Lean library: 8,155 modules, 11.47 GB |
| `cert/P12Cert/Base.lean` | Definitions, root, upper bound, near field, reduction, certificate checkers |
| `cert/P12Cert/Final.lean` | The principal theorems |
| `scripts/Audit.lean`, `verify.sh` | Statement and axiom inspection; complete check |
| `verification/` | Logs of the original strict checks and axiom audits |
| `provenance/P12Cert_MANIFEST.sha256` | SHA-256 of every library module |
| `provenance/build_records.csv` | Build time, peak memory and source hash of each module except `Base` |

## Verification

You need Linux, Git, GNU coreutils and [Elan](https://github.com/leanprover/elan). Lean and Mathlib are
pinned at v4.37.0-rc1.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p12.git
cd area-p-center-exact-optimality-p12
bash verify.sh --hashes   # source integrity only
bash verify.sh            # hashes, build, statements and axioms
```

The clone downloads about 1.6 GB and takes about 13 GB of disk space, including Git data.

**The full build is very expensive.** The original build took about 2,590 hours summed over all modules,
about six days on 38 cores, and wrote 61 GB of build products. Peak memory per module was 15.7 GiB at the
median, 27.3 GiB at the 90th percentile and 79 GiB at most. A plain `lake build` starts many modules at once and can exhaust memory. The
original build therefore ran `lake build <module>:olean` for one module per job, with at most 20 jobs at a
time inside a 330 GiB memory limit. `provenance/build_records.csv` lists the cost of each module.

`verify.sh` uses Mathlib's prebuilt cache, which is part of the trust boundary. In this standalone layout the
hash check was run, and `Base`, `Front` and one sample certificate module were built. The full build and
the axiom audit were run in the original workspace, not here.

## Provenance and scope

This is a curated reproducibility supplement. The Lean sources are byte-for-byte those that were verified.
Comments in them cite development files and tools that are not part of this repository and are not
needed for verification. The search engine and generators that produced the certificates are untrusted and
not included; every certificate is checked by the Lean kernel. See [PROVENANCE.md](PROVENANCE.md).

## Authors, citation and license

Pawel Kalczynski and Zvi Drezner — College of Business and Economics, California State
University-Fullerton, Fullerton, CA 92834, USA; Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please cite this repository using [CITATION.cff](CITATION.cff). Related work by the same authors, for
p ≤ 10: *Exact Optimality and Finite Attainment of the Planar p-Center Problem in the Unit Square for
p ≤ 10*, [arXiv:2612.20036](https://doi.org/10.48550/arXiv.2612.20036). That note does not cover p = 12.

Lean formalization, certificate generation and verification scripts were developed with Claude Code
assistance under the authors' direction.

Original software and formal proof sources: [Apache-2.0](LICENSE). Original documentation:
[CC BY 4.0](LICENSE-DOCS). Scope and exclusions: [NOTICE](NOTICE).
