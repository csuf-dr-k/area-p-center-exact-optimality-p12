# p = 12: definitions, proof and verification record

**Status: AXIOM-AUDITED.** Researcher review and an independent clean-room rebuild are pending.

## 1. Definitions

All are in `cert/P12Cert/Base.lean`, namespace `P12`.

- `Pt = ℝ × ℝ`; `sqd u v = (u.1 - v.1)² + (u.2 - v.2)²`, the squared Euclidean distance. Mathlib's own
  distance on `ℝ × ℝ` is the maximum metric and is not used.
- `Q = {x | 0 ≤ x.1 ≤ 1, 0 ≤ x.2 ≤ 1}`, closed.
- `Cover S F r`: `0 ≤ r`, and every `v ∈ S` has some `i` with `sqd v (F i) ≤ r²`. Disks are closed and centers may
  repeat.
- `Feas p S = {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}` and `rho p S = sInf (Feas p S)`.
- `sysR` is the system of 45 equations. The unknowns are six centers (the other six are their images under
  the central inversion of the square), `t = R²`, 11 free witness coordinates and 21 contact weights. The equations are 21
  contact equations, 12 center-equilibrium equations, 11 witness-equilibrium equations and the
  normalization of the weights.
- `Bx` is a rational box of half-width 10⁻³⁵ in every coordinate. `R12` is the square root of the
  `t`-coordinate of the root of `sysR` in `Bx`.

## 2. Structure of the proof

1. **Root (`C0`, `R12_bracket`).** A contraction argument with exact integer certificates shows that `sysR` has exactly
   one root in `Bx`.
2. **Upper bound (`U`).** The clipped Voronoi cells of the twelve centers are verified explicitly, so the
   layout covers `Q` at radius `R12`.
3. **Exact stress (`S1`).** The contact weights give a polynomial identity: if all weighted contacts of any
   twelve points are within squared distance `s`, then `R12² ≤ s`.
4. **Near field (`NF`).** Every covering whose centers lie within 1/96, coordinatewise, of (a dyadic
   approximation of) the optimal layout has radius at least `R12`. This follows from `S1` applied to points of `Q` that are
   equidistant from several centers.
5. **Finite improvement (`N1`).** An explicit direction moves the centers so that every point of `Q` ends up
   strictly closer than `R12` to some center. For a finite `V` one step size works for all its points, so
   `rho 12 V < R12`.
6. **Reduction (`L_of_FF`, `L_of_FFO`).** Centers are projected onto `Q`. Ten fixed anchor points are far enough apart that
   ten distinct centers own them. Symmetries of the square and an exchange of the two free
   centers normalize the layout. The lower bound then follows from the far-field statement: a
   normalized covering with `r < R12` would lie in the near field, after a symmetry and a relabeling.
7. **Far field (`farFieldO`).** A branch-and-bound certificate over the 24 center coordinates proves this
   statement. Its checkers (`runN`, `chkLeaf`) are proved sound in Lean and evaluated by the kernel
   (`decide +kernel`).

## 3. The far-field certificate

- 3,338 frontier regions from a skeleton of 9,549 nodes; 2,045,023 tree nodes in the regions.
- 536,129 leaves closed by relaxation certificates.
- 8,155 modules, 11,469,222,938 bytes of Lean source.
- Boxes have scaled natural-number endpoints (scale 625·2⁶⁴). The far field uses the threshold
  `r² < 409155354/10¹⁰`, which holds whenever `r < R12` (`sq_lt_THq`).

The engine that proposed the certificates uses floating-point arithmetic and heuristics. Nothing in the
proof relies on its output being correct, because the kernel re-checks every certificate exactly.

## 4. Verification record

Environment: Lean 4.37.0-rc1 (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`), Lake 5.0.0, Mathlib v4.37.0-rc1.
Linux, 38 cores, 369 GB RAM.

- **Build.** All 8,155 modules built with exit status 0 and no warnings or errors. `Final.lean` was
  completed on 2026-12-23. For every module except `Base`, `provenance/build_records.csv` gives the cost and
  the SHA-256 of the source that was built.
- **Strict checks** on `Final.lean`, SHA-256
  `01340e73fc659f6602f2b65bdd335d132af659d5b842ce668ef3ea0578968806`. Each consists of a compilation without
  warnings, an axiom audit against an allowlist, and a separate raw `#print axioms`.

| Theorem | Finished (UTC, 2026-12-23) | Logs in `verification/` |
|---|---|---|
| `P12.p12_claims` | 14:54:00 | `run-00065` to `run-00067` |
| `P12.p12_main` | 14:56:32 | `run-00068` to `run-00070` |
| `P12.lowerBound` | 14:59:04 | `run-00071` to `run-00073` |
| `P12.farFieldO` | 15:01:36 | `run-00074` to `run-00076` |

- **Axioms.** All four depend on exactly `propext`, `Classical.choice` and `Quot.sound`.
  `verification/raw_axioms_final.txt` also lists the axioms of 14 supporting declarations and prints the main
  definitions as Lean elaborated them.
- **Source scan.** No `sorry`, `admit`, `axiom`, `native_decide` or `implemented_by` occurs in the library outside
  comments.

## 5. Limitations

1. The library modules were checked by the kernel when Lake built them. The final checks load those build
   products. There has been no independent replay and no clean-room rebuild.
2. The authors have not yet completed their mathematical review of the formal statements.
3. Uniqueness of the optimal layout was not studied.
