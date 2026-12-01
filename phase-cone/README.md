# Phase cones for Gamma-weighted atoms of additive Dirichlet series

The corrected cone paper is available as Hexagon v1 and Zenodo v2. [Hexagon 2611.01111v1](https://hexagonmath.org/2611.01111v1) · [Zenodo v2](https://doi.org/10.5281/zenodo.24551931)

The T₀ and class-one papers cite the pre-correction Zenodo v1. [Zenodo v1](https://doi.org/10.5281/zenodo.24550714)

The paper gives conditions for Gamma-weighted sums to converge absolutely and be nonzero. The main theorem allows polynomial growth of the coefficient mass in unit height bins.

## Formalized results

Project declaration names have the prefix `GoldbachBoundaries.` This README omits shared Lean and Mathlib vocabulary such as `Complex.Gamma`, `MeromorphicOn` and `Set.Icc`.

| Paper result | Lean declaration | Source file |
| --- | --- | --- |
| Theorem 3.1, sector cone with polynomial bins | `PhaseCone.sum_bKer_ne_zero_sector_poly` | [SectorPoly.lean](../GoldbachBoundaries/PhaseCone/SectorPoly.lean) |
| Corollary 3.2, squared-logarithm bins | `PhaseCone.sum_bKer_ne_zero_sector_of_poly` | [SectorPoly.lean](../GoldbachBoundaries/PhaseCone/SectorPoly.lean) |
| Lemma 3.3, integer weights | `Phi2HInf.sum_bKer_ne_zero_hinf` | [sum_bKer_ne_zero_hinf.lean](../GoldbachBoundaries/Phi2HInf/Fill/sum_bKer_ne_zero_hinf.lean) |
| Lemma 3.3, sector proof | `PhaseCone.sum_bKer_ne_zero_hinf_of_sector`, using `PhaseCone.sum_bKer_ne_zero_sector` | [Sector.lean](../GoldbachBoundaries/PhaseCone/Sector.lean) |
| §2.4, one direction of discwise invariance for meromorphic addition | `Phi2Proof.isNaturalBoundary_of_eventuallyEq_add` | [M5Boundary.lean](../GoldbachBoundaries/Phi2/Proof/M5Boundary.lean) |

## Definitions and premises

- Stirling on strips (`Phi2HInf.StirlingStrip`) gives a uniform relative error of order `1 / |Im z|` for the leading Stirling approximation to `Γ(z)` on each fixed vertical strip at large absolute height. [Defs.lean](../GoldbachBoundaries/Phi2HInf/Defs.lean)
- `Phi2HInf.bKerH b c τ u` is the Gamma product `Γ(b + i(u + τ)) Γ(c − iu)`. [Proof/Defs.lean](../GoldbachBoundaries/Phi2HInf/Proof/Defs.lean)
- `NoMeromorphicExtensionAt F U z₀` rules out a meromorphic function on any positive-radius open disc centred at `z₀` that agrees with `F` on the overlap with `U` off a relatively closed discrete set there. `IsNaturalBoundary F U L` requires this at every point of `L` for arbitrary subsets `U, L ⊆ ℂ` and a total function `F : ℂ → ℂ`. Meromorphy of `F` on `U` and containment of `L` in the boundary of `U` are separate conditions. [Defs.lean](../GoldbachBoundaries/Defs.lean)

Challenge gives the complete signatures. The paper’s Appendix A prints the polynomial theorem and shared definitions and describes the other numbered declarations. Its arbitrary index sets are at most countable under the finite-bin and lower-height hypotheses, since the bins at integer heights cover every index. [Challenge](../Palomar/PhaseCone/Challenge.lean)

The sector results assume Stirling on strips and fix a strip `[1 − B, B]` with `1/2 ≤ B < 1` for both real parts. Their sum must be constant across the family. The ordinate sum satisfies `|τ| ≤ Y` for a fixed `Y > 0`. The heights attain a minimum `u₀` at or above a threshold uniform in that window, and a coefficient at that minimum has modulus at least a fixed `a > 0`. All coefficients lie in a common sector of half-angle `0 ≤ δ < π(1 − B)`. Every unit height bin is finite, and bins with nonnegative lower endpoint satisfy the stated polynomial or squared-logarithm bound on coefficient mass. The integer-weight lemma uses nonnegative integer coefficients and squared-logarithm bins. Positivity at the minimum supplies `a = 1`, and the coefficients have sector half-angle zero.

Section 2.4, “Agreement and natural boundaries,” gives the discwise invariance principle. The compared direction specializes it to `HH = {Re s > 1}` and a globally meromorphic correction `D`. If `H` has no meromorphic extension from `HH` at any point of a set `L` with codiscrete agreement and `F = D + H` on `HH` off a relatively closed discrete set there, then `F` has the same nonextension property at every point of `L`.

## Scope

The comparison covers the three numbered cone results and one direction of the supporting boundary-transfer lemma. Endpoint sharpness, the cancellation and minimum-coefficient examples, the Mellin and atom-to-pole or normal-limit arguments, the comparison of `T` and `Φ₂`, and the companion-series applications are outside this comparison. The Liouville question remains open. The private lemma `Phi2Proof.norm_Gamma_half_sq` proves the pointwise Gamma identity used in the examples. [norm_bKer.lean](../GoldbachBoundaries/Phi2/Fill/norm_bKer.lean)

[Check.lean](Check.lean) prints the axiom dependencies of the theorems in the map.

## Palomar

The `PhaseConePalomar` configuration compares two declarations with the Lemma 3.3
statement. Appendix A describes the original integer-weight proof and the sector
route, which uses a helper with the same statement as Corollary 3.2. The comparison
also includes Theorem 3.1, the polynomial-bin route to Corollary 3.2, and the
one-way disc nonextension transfer from §2.4. [Challenge](../Palomar/PhaseCone/Challenge.lean) · [Solution](../Palomar/PhaseCone/Solution.lean)

The submission metadata maps each compared theorem to its paper result or
supporting argument. [Metadata](formalization.yaml) · [Comparator](comparator.json)
