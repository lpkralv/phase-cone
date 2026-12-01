# The natural boundary of the filtered prime-pair Dirichlet series

The T₀ paper is available as Hexagon v1 and Zenodo v1. [Hexagon 2611.01112v1](https://hexagonmath.org/2611.01112v1) · [Zenodo v1](https://doi.org/10.5281/zenodo.24551160)

Theorem 4.1 restates the polynomial sector theorem from the phase-cone paper. The T₀ bibliography cites the pre-correction Zenodo v1. The corrected text is Hexagon v1 and Zenodo v2. [Cone Zenodo v1](https://doi.org/10.5281/zenodo.24550714) · [Cone Hexagon 2611.01111v1](https://hexagonmath.org/2611.01111v1) · [Cone Zenodo v2](https://doi.org/10.5281/zenodo.24551931)

The proof of Lemma 3.2 uses the prime-log-series construction from Lemma 2.1 of *Natural boundaries of prime-pair Dirichlet series*. [Hexagon 2611.00971v1](https://hexagonmath.org/2611.00971v1) · [Zenodo](https://doi.org/10.5281/zenodo.24490140)

Under H∞ and the stated classical inputs, the filtered series `T₀` has a meromorphic continuation to `Re s > 1` that agrees pointwise with the defining series on `Re s > 2`. Every meromorphic function on `Re s > 1` that agrees with `T₀` on `Re s > 2` in the codiscrete sense has natural boundary `Re s = 1`.

## Formalized results

Project declaration names have the prefix `GoldbachBoundaries.` This README omits shared Lean and Mathlib vocabulary such as `Complex.Gamma`, `MeromorphicOn` and `EqOn`.

| Paper result | Lean declaration | Source file |
| --- | --- | --- |
| Lemma 3.1, Mellin square | `T0HInf.t0_mellin_sq` | [PrimeMellin.lean](../GoldbachBoundaries/T0HInf/PrimeMellin.lean) |
| Lemma 3.2, defining expansion and remainder estimate | `T0HInf.L_explicit`, `T0HInf.remainder_bound` | [ExplicitFormula.lean](../GoldbachBoundaries/T0HInf/ExplicitFormula.lean) |
| Lemma 3.2, coefficient summability | `T0HInf.summable_norm_zeroCoef` | [ZeroCoefficients.lean](../GoldbachBoundaries/T0HInf/ZeroCoefficients.lean) |
| Proposition 3.3, cutoff | `T0HInf.exists_cutoff` | [Cutoff.lean](../GoldbachBoundaries/T0HInf/Cutoff.lean) |
| Proposition 3.3, correction and continuation | `T0HInf.meromorphicOn_W`, `T0HInf.t0_reg_identity`, `T0HInf.t0_hinf_continuation` | [Regularization.lean](../GoldbachBoundaries/T0HInf/Regularization.lean) |
| Proposition 3.3, ordered pair-sum meromorphy and punctured product limit | `T0HInf.meromorphicOn_C`, `T0HInf.hasResidue_C` | [Catalogue.lean](../GoldbachBoundaries/T0HInf/Catalogue.lean) |
| Theorem 4.1, sector cone with polynomial bins | `PhaseCone.sum_bKer_ne_zero_sector_poly` | [SectorPoly.lean](../GoldbachBoundaries/PhaseCone/SectorPoly.lean) |
| Corollary 4.2(a), full collision atoms | `T0HInf.collisionAtom_ne_zero_of_large_of_sector` | [SectorBridge.lean](../GoldbachBoundaries/T0HInf/SectorBridge.lean) |
| Corollary 4.2(b), critical-line atoms | `T0HInf.criticalAtom_ne_zero_of_large_of_sector` | [SectorBridge.lean](../GoldbachBoundaries/T0HInf/SectorBridge.lean) |
| Auxiliary generalization of the proof of Corollary 4.2 | `T0HInf.pair_family_ne_zero_of_large_of_sector` | [SectorBridge.lean](../GoldbachBoundaries/T0HInf/SectorBridge.lean) |
| Theorem 5.1, filtered prime pairs | `T0HInf.t0_hinf_natural_boundary_of_sector` | [SectorBoundary.lean](../GoldbachBoundaries/T0HInf/SectorBoundary.lean) |
| Proof of Theorem 5.1, normal limit of the critical-line pair sum | `T0HInf.tendsto_eta_criticalC` | [CriticalCatalogue.lean](../GoldbachBoundaries/T0HInf/CriticalCatalogue.lean) |

## Definitions and premises

- `Paper2.T0` is the totalized filtered prime-pair sum for every complex `s`. The proof of Lemma 3.1 establishes absolute convergence on `Re s > 2`. The compared Mellin statement gives integrability and equality on that half-plane. [Paper2/Defs.lean](../GoldbachBoundaries/Paper2/Defs.lean)
- `T0HInf.remainderAbscissa`, `T0HInf.cutoffAbscissa` and `T0HInf.crossingAbscissa` are the abscissae `a`, `b` and `c_*` in the explicit formula and cutoff construction. `T0HInf.IsCutoff E` says that the finite set `E` contains exactly the nontrivial zeta zeros with real part greater than `b`. `T0HInf.T0c` is the totalized continuation expression obtained by dividing the pair sum plus its correction by `Γ(s)`. [T0HInf/Defs.lean](../GoldbachBoundaries/T0HInf/Defs.lean)
- `halfPlane a` is `{s : Re s > a}`, `HH` is `halfPlane 1`, and `lineOne` is `{s : Re s = 1}`. `IsNaturalBoundary F U L` rules out meromorphic extension across each point of `L`, using codiscrete agreement with `F` on the overlap with `U`. [Defs.lean](../GoldbachBoundaries/Defs.lean)
- H∞ (`Paper2.Hinf`) says that for each `δ > 0`, finitely many nontrivial zeta zeros satisfy `Re ρ > 1/2 + δ`.
- Z1 (`Paper2.Z1`) states that conjugation and `ρ ↦ 1 − conj ρ` preserve the nontrivial zeta zeros and their multiplicities.
- Z2 (`Paper2.Z2`) gives the Riemann–von Mangoldt count with logarithmic error and a logarithmic bound on multiplicity in unit height intervals.
- Z3 (`Paper2.Z3`) gives a local expansion of `ζ′/ζ` in terms of zeros within one unit of the height, with a uniform logarithmic error for `−1 ≤ Re z ≤ 2` and `|Im z| ≥ 2`, away from zeros.
- Littlewood's gap estimate (`Paper2.ZLittlewood`) places a zeta-zero ordinate within `O(1 / log log log t)` of each sufficiently large positive height `t`.
- Stirling on strips (`Phi2HInf.StirlingStrip`) gives a uniform relative error of order `1 / |Im z|` in the leading Gamma approximation on every fixed vertical strip at large absolute height.

Challenge gives the full package signatures. The paper’s appendix prints Theorem 5.1. [Challenge](../Palomar/T0Boundary/Challenge.lean)

- The Mellin-square identity holds on `Re s > 2` with no classical zeta or Gamma premises. The explicit-formula identity is definitional. Coefficient summability takes Z1 and Z2. The remainder bound takes H∞, Z1–Z3 and Stirling on strips.
- Cutoff existence takes H∞. Pair-sum meromorphy and the punctured product limit take H∞, Z1 and Z2. The correction and continuation take H∞, Z1–Z3, Stirling on strips and a finite set `E` satisfying `T0HInf.IsCutoff E`.
- The polynomial sector theorem takes Stirling on strips and the same strip, height, sector and bin conditions as in the phase-cone paper. The two filtered-atom results take Z1, Z2 and Stirling. Both fix an ordinate window `|Im s₀| ≤ Y` with `Y > 0` and require a nonempty pair family with both ordinates of every pair larger than a uniform threshold `X > Y` in absolute value. The full collision-atom result also takes H∞.
- The boundary theorem takes H∞, Z1–Z3, Littlewood's gap estimate and Stirling. The critical-line pair-sum limit `T0HInf.tendsto_eta_criticalC` takes Z1 and Z2. Finiteness of the off-line zeros is a condition in the boundary argument that applies this limit.

## Scope

The cutoff and remainder declarations cover the existence of `E`, the defining expansion and the remainder estimate. The bounds `max(B/2, 1/3) < a < 1/2`, `B < 2a < 1`, `1/2 < b`, `a + b < 1` and `c_* < 1` are outside the compared signatures. The last bound makes the correction domain cross `Re s = 1`. The two `C₀` declarations give meromorphy and the punctured product limit, hence its Laurent residue and at-most-simple pole behavior. Local finiteness of candidate sums and the normalized continuation residue where the correction is regular are outside the comparison. The comparison with earlier arguments for `T` and `Φ₂` and the discussion of deriving H∞ from RH are expository.

[Check.lean](Check.lean) prints the axiom dependencies of the theorems in the map.

## Palomar

The `T0BoundaryPalomar` declarations cover continuation and the natural
boundary under H∞ and the stated classical inputs. The comparison includes the
Mellin identity, cutoff and correction, the ordered pair sum, the independent
polynomial sector theorem and the filtered atoms. [Challenge](../Palomar/T0Boundary/Challenge.lean) · [Solution](../Palomar/T0Boundary/Solution.lean)

The paper cites the repository’s `v1.0` release at commit `82f618bc4a9491668c43a8dcd948ea933aa6aa75` with Lean 4.34.0. The submission snapshot is on `palomar-v4.35` and uses Lean 4.35.0. Its metadata maps each compared theorem to a paper result or supporting argument. [Metadata](formalization.yaml) · [Comparator](comparator.json)
