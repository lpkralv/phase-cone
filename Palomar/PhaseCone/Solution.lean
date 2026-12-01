module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import GoldbachBoundaries

@[expose] public noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory Asymptotics
open scoped Topology Interval

set_option linter.unusedVariables false

/-!
# Phase cones for Gamma-weighted atoms of additive Dirichlet series

Each theorem states the premises of its corresponding paper result or supporting lemma.
Codiscrete agreement allows an exceptional set with no accumulation point in the domain of agreement.
Infinite sums and integrals use Lean’s totalized sums and Bochner integrals.
-/

namespace PhaseConePalomar
namespace Phi2HInf

/-- The strip Stirling proposition assumed by the cone theorems. For every closed strip `x₁ ≤ Re z ≤
x₂` with real `x₁ ≤ x₂`, there are real constants `C ≥ 0` and `T₀` such that the relative error
bound `C / |Im z|` holds for every complex `z` in the strip with `|Im z| ≥ T₀`. The leading
approximation is `exp((z − 1/2) log z − z + (1/2) log(2π))`, using the principal complex
logarithm. -/
def StirlingStrip : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → T₀ ≤ |z.im| →
      ‖Complex.Gamma z -
          Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖ ≤
        C / |z.im| *
          ‖Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖

/-- The complex Gamma product `Γ(b + i(u + τ)) Γ(c − iu)` for real inputs `b, c, τ, u`. Mathlib’s
totalized `Complex.Gamma` is zero at the classical poles. The cone strip keeps both factors away
from those poles. -/
def bKerH (b c τ u : ℝ) : ℂ :=
  Gamma ((b : ℂ) + (u + τ : ℝ) * I) * Gamma ((c : ℂ) - (u : ℂ) * I)
end Phi2HInf

/-- The open half-plane `Re s > a`. -/
def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

/-- The open half-plane `Re s > 1`. -/
abbrev HH : Set ℂ := halfPlane 1

/-- For a total function `F : ℂ → ℂ` and any `U ⊆ ℂ`, no positive-radius open disc centered at `z₀`
admits a meromorphic function agreeing with `F` on the overlap with `U` off a relatively closed
discrete set there. -/
def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F

/-- For arbitrary subsets `U, L ⊆ ℂ` and a total function `F : ℂ → ℂ`, every point of `L` has the disc
nonextension property from `U` with codiscrete agreement. Meromorphy of `F` on `U` and containment
of `L` in the boundary of `U` are separate conditions. -/
def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀
namespace PhaseCone
section
open Phi2HInf

/-- Corollary 3.2, same statement in the helper cited in Appendix A for the sector route to Lemma 3.3.
Assume `StirlingStrip`. Fix real `B, Y, K, a, δ` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0` and `0 ≤ δ <
π(1 − B)`. There exists a real `U ≥ Y + 1` that works for every real `τ` with `|τ| ≤ Y`, every
index type `ι : Type`, and every choice of real-valued `b, c, u`, complex coefficients `d` and
distinguished index `i₀ : ι` satisfying the following conditions. Both `bᵢ, cᵢ ∈ [1 − B, B]`, and
`bᵢ + cᵢ` is constant. The heights attain their minimum at `i₀`, with `uᵢ₀ ≥ U`. The minimum
coefficient satisfies `‖dᵢ₀‖ ≥ a`. There is a common unit complex number `ω` with `dᵢ = ω ‖dᵢ‖
exp(iφᵢ)` for real `φᵢ` with `|φᵢ| ≤ δ`. The index bin `I(v) = {i | v ≤ uᵢ < v + 1}` is finite for
every real `v`, and its mass, the sum of `‖dᵢ‖` over `I(v)`, is at most `K log²(v + Y + 4)` for `v
≥ 0`. The bin at the minimum forces `K > 0`. The weighted Gamma-product sum converges absolutely
and is nonzero. -/
theorem sum_bKer_ne_zero_sector (hStir : StirlingStrip) {B Y K a δ : ℝ}
    (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a)
    (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      ∀ {ι : Type} (b c u : ι → ℝ) (d : ι → ℂ) (i₀ : ι),
      (∀ i, b i ∈ Icc (1 - B) B ∧ c i ∈ Icc (1 - B) B) →
      (∀ i, b i + c i = b i₀ + c i₀) → U ≤ u i₀ → (∀ i, u i₀ ≤ u i) → a ≤ ‖d i₀‖ →
      (∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i, ∃ φ : ℝ, |φ| ≤ δ ∧
        d i = ω * (‖d i‖ : ℂ) * exp ((φ : ℂ) * I)) →
      (∀ v : ℝ, {i | u i ∈ Ico v (v + 1)}.Finite) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ᶠ (i) (_hm : i ∈ {i | u i ∈ Ico v (v + 1)}), ‖d i‖) ≤ K * Real.log (v + Y + 4) ^ 2) →
      Summable (fun i => ‖d i * bKerH (b i) (c i) τ (u i)‖) ∧
        ∑' i, d i * bKerH (b i) (c i) τ (u i) ≠ 0 := by
  exact @GoldbachBoundaries.PhaseCone.sum_bKer_ne_zero_sector hStir B Y K a δ hB hB1 hY ha hδ0 hδ

/-- Lemma 3.3 (integer weights, sector route in Appendix A). Assume `StirlingStrip`. Fix real `B, Y,
K` with `1/2 ≤ B < 1` and `Y > 0`. There exists a real `U ≥ Y + 1` that works for every real `τ`
with `|τ| ≤ Y`, every index type `ι : Type`, and every choice of real-valued `b, c, u`, natural-
number weights `q` and distinguished index `i₀ : ι` satisfying the following conditions. Both `bᵢ,
cᵢ ∈ [1 − B, B]`, and `bᵢ + cᵢ` is constant. The heights attain their minimum at `i₀`, with `uᵢ₀ ≥
U`. The minimum weight satisfies `qᵢ₀ ≥ 1`. The index bin `I(v) = {i | v ≤ uᵢ < v + 1}` is finite
for every real `v`, and its mass, the sum of `qᵢ` over `I(v)`, is at most `K log²(v + Y + 4)` for
`v ≥ 0`. The bin at the minimum forces `K > 0`. The weighted Gamma-product sum converges
absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_hinf_of_sector (hStir : StirlingStrip) {B Y K : ℝ}
    (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      ∀ {ι : Type} (b c u : ι → ℝ) (q : ι → ℕ) (i₀ : ι),
      (∀ i, b i ∈ Icc (1 - B) B ∧ c i ∈ Icc (1 - B) B) →
      (∀ i, b i + c i = b i₀ + c i₀) → U ≤ u i₀ → (∀ i, u i₀ ≤ u i) → 1 ≤ q i₀ →
      (∀ v : ℝ, {i | u i ∈ Ico v (v + 1)}.Finite) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ᶠ (i) (_hm : i ∈ {i | u i ∈ Ico v (v + 1)}), (q i : ℝ)) ≤ K * Real.log (v + Y + 4) ^ 2) →
      Summable (fun i => ‖(q i : ℂ) * bKerH (b i) (c i) τ (u i)‖) ∧
        ∑' i, (q i : ℂ) * bKerH (b i) (c i) τ (u i) ≠ 0 := by
  exact @GoldbachBoundaries.PhaseCone.sum_bKer_ne_zero_hinf_of_sector hStir B Y K hB hB1 hY

/-- Theorem 3.1 (polynomial bins). Assume `StirlingStrip`. Fix real `B, Y, K, a, δ, A` with `1/2 ≤ B <
1`, `Y > 0`, `a > 0`, `A ≥ 0` and `0 ≤ δ < π(1 − B)`. There exists a real `U ≥ Y + 1` that works
for every real `τ` with `|τ| ≤ Y`, every index type `ι : Type`, and every choice of real-valued
`b, c, u`, complex coefficients `d` and distinguished index `i₀ : ι` satisfying the following
conditions. Both `bᵢ, cᵢ ∈ [1 − B, B]`, and `bᵢ + cᵢ` is constant. The heights attain their
minimum at `i₀`, with `uᵢ₀ ≥ U`. The minimum coefficient satisfies `‖dᵢ₀‖ ≥ a`. There is a common
unit complex number `ω` with `dᵢ = ω ‖dᵢ‖ exp(iφᵢ)` for real `φᵢ` with `|φᵢ| ≤ δ`. The index bin
`I(v) = {i | v ≤ uᵢ < v + 1}` is finite for every real `v`, and its mass, the sum of `‖dᵢ‖` over
`I(v)`, is at most `K(v + Y + 4)^A` for `v ≥ 0`. The bin at the minimum forces `K > 0` and forces
`K ≥ a` when `A = 0`. The weighted Gamma-product sum converges absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_sector_poly (hStir : StirlingStrip) {B Y K a δ A : ℝ}
    (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a)
    (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      ∀ {ι : Type} (b c u : ι → ℝ) (d : ι → ℂ) (i₀ : ι),
      (∀ i, b i ∈ Icc (1 - B) B ∧ c i ∈ Icc (1 - B) B) →
      (∀ i, b i + c i = b i₀ + c i₀) → U ≤ u i₀ → (∀ i, u i₀ ≤ u i) → a ≤ ‖d i₀‖ →
      (∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i, ∃ φ : ℝ, |φ| ≤ δ ∧
        d i = ω * (‖d i‖ : ℂ) * exp ((φ : ℂ) * I)) →
      (∀ v : ℝ, {i | u i ∈ Ico v (v + 1)}.Finite) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ᶠ (i) (_hm : i ∈ {i | u i ∈ Ico v (v + 1)}), ‖d i‖) ≤ K * (v + Y + 4) ^ A) →
      Summable (fun i => ‖d i * bKerH (b i) (c i) τ (u i)‖) ∧
        ∑' i, d i * bKerH (b i) (c i) τ (u i) ≠ 0 := by
  exact @GoldbachBoundaries.PhaseCone.sum_bKer_ne_zero_sector_poly hStir B Y K a δ A hB hB1 hY ha hA hδ0 hδ

/-- Corollary 3.2 (squared-logarithm bins). Assume `StirlingStrip`. Fix real `B, Y, K, a, δ` with `1/2
≤ B < 1`, `Y > 0`, `a > 0` and `0 ≤ δ < π(1 − B)`. There exists a real `U ≥ Y + 1` that works for
every real `τ` with `|τ| ≤ Y`, every index type `ι : Type`, and every choice of real-valued `b, c,
u`, complex coefficients `d` and distinguished index `i₀ : ι` satisfying the following conditions.
Both `bᵢ, cᵢ ∈ [1 − B, B]`, and `bᵢ + cᵢ` is constant. The heights attain their minimum at `i₀`,
with `uᵢ₀ ≥ U`. The minimum coefficient satisfies `‖dᵢ₀‖ ≥ a`. There is a common unit complex
number `ω` with `dᵢ = ω ‖dᵢ‖ exp(iφᵢ)` for real `φᵢ` with `|φᵢ| ≤ δ`. The index bin `I(v) = {i | v
≤ uᵢ < v + 1}` is finite for every real `v`, and its mass, the sum of `‖dᵢ‖` over `I(v)`, is at
most `K log²(v + Y + 4)` for `v ≥ 0`. The bin at the minimum forces `K > 0`. The weighted Gamma-
product sum converges absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_sector_of_poly (hStir : StirlingStrip) {B Y K a δ : ℝ}
    (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a)
    (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      ∀ {ι : Type} (b c u : ι → ℝ) (d : ι → ℂ) (i₀ : ι),
      (∀ i, b i ∈ Icc (1 - B) B ∧ c i ∈ Icc (1 - B) B) →
      (∀ i, b i + c i = b i₀ + c i₀) → U ≤ u i₀ → (∀ i, u i₀ ≤ u i) → a ≤ ‖d i₀‖ →
      (∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i, ∃ φ : ℝ, |φ| ≤ δ ∧
        d i = ω * (‖d i‖ : ℂ) * exp ((φ : ℂ) * I)) →
      (∀ v : ℝ, {i | u i ∈ Ico v (v + 1)}.Finite) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ᶠ (i) (_hm : i ∈ {i | u i ∈ Ico v (v + 1)}), ‖d i‖) ≤ K * Real.log (v + Y + 4) ^ 2) →
      Summable (fun i => ‖d i * bKerH (b i) (c i) τ (u i)‖) ∧
        ∑' i, d i * bKerH (b i) (c i) τ (u i) ≠ 0 := by
  exact @GoldbachBoundaries.PhaseCone.sum_bKer_ne_zero_sector_of_poly hStir B Y K a δ hB hB1 hY ha hδ0 hδ
end
end PhaseCone
namespace Phi2HInf

/-- Lemma 3.3 (integer weights, original route in Appendix A). Assume `StirlingStrip`. Fix real `B, Y,
K` with `1/2 ≤ B < 1` and `Y > 0`. There exists a real `U ≥ Y + 1` that works for every real `τ`
with `|τ| ≤ Y`, every index type `ι : Type`, and every choice of real-valued `b, c, u`, natural-
number weights `q` and distinguished index `i₀ : ι` satisfying the following conditions. Both `bᵢ,
cᵢ ∈ [1 − B, B]`, and `bᵢ + cᵢ` is constant. The heights attain their minimum at `i₀`, with `uᵢ₀ ≥
U`. The minimum weight satisfies `qᵢ₀ ≥ 1`. The index bin `I(v) = {i | v ≤ uᵢ < v + 1}` is finite
for every real `v`, and its mass, the sum of `qᵢ` over `I(v)`, is at most `K log²(v + Y + 4)` for
`v ≥ 0`. The bin at the minimum forces `K > 0`. The weighted Gamma-product sum converges
absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_hinf (hStir : StirlingStrip) {B Y K : ℝ}
    (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      ∀ {ι : Type} (b c u : ι → ℝ) (q : ι → ℕ) (i₀ : ι),
      (∀ i, b i ∈ Icc (1 - B) B ∧ c i ∈ Icc (1 - B) B) →
      (∀ i, b i + c i = b i₀ + c i₀) → U ≤ u i₀ → (∀ i, u i₀ ≤ u i) → 1 ≤ q i₀ →
      (∀ v : ℝ, {i | u i ∈ Ico v (v + 1)}.Finite) →
      (∀ v : ℝ, 0 ≤ v →
        ∑ᶠ (i) (_hm : i ∈ {i | u i ∈ Ico v (v + 1)}), (q i : ℝ) ≤ K * Real.log (v + Y + 4) ^ 2) →
      Summable (fun i => ‖(q i : ℂ) * bKerH (b i) (c i) τ (u i)‖) ∧
        ∑' i, (q i : ℂ) * bKerH (b i) (c i) τ (u i) ≠ 0 := by
  exact @GoldbachBoundaries.Phi2HInf.sum_bKer_ne_zero_hinf hStir B Y K hB hB1 hY
end Phi2HInf
namespace Phi2Proof

/-- Section 2.4, “Agreement and natural boundaries,” one direction of discwise invariance specialized
to `HH = {Re s > 1}` and globally meromorphic `D`. Let `F, D, H : ℂ → ℂ` and `L ⊆ ℂ`. If `H` has
no meromorphic extension from `HH` at any point of `L` with codiscrete agreement, `D` is
meromorphic on `ℂ`, and `F = D + H` on `HH` off a relatively closed discrete set there, then `F`
has the same nonextension property at every point of `L`. -/
theorem isNaturalBoundary_of_eventuallyEq_add {F D H : ℂ → ℂ} {L : Set ℂ} (hH : IsNaturalBoundary H HH L)
    (hD : MeromorphicOn D univ) (hF : F =ᶠ[codiscreteWithin HH] fun s => D s + H s) :
    IsNaturalBoundary F HH L := by
  exact @GoldbachBoundaries.Phi2Proof.isNaturalBoundary_of_eventuallyEq_add F D H L hH hD hF
end Phi2Proof
end PhaseConePalomar
