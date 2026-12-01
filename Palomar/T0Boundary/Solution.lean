module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GoldbachBoundaries

@[expose] public noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory Asymptotics
open scoped Topology Interval

set_option linter.unusedVariables false

/-!
# The natural boundary of the filtered prime-pair Dirichlet series

Each theorem states the premises of its corresponding paper result or supporting lemma.
Codiscrete agreement allows an exceptional set with no accumulation point in the domain of agreement.
Infinite sums and integrals use Lean’s totalized sums and Bochner integrals.
-/

namespace T0BoundaryPalomar
namespace Phi2HInf

/-- Uniform strip Stirling premise. On every fixed real-part strip, at sufficiently large absolute
imaginary part, the relative error of the leading Gamma approximation exp((z − 1/2) Log z − z +
(1/2) log(2π)) is O(1/|Im z|), with the principal logarithm. -/
def StirlingStrip : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → T₀ ≤ |z.im| →
      ‖Complex.Gamma z -
          Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖ ≤
        C / |z.im| *
          ‖Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖
end Phi2HInf

/-- The open right half-plane Re s > a. -/
def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

/-- The half-plane Re s > 1. -/
abbrev HH : Set ℂ := halfPlane 1

/-- The vertical line Re s = 1. -/
def lineOne : Set ℂ := {s | s.re = 1}

/-- The distinct zeta zeros in the open critical strip 0 < Re ρ < 1. -/
def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- For any complex `ρ`, the meromorphic order of ζ at `ρ` converted to a natural number.
On nontrivial zeros this is the multiplicity. Infinite or negative orders are sent to zero. -/
def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat

/-- The Möbius function, cast to complex values. -/
abbrev mu (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- A finite punctured product limit. As `z` tends to `a` with `z ≠ a`, `(z − a) f(z)` tends to `c`.
For a meromorphic germ this allows a regular point or a simple pole, with `c` equal to its Laurent
residue. -/
def HasResidue (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun s => (s - a) * f s) (𝓝[≠] a) (𝓝 c)

/-- For a total function `F : ℂ → ℂ` and any `U ⊆ ℂ`, no positive-radius open disc centered at `z₀`
admits a meromorphic function agreeing with `F` on the overlap with `U` off a relatively closed
discrete set there. -/
def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F

/-- For arbitrary subsets `U, L ⊆ ℂ` and a total function `F : ℂ → ℂ`, every point of `L` has the disc
nonextension property from `U` with codiscrete agreement. Meromorphy of `F` on `U` and containment
of `L` in the boundary of `U` are separate conditions. Theorem 5.1 supplies meromorphy and
specifies the half-plane and boundary line. -/
def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀
namespace Phi2HInf

/-- Ordered pairs of nontrivial zeta zeros whose complex sum is s. -/
def collisionIdx (s : ℂ) := {p : NontrivialZeros × NontrivialZeros //
  (p.1 : ℂ) + p.2 = s}

/-- The Gamma product Γ(b + i(u + τ)) Γ(c − iu). -/
def bKerH (b c τ u : ℝ) : ℂ :=
  Gamma ((b : ℂ) + (u + τ : ℝ) * I) * Gamma ((c : ℂ) - (u : ℂ) * I)

/-- The nontrivial zeta zeros on the critical line Re ρ = 1/2. -/
abbrev CriticalZero := {ρ : NontrivialZeros // (ρ : ℂ).re = 1 / 2}

/-- The complex value of a critical-line zero. -/
def criticalVal (ρ : CriticalZero) : ℂ := ρ.1

/-- Ordered pairs of critical-line zeros with complex sum 1 + iτ. -/
def criticalPairIdx (τ : ℝ) := {p : CriticalZero × CriticalZero //
  criticalVal p.1 + criticalVal p.2 = 1 + τ * I}
end Phi2HInf
namespace Paper2

/-- The supremum B of real parts of nontrivial zeta zeros. -/
def Bsup : ℝ := sSup (re '' NontrivialZeros)

/-- H∞. For every δ > 0 only finitely many nontrivial zeta zeros have real part greater than 1/2 + δ. -/
def Hinf : Prop := ∀ δ : ℝ, 0 < δ → {ρ | ρ ∈ NontrivialZeros ∧ 1 / 2 + δ < ρ.re}.Finite

/-- The paper’s Z1. Conjugation and reflection ρ ↦ 1 − conjugate(ρ) preserve the nontrivial zeta zeros
and their multiplicities. -/
def Z1 : Prop :=
  ∀ ρ ∈ NontrivialZeros,
    (conj ρ ∈ NontrivialZeros ∧ zetaMult (conj ρ) = zetaMult ρ) ∧
      (1 - conj ρ ∈ NontrivialZeros ∧ zetaMult (1 - conj ρ) = zetaMult ρ)

/-- The count N(t) of nontrivial zeta zeros with 0 < Im ρ ≤ t, with multiplicities. -/
def Nzero (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ 0 < ρ.im ∧ ρ.im ≤ t}, (zetaMult ρ : ℝ)

/-- The paper’s Z2. The Riemann–von Mangoldt formula for `N(t)` has main term `(t/(2π)) log(t/(2π)) −
t/(2π)` and error `O(log t)` as `t → +∞`. The increment `N(t + 1) − N(t)` is bounded by `C₁ log(t
+ 3)` for all `t ≥ 0` with a common `C₁`. -/
def Z2 : Prop :=
  (∃ C : ℝ, ∀ᶠ t in atTop,
      |Nzero t - (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi))| ≤
        C * Real.log t) ∧
    ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)

/-- The paper’s Z3. For `−1 ≤ Re z ≤ 2` and `|Im z| ≥ 2` where `ζ(z) ≠ 0`, the logarithmic derivative
of `ζ` differs from the sum of `m(ρ)/(z − ρ)` over distinct nontrivial zeros with `|Im ρ − Im z| ≤
1` by a uniform `O(log |Im z|)`. -/
def Z3 : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|

/-- Littlewood’s gap premise. There is a constant a such that for every sufficiently large positive t,
some nontrivial zeta zero has ordinate at distance less than a/log log log t from t. -/
def ZLittlewood : Prop :=
  ∃ a : ℝ, ∀ᶠ t in atTop, ∃ ρ ∈ NontrivialZeros,
    |ρ.im - t| < a / Real.log (Real.log (Real.log t))

/-- The sum of the specified weight W(s,p,q) over ordered prime pairs. -/
def Dser (W : ℂ → ℕ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' pq : Nat.Primes × Nat.Primes, W s (pq.1 : ℕ) (pq.2 : ℕ)

/-- The filtered factor (p + q)^(−s) times 1 − s + s(s + 1)pq/(p + q)². -/
def W0 (s : ℂ) (p q : ℕ) : ℂ :=
  (((p + q : ℕ) : ℂ)) ^ (-s) * (1 - s + s * (s + 1) * ((p * q : ℕ) : ℂ) / (((p + q : ℕ) : ℂ)) ^ 2)

/-- The filtered factor W₀ multiplied by log p log q. -/
def W0log (s : ℂ) (p q : ℕ) : ℂ := (Real.log p : ℂ) * (Real.log q : ℂ) * W0 s p q

/-- The totalized sum of `log p log q W₀` over ordered prime pairs, defined for every complex `s`. The
proof of Lemma 3.1 establishes absolute convergence on `Re s > 2`. -/
def T0 (s : ℂ) : ℂ := Dser W0log s
end Paper2
namespace TIdentity

/-- The exponential prime sum Σₚ log(p) exp(−px), used at x > 0. -/
def Fw (t : ℝ) : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) * Real.exp (-((p : ℕ) * t))
end TIdentity
namespace Phi2Proof

/-- The zeta-zero Gamma weight m(ρ)Γ(ρ). -/
def zeroCoef (ρ : ℂ) : ℂ := (zetaMult ρ : ℂ) * Gamma ρ
end Phi2Proof

/-- For every complex `z`, the totalized expression `−(deriv ζ z / ζ z)`.
It represents the negative logarithmic derivative where ζ is holomorphic and nonzero. -/
def negLogDerivZeta (z : ℂ) : ℂ := -(deriv riemannZeta z / riemannZeta z)

/-- The n-th term μ(n)ψ(nz) of the Möbius expansion of the prime log series. -/
def sigmaTerm (n : ℕ) (z : ℂ) : ℂ := mu n * negLogDerivZeta (n * z)

/-- The totalized Möbius-series expression used for `Q` in the proof of Lemma 3.2. That proof
establishes agreement with the prime log series on `Re z > 1` and meromorphy on `Re z > 0`. -/
def Qcont (z : ℂ) : ℂ := ∑' n : ℕ, sigmaTerm n z
namespace T0HInf
section
open Paper2
open Phi2HInf (StirlingStrip)

/-- The prime heat sum Fₚ(x) = Σₚ log(p) exp(−px), used at x > 0. -/
abbrev Fp := TIdentity.Fw

/-- The sum obtained by differentiating each prime summand of `Fₚ`. The proof of Lemma 3.1 identifies
it with `Fₚ′(x)` for `x > 0`. -/
def FpPrime (x : ℝ) : ℝ :=
  ∑' p : Nat.Primes, -((p : ℕ) : ℝ) * Real.log (p : ℕ) * Real.exp (-((p : ℕ) * x))

/-- For every real `x`, the complex cast of `Fp x + x * FpPrime x`.
On `x > 0`, the paper’s proof of Lemma 3.1 identifies `FpPrime x` with the derivative of `Fp`. -/
def L (x : ℝ) : ℂ := (Fp x + x * FpPrime x : ℝ)

/-- The filtered zero coefficient Aρ = m(ρ)(ρ − 1)Γ(ρ). -/
def zeroCoef (ρ : ℂ) : ℂ := (ρ - 1) * Phi2Proof.zeroCoef ρ

/-- The explicit zero contribution U(x) = Σρ Aρ x^(−ρ) of Lemma 3.2. -/
def U (x : ℝ) : ℂ := ∑' ρ : NontrivialZeros, zeroCoef ρ * (x : ℂ) ^ (-(ρ : ℂ))

/-- The prime-square coefficient k = −√π/4 of Lemma 3.2. -/
def primeSquareCoef : ℂ := -(Real.sqrt Real.pi : ℂ) / 4

/-- The remainder abscissa a = (1/2 + max(B/2, 1/3))/2 in Lemma 3.2. -/
def remainderAbscissa : ℝ := (1 / 2 + max (Bsup / 2) (1 / 3)) / 2

/-- The zero cutoff b = 3/4 − a/2 in Proposition 3.3. -/
def cutoffAbscissa : ℝ := 3 / 4 - remainderAbscissa / 2

/-- The abscissa c_* = max(B, a + b) in Proposition 3.3. -/
def crossingAbscissa : ℝ := max Bsup (remainderAbscissa + cutoffAbscissa)

/-- The condition that the finite set E consists of exactly the nontrivial zeta zeros with real part
greater than b. -/
def IsCutoff (E : Finset NontrivialZeros) : Prop :=
  ∀ ρ : NontrivialZeros, ρ ∈ E ↔ cutoffAbscissa < (ρ : ℂ).re

/-- The finite part U_E(x) of U(x), restricted to zeros in E. -/
def exceptionalU (E : Finset NontrivialZeros) (x : ℝ) : ℂ :=
  ∑ ρ ∈ E, zeroCoef ρ * (x : ℂ) ^ (-(ρ : ℂ))

/-- The remaining zero contribution U_c(x) = U(x) − U_E(x). -/
def residualU (E : Finset NontrivialZeros) (x : ℝ) : ℂ := U x - exceptionalU E x

/-- The remainder R(x) after subtracting U(x) and the prime-square term k x^(−1/2) from L(x). -/
def R (x : ℝ) : ℂ := L x - U x - primeSquareCoef * (x : ℂ) ^ (-(1 / 2 : ℂ))

/-- The Mellin integral E_L(z) of L(x) over x > 1. -/
def EL (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), L x * (x : ℂ) ^ (z - 1)

/-- The Mellin integral E₂⁽⁰⁾(s) of L(x)² over x > 1. -/
def E2 (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), L x ^ 2 * (x : ℂ) ^ (z - 1)

/-- The single-zero sum S(z) = Σρ Aρ/(z − ρ).
This is a totalized sum defined for every complex argument. Each summand with zero denominator
evaluates to zero. -/
def singleC (z : ℂ) : ℂ := ∑' ρ : NontrivialZeros, zeroCoef ρ / (z - ρ)

/-- Totalized expression for the meromorphic germ of the remainder transform in the proof of
Proposition 3.3. Values at removable singularities are given by Lean’s totalized operations. -/
def Rhat (z : ℂ) : ℂ :=
  (1 - z) * Gamma z * Qcont z - EL z - singleC z - primeSquareCoef / (z - 1 / 2)

/-- The part of L² combining the residual zero term with R, the prime-square term with R, and R², as in
the bracket in the proof of Proposition 3.3. -/
def regularError (E : Finset NontrivialZeros) (x : ℝ) : ℂ :=
  2 * residualU E x * R x + 2 * primeSquareCoef * (x : ℂ) ^ (-(1 / 2 : ℂ)) * R x + R x ^ 2

/-- The Mellin integral H₀ of the regular error on 0 < x ≤ 1. -/
def H (E : Finset NontrivialZeros) (s : ℂ) : ℂ :=
  ∫ x in Ioc (0 : ℝ) 1, regularError E x * (x : ℂ) ^ (s - 1)

/-- Totalized expression for the correction `W₀` of Proposition 3.3 for a chosen finite set `E`. Its
terms are the tail integral of `L²`, the prime-square and single-zero terms, finitely many shifted
remainder transforms, and `H₀`. Values at removable singularities are given by Lean’s totalized
operations. -/
def W (E : Finset NontrivialZeros) (s : ℂ) : ℂ :=
  E2 s + primeSquareCoef ^ 2 / (s - 1) + 2 * primeSquareCoef * singleC (s - 1 / 2) +
    2 * (∑ ρ ∈ E, zeroCoef ρ * Rhat (s - ρ)) + H E s

/-- The Cauchy sum C₀(s) over ordered nontrivial zero pairs, with numerator Aρ Aρ′ and denominator s −
ρ − ρ′.
This is a totalized sum defined for every complex argument. Each summand with zero denominator
evaluates to zero. -/
def C (s : ℂ) : ℂ := ∑' p : NontrivialZeros × NontrivialZeros,
  zeroCoef p.1 * zeroCoef p.2 / (s - p.1 - p.2)

/-- The sum of products Aρ Aρ′ over all ordered nontrivial zero pairs with sum s. -/
def collisionAtom (s : ℂ) : ℂ := ∑' p : Phi2HInf.collisionIdx s,
  zeroCoef p.1.1 * zeroCoef p.1.2

/-- Totalized continuation expression of Proposition 3.3, obtained by dividing the pair sum `C₀` plus
the correction `W₀` for `E` by `Γ`. Values at removable singularities are given by Lean’s
totalized operations. -/
def T0c (E : Finset NontrivialZeros) (s : ℂ) : ℂ := (C s + W E s) / Gamma s

/-- The Cauchy sum over ordered pairs of critical-line zeros, with numerator Aρ Aρ′ and denominator s −
ρ − ρ′.
This is a totalized sum defined for every complex argument. Each summand with zero denominator
evaluates to zero. -/
def criticalC (s : ℂ) : ℂ := ∑' p : Phi2HInf.CriticalZero × Phi2HInf.CriticalZero,
  zeroCoef (Phi2HInf.criticalVal p.1) * zeroCoef (Phi2HInf.criticalVal p.2) /
    (s - Phi2HInf.criticalVal p.1 - Phi2HInf.criticalVal p.2)

/-- The sum of products Aρ Aρ′ over all ordered critical-line zero pairs with sum 1 + iτ. -/
def criticalAtom (τ : ℝ) : ℂ := ∑' p : Phi2HInf.criticalPairIdx τ,
  zeroCoef (Phi2HInf.criticalVal p.1.1) * zeroCoef (Phi2HInf.criticalVal p.1.2)
end
end T0HInf
namespace PhaseCone
section
open Phi2HInf

/-- Theorem 4.1. Assume Stirling on strips and fix real `B, Y, K, κ, δ, A` with `1/2 ≤ B < 1`, `Y >
0`, `κ > 0`, `A ≥ 0` and `0 ≤ δ < π(1 − B)`. Lean names `κ` as `a`. There exists a real `U ≥ Y +
1` that works for every real `τ` with `|τ| ≤ Y` and every family indexed by `ι : Type` with `bᵢ,
cᵢ, uᵢ : ℝ` and `dᵢ : ℂ`. Both real parts lie in `[1 − B, B]` and their sum is constant. The
heights attain a minimum `uᵢ₀ ≥ U` with `‖dᵢ₀‖ ≥ κ`. There is a common unit direction `ω` with `dᵢ
= ω ‖dᵢ‖ exp(iφᵢ)` and `|φᵢ| ≤ δ` for real `φᵢ`. For every real `v`, the index bin `I(v) = {i | v
≤ uᵢ < v + 1}` is finite. For `v ≥ 0` the sum of `‖dᵢ‖` over `I(v)` is at most `K(v + Y + 4)^A`.
The weighted Gamma-product sum converges absolutely and is nonzero. -/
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
end
end PhaseCone
namespace T0HInf
section
open Paper2
open Phi2HInf

/-- Auxiliary generalization of the proof of Corollary 4.2. Assume Z1, Z2, Stirling on strips, `1/2 ≤
B < 1` and `Y > 0`. There is `X > Y` such that for every complex `s` with `|Im s| ≤ Y` and every
injective family `p : ι → collisionIdx s` with `ι : Type` nonempty, if both real parts of every pair
lie in `[1 − B, B]` and both ordinates of every pair have modulus greater than `X`, the sum of
`Aρ Aρ′` over the family is nonzero. -/
theorem pair_family_ne_zero_of_large_of_sector (hZ1 : Z1) (hZ2 : Z2) (hStir : StirlingStrip)
    {B Y : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) :
    ∃ X : ℝ, Y < X ∧ ∀ s : ℂ, |s.im| ≤ Y →
      ∀ {ι : Type} (p : ι → collisionIdx s), Function.Injective p → Nonempty ι →
      (∀ i, ((p i).1.1 : ℂ).re ∈ Icc (1 - B) B ∧ ((p i).1.2 : ℂ).re ∈ Icc (1 - B) B) →
      (∀ i, X < |((p i).1.1 : ℂ).im| ∧ X < |((p i).1.2 : ℂ).im|) →
      (∑' i, zeroCoef (p i).1.1 * zeroCoef (p i).1.2) ≠ 0 := by
  exact @GoldbachBoundaries.T0HInf.pair_family_ne_zero_of_large_of_sector hZ1 hZ2 hStir B Y hB hB1 hY

/-- Corollary 4.2(a), full collision atom. Assume H∞, Z1, Z2, Stirling on strips and Y > 0. There is X
> Y such that for each complex s with |Im s| ≤ Y, if the set of ordered nontrivial zero pairs with
sum s is nonempty and both ordinates of every pair have modulus greater than X, its atom is
nonzero. -/
theorem collisionAtom_ne_zero_of_large_of_sector (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2)
    (hStir : StirlingStrip) {Y : ℝ} (hY : 0 < Y) :
    ∃ X : ℝ, Y < X ∧ ∀ s : ℂ, |s.im| ≤ Y → Nonempty (collisionIdx s) →
      (∀ p : collisionIdx s, X < |(p.1.1 : ℂ).im| ∧ X < |(p.1.2 : ℂ).im|) →
      collisionAtom s ≠ 0 := by
  exact @GoldbachBoundaries.T0HInf.collisionAtom_ne_zero_of_large_of_sector hH hZ1 hZ2 hStir Y hY

/-- Corollary 4.2(b), critical-line atom. Assume Z1, Z2, Stirling on strips and Y > 0. There is X > Y
such that for each real τ with |τ| ≤ Y, if the set of ordered critical-line zero pairs with sum 1 +
iτ is nonempty and both ordinates of every pair have modulus greater than X, its atom is nonzero. -/
theorem criticalAtom_ne_zero_of_large_of_sector (hZ1 : Z1) (hZ2 : Z2) (hStir : StirlingStrip)
    {Y : ℝ} (hY : 0 < Y) : ∃ X : ℝ, Y < X ∧
      ∀ τ : ℝ, |τ| ≤ Y → Nonempty (criticalPairIdx τ) →
        (∀ p : criticalPairIdx τ,
          X < |(criticalVal p.1.1).im| ∧ X < |(criticalVal p.1.2).im|) → criticalAtom τ ≠ 0 := by
  exact @GoldbachBoundaries.T0HInf.criticalAtom_ne_zero_of_large_of_sector hZ1 hZ2 hStir Y hY
end
section
open Paper2
open Phi2HInf (StirlingStrip)

/-- Proposition 3.3, cutoff existence. Assume H∞. A finite set E of nontrivial zeta zeros contains
exactly the zeros with real part greater than the cutoff abscissa b. -/
theorem exists_cutoff (hH : Hinf) : ∃ E : Finset NontrivialZeros, IsCutoff E := by
  exact @GoldbachBoundaries.T0HInf.exists_cutoff hH

/-- Lemma 3.2, defining expansion. For each real x, the defining identity is L(x) = U(x) + k x^(−1/2) +
R(x). The defining identity has only the real parameter x. The analytic estimate is stated
separately. -/
theorem L_explicit (x : ℝ) :
    L x = U x + primeSquareCoef * (x : ℂ) ^ (-(1 / 2 : ℂ)) + R x := by
  exact @GoldbachBoundaries.T0HInf.L_explicit x

/-- Lemma 3.2, remainder estimate. Assume H∞, Z1, Z2, Z3 and Stirling on strips. There is K ≥ 0 with
‖R(x)‖ ≤ K x^(−a) for every 0 < x ≤ 1, where a is the remainder abscissa. -/
theorem remainder_bound (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ioc (0 : ℝ) 1, ‖R x‖ ≤ K * x ^ (-remainderAbscissa) := by
  exact @GoldbachBoundaries.T0HInf.remainder_bound hH hZ1 hZ2 hZ3 hStir

/-- Lemma 3.1, Mellin square. For complex `s` with `Re s > 2`, the Mellin integrand
`L(x)^2 x^(s−1)` is integrable on `0 < x < ∞`, and its integral equals `Γ(s)T₀(s)`. -/
theorem t0_mellin_sq {s : ℂ} (hs : 2 < s.re) :
    MellinConvergent (fun x => L x ^ 2) s ∧ mellin (fun x => L x ^ 2) s = Gamma s * T0 s := by
  exact @GoldbachBoundaries.T0HInf.t0_mellin_sq s hs

/-- Proposition 3.3, correction meromorphy. Assume H∞, Z1, Z2, Z3, Stirling on strips and a finite set
E satisfying IsCutoff E. The explicit correction W(E) is meromorphic on Re s > c_*. -/
theorem meromorphicOn_W (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) {E : Finset NontrivialZeros} (hE : IsCutoff E) :
    MeromorphicOn (W E) (halfPlane crossingAbscissa) := by
  exact @GoldbachBoundaries.T0HInf.meromorphicOn_W hH hZ1 hZ2 hZ3 hStir E hE

/-- Proposition 3.3, normalized identity. Assume H∞, Z1, Z2, Z3, Stirling on strips and a finite set E
satisfying IsCutoff E. The normalized expression (C + W(E))/Γ agrees pointwise with T₀ on Re s > 2. -/
theorem t0_reg_identity (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) {E : Finset NontrivialZeros} (hE : IsCutoff E) :
    EqOn (T0c E) T0 (halfPlane 2) := by
  exact @GoldbachBoundaries.T0HInf.t0_reg_identity hH hZ1 hZ2 hZ3 hStir E hE

/-- Proposition 3.3, explicit continuation. Assume H∞, Z1, Z2, Z3, Stirling on strips and a finite set
E satisfying IsCutoff E. The normalized expression (C + W(E))/Γ is meromorphic on Re s > 1 and
agrees pointwise with T₀ on Re s > 2. -/
theorem t0_hinf_continuation (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) {E : Finset NontrivialZeros} (hE : IsCutoff E) :
    MeromorphicOn (T0c E) HH ∧ EqOn (T0c E) T0 (halfPlane 2) := by
  exact @GoldbachBoundaries.T0HInf.t0_hinf_continuation hH hZ1 hZ2 hZ3 hStir E hE

/-- Lemma 3.2, coefficient summability. Assume Z1 and Z2. The sum of the absolute values of Aρ over the
distinct nontrivial zeta zeros is finite. -/
theorem summable_norm_zeroCoef (hZ1 : Z1) (hZ2 : Z2) :
    Summable (fun ρ : NontrivialZeros => ‖zeroCoef ρ‖) := by
  exact @GoldbachBoundaries.T0HInf.summable_norm_zeroCoef hZ1 hZ2
end
section
open Paper2
open Phi2HInf (StirlingStrip)
open Phi2HInf

/-- Proposition 3.3, ordered pair-sum meromorphy. Assume H∞, Z1 and Z2. The ordered pair sum C₀ is
meromorphic on Re s > 1. -/
theorem meromorphicOn_C (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) :
    MeromorphicOn C HH := by
  exact @GoldbachBoundaries.T0HInf.meromorphicOn_C hH hZ1 hZ2

/-- Proposition 3.3, ordered pair-sum product limit. Assume H∞, Z1, Z2 and Re s > 1. The punctured
limit of (w − s)C₀(w) as w tends to s is the sum of Aρ Aρ′ over ordered pairs with ρ + ρ′ = s. -/
theorem hasResidue_C (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2)
    {s : ℂ} (hs : s ∈ HH) : HasResidue C s (collisionAtom s) := by
  exact @GoldbachBoundaries.T0HInf.hasResidue_C hH hZ1 hZ2 s hs

/-- Theorem 5.1, critical-line normal limit in the proof. Assume Z1 and Z2. For real τ the limit of η
C_crit(1 + iτ + η) as real η tends to zero from above is the ordered critical-line atom at 1 + iτ. -/
theorem tendsto_eta_criticalC (hZ1 : Z1) (hZ2 : Z2) (τ : ℝ) :
    Tendsto (fun η : ℝ => (η : ℂ) * criticalC (1 + τ * I + η))
      (𝓝[>] 0) (𝓝 (criticalAtom τ)) := by
  exact @GoldbachBoundaries.T0HInf.tendsto_eta_criticalC hZ1 hZ2 τ
end
section
open Paper2
open Phi2Proof
open Phi2HInf

/-- Theorem 5.1, filtered prime pairs. Assume H∞, Z1, Z2, Z3, Littlewood’s gap estimate and Stirling on
strips. There is a meromorphic function on Re s > 1 agreeing pointwise with T₀ on Re s > 2. For
every F meromorphic on Re s > 1 and agreeing with T₀ on Re s > 2 outside a set with no accumulation
point there, the line Re s = 1 is a natural boundary of F. -/
theorem t0_hinf_natural_boundary_of_sector (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hL : ZLittlewood) (hStir : StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F T0 (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] T0 →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.T0HInf.t0_hinf_natural_boundary_of_sector hH hZ1 hZ2 hZ3 hL hStir
end
end T0HInf
end T0BoundaryPalomar
