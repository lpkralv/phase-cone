module

public import Mathlib
import GoldbachBoundaries
import all GoldbachBoundaries.ResidueClass.TwoDeletionRemainder
import all GoldbachBoundaries.ResidueClass.TwoBoundary
import all GoldbachBoundaries.ResidueClass.ExceptionalMellin

@[expose] public noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory Asymptotics
open scoped Topology Interval

set_option linter.unusedVariables false

/-!
# Natural boundaries and real-point limits for class-one Goldbach series

Each theorem states the premises of its corresponding paper result or supporting lemma.
Codiscrete agreement allows an exceptional set with no accumulation point in the domain of agreement.
Infinite sums and integrals use Lean’s totalized sums and Bochner integrals.
-/

namespace ClassOnePalomar
namespace Phi2HInf
/-- Stirling on strips. On each fixed strip `x₁ ≤ Re z ≤ x₂` with real `x₁ ≤ x₂`, the relative error of the leading Stirling approximation to Gamma is at most `C / |Im z|` for
sufficiently large `|Im z|`, with a uniform nonnegative constant `C`. The approximation is `exp((z − 1/2) log z − z + (1/2) log(2π))`, using the principal complex logarithm. -/
def StirlingStrip : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → T₀ ≤ |z.im| →
      ‖Complex.Gamma z -
          Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖ ≤
        C / |z.im| *
          ‖Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖
/-- The paper’s Gamma kernel `w_{b,c}(τ,u) = Γ(b + i(u + τ)) Γ(c − iu)`. -/
def bKerH (b c τ u : ℝ) : ℂ :=
  Gamma ((b : ℂ) + (u + τ : ℝ) * I) * Gamma ((c : ℂ) - (u : ℂ) * I)
end Phi2HInf
/-- The open half-plane `Re s > a`. -/
def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}
/-- The open half-plane `Re s > 1`. -/
abbrev HH : Set ℂ := halfPlane 1
/-- The line `σ = 1`, i.e. the points `1 + iy`, `y ∈ ℝ`. -/
def lineOne : Set ℂ := {s | s.re = 1}
/-- The zeros of ζ in the open critical strip 0 < Re ρ < 1. -/
def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The meromorphic order of ζ as a natural number, giving the multiplicity at a nontrivial zero. -/
def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat
/-- The punctured limit of (s − a) f(s) at a is c. For a meromorphic germ of order at least −1 this is its Laurent residue. -/
def HasResidue (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun s => (s - a) * f s) (𝓝[≠] a) (𝓝 c)
/-- No positive-radius disc centered at `z₀` admits a meromorphic function agreeing with `F` on its overlap with `U` except on a set with no accumulation point in that overlap. -/
def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F
/-- Every point of `L` has the no-extension property for `F` on `U` with codiscrete agreement. -/
def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀
/-- The negative logarithmic derivative of ζ, with Lean’s totalized division. -/
def negLogDerivZeta (z : ℂ) : ℂ := -(deriv riemannZeta z / riemannZeta z)
namespace Phi2Proof
/-- `FL(t) = ∑_{n ≥ 1} Λ(n) e^{-nt}` (Sol's `F(x)`; `Λ(0) = 0`). Meaningful for `t > 0`. -/
def FL (t : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-((n : ℝ) * t))
/-- `hL(t) = FL(t) - 1/t`. -/
def hL (t : ℝ) : ℝ := FL t - 1 / t
/-- `e₁(z) = ∫_1^∞ FL(t) t^{z-1} dt` (entire). -/
def e1L (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (FL t : ℂ) * (t : ℂ) ^ (z - 1)
/-- `E₂(s) = ∫_1^∞ FL(t)² t^{s-1} dt` (entire). -/
def E2L (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- `R(s) = ∫_0^1 hL(t)² t^{s-1} dt` (holomorphic on `ℍ` under RH). -/
def RrL (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, ((hL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- The Gamma-normalized Mellin remainder for the unrestricted binary series, used on Re s > 1 under RH. -/
def Hphi2 (s : ℂ) : ℂ := (E2L s - 2 * e1L (s - 1) + RrL s) * (Gamma s)⁻¹
/-- The meromorphic part `2ψ(s-1)/(s-1) - 1/(Γ(s)(s-2))`, meromorphic on all of `ℂ`; it carries the poles at `2` and `1 + ρ`. -/
def phi2Main (s : ℂ) : ℂ := 2 * negLogDerivZeta (s - 1) / (s - 1) - 1 / (Gamma s * (s - 2))
/-- The explicit binary continuation, the sum of the main term and Hphi2, used on Re s > 1 under RH. -/
def Phi2c (s : ℂ) : ℂ := phi2Main s + Hphi2 s
/-- `a_ρ = m(ρ) Γ(ρ)` (Sol's `a_γ`). -/
def zeroCoef (ρ : ℂ) : ℂ := (zetaMult ρ : ℂ) * Gamma ρ
/-- The ordered pairs of zeros `(ρ, ρ')` with `ρ + ρ' = 1 + iτ`. A diagonal pair `(ρ, ρ)` occurs once. -/
def pairIdx (τ : ℝ) : Type := {p : NontrivialZeros × NontrivialZeros // (p.1 : ℂ) + p.2 = 1 + τ * I}
/-- The atom `μ{τ} = ∑_{ρ + ρ' = 1 + iτ} a_ρ a_ρ'` (`0` if there is no pair). The radial coefficient of `Φ₂` at `1 + iτ`, `τ ≠ 0`, is `pairAtom τ / Γ(1 + iτ)` (Sol's `C(τ)`). -/
def pairAtom (τ : ℝ) : ℂ := ∑' p : pairIdx τ, zeroCoef p.1.1 * zeroCoef p.1.2
end Phi2Proof
namespace PhiRProof
section
open Phi2Proof
/-- `C(r,2) = r(r-1)/2`, the coefficient of `Φ₂`. -/
def cC (r : ℕ) : ℝ := (r : ℝ) * ((r : ℝ) - 1) / 2
/-- `B_r = -r(r-2)`, the coefficient of `M = ψ`. -/
def cB (r : ℕ) : ℝ := -((r : ℝ) * ((r : ℝ) - 2))
/-- `A_r = (r-1)(r-2)/2`, the coefficient of `x^{-r}`. -/
def cA (r : ℕ) : ℝ := ((r : ℝ) - 1) * ((r : ℝ) - 2) / 2
/-- `Q_r(t) = FL^r - C(r,2) t^{-(r-2)} FL² - B_r t^{-(r-1)} FL - A_r t^{-r}` (Sol's eq. (10)). Meaningful for `t > 0` and `r ≥ 2` (natural-number exponents `r - 2`, `r - 1`). -/
def QR (r : ℕ) (t : ℝ) : ℝ :=
  FL t ^ r - cC r * FL t ^ 2 / t ^ (r - 2) - cB r * FL t / t ^ (r - 1) - cA r / t ^ r
/-- `J_r(s) = ∫_0^1 Q_r(t) t^{s-1} dt` (holomorphic on `σ > r - 3/2` under RH). -/
def JR (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, (QR r t : ℂ) * (t : ℂ) ^ (s - 1)
/-- `E_r(s) = ∫_1^∞ FL(t)^r t^{s-1} dt` (entire). -/
def ER (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ r : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- `K_r(s) = J_r(s) + E_r(s) - C(r,2) E₂(s-r+2) - B_r e₁(s-r+1)` (Sol's eq. (12)). -/
def KR (r : ℕ) (s : ℂ) : ℂ :=
  JR r s + ER r s - (cC r : ℂ) * E2L (s - r + 2) - (cB r : ℂ) * e1L (s - r + 1)
/-- `f₄(s) = C(r,2) Γ(s-r+2)/Γ(s)`, the coefficient of `Φ₂(s-r+2)` (`= C(r,2)/P_{r-2}(s)`). -/
def phiRCoef (r : ℕ) (s : ℂ) : ℂ := (cC r : ℂ) * Gamma (s - r + 2) * (Gamma s)⁻¹
/-- The rest of eq. (12) divided by `Γ(s)`: `(B_r Γ(s-r+1) ψ(s-r+1) + A_r/(s-r) + K_r(s))/Γ(s)`. Meromorphic on `σ > r - 3/2` under RH (`meromorphicOn_phiRRest`). -/
def phiRRest (r : ℕ) (s : ℂ) : ℂ :=
  ((cB r : ℂ) * Gamma (s - r + 1) * negLogDerivZeta (s - r + 1) + (cA r : ℂ) / (s - r) + KR r s) *
    (Gamma s)⁻¹
/-- The explicit unrestricted higher-fold continuation, the shifted binary continuation times its coefficient plus the normalized remainder, used on Re s > r − 1 under RH and r ≥ 2. -/
def PhiRc (r : ℕ) (s : ℂ) : ℂ := phiRCoef r s * Phi2c (s - r + 2) + phiRRest r s
end
end PhiRProof
namespace Paper2
/-- `N(t)`: the number of zeros with `0 < γ ≤ t`, counted with multiplicity. The set is finite (zeros are discrete and avoid a neighbourhood of `1`), so `∑ᶠ` is the finite sum. -/
def Nzero (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ 0 < ρ.im ∧ ρ.im ≤ t}, (zetaMult ρ : ℝ)
/-- (Z2), Riemann–von Mangoldt: `N(t) = (t/2π) log(t/2π) - t/2π + O(log t)` as `t → ∞`, and `N(t+1) - N(t) ≤ C₁ log(t+3)` for all `t ≥ 0`. (The paper's further consequences, "hence ...", are derived from these two.) -/
def Z2 : Prop :=
  (∃ C : ℝ, ∀ᶠ t in atTop,
      |Nzero t - (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi))| ≤
        C * Real.log t) ∧
    ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)
/-- (Z3), the local expansion of `ζ'/ζ`: for `-1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`, `ζ'/ζ(z) = ∑_{|γ - Im z| ≤ 1} m(ρ)/(z - ρ) + O(log |Im z|)` uniformly. Asserted at points with `ζ(z) ≠ 0` (at a zero both sides have a pole; the identity is one of meromorphic functions). -/
def Z3 : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|
/-- Littlewood’s zero gap estimate. At every sufficiently large positive t a zero ordinate lies within a constant times 1 / log log log t of t. -/
def ZLittlewood : Prop :=
  ∃ a : ℝ, ∀ᶠ t in atTop, ∃ ρ ∈ NontrivialZeros,
    |ρ.im - t| < a / Real.log (Real.log (Real.log t))
end Paper2
namespace PhiRProof
section
open Paper2
open Phi2Proof
/-- The main term of `Φ_r`, with `ψ = -ζ'/ζ` and `z = s - r + 1`. -/
def phiRMain (r : ℕ) (s : ℂ) : ℂ :=
  ((r : ℂ) * Gamma (s - r + 1) * negLogDerivZeta (s - r + 1) -
    ((r : ℂ) - 1) / (s - r)) / Gamma s
end
end PhiRProof
namespace ResidueClass
/-- The von Mangoldt weight on the residue class `1 mod q`, extended by zero. -/
def mangoldtOne (q n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n
/-- The binary series over ordered pairs with both entries congruent to one modulo `q`. The term vanishes if either entry is zero. The initial half-plane is `Re s > 2`. -/
def Phi2 (q : ℕ) (s : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, (mangoldtOne q mn.1 : ℂ) * (mangoldtOne q mn.2 : ℂ) *
    ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)
/-- The series over ordered `r`-tuples with every entry congruent to one modulo `q`. The term vanishes if any entry is zero. The initial half-plane is `Re s > r`. -/
def PhiR (q r : ℕ) (s : ℂ) : ℂ :=
  ∑' k : Fin r → ℕ, (∏ i, (mangoldtOne q (k i) : ℂ)) * ((∑ i, k i : ℕ) : ℂ) ^ (-s)
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The continued L-function of the primitive character inducing `χ`, at its conductor. -/
def primitiveL (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction
/-- The distinct zeros of the inducing L-function in the open critical strip. -/
def primitiveZeros (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ | primitiveL χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The analytic order of the inducing L-function at `ρ` as a natural number. In the open critical strip it is the zero multiplicity, with value zero at regular nonzeros. -/
def primitiveMult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (primitiveL χ) ρ
/-- Ordinary GRH at modulus `q`. Every zero in the open critical strip of the primitive L-function inducing any character modulo `q` lies on the critical line. The principal character contributes the Riemann zeta function. -/
def GRH (q : ℕ) [modulus_nonzero : NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, ∀ ρ ∈ primitiveZeros χ, ρ.re = 1 / 2
/-- For nonprincipal characters modulo `q`, the analogue of the paper's (Z3). At sufficiently large absolute heights, the logarithmic derivative of the inducing primitive
L-function on `0 < Re z ≤ 2` differs from the sum of the simple fractions over strip zeros within one unit of height by `O_q(log (2 + |Im z|))`. Each fraction is weighted by
the zero's multiplicity. The bound is uniform over the characters and is asserted away from zeros. Rüppel (2012), Lemma 1 (6), gives the classical estimate and cites
Montgomery–Vaughan, Lemma 12.6, (12.5). The negative-height estimate follows by conjugating and pairing the characters. The principal case uses `Paper2.Z3`. -/
def LogDerivPrimitiveLocal (q : ℕ) [modulus_nonzero : NeZero q] : Prop :=
  ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ z : ℂ, 0 < z.re → z.re ≤ 2 → T₀ ≤ |z.im| → primitiveL χ z ≠ 0 →
        ‖deriv (primitiveL χ) z / primitiveL χ z -
          ∑ᶠ ρ ∈ {ρ ∈ primitiveZeros χ | |ρ.im - z.im| ≤ 1},
            (primitiveMult χ ρ : ℂ) / (z - ρ)‖ ≤ C * Real.log (2 + |z.im|)
end
section
variable (q : ℕ) [modulus_nonzero : NeZero q]
/-- The character average of the negative logarithmic derivatives at level `q`. -/
def D (s : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, -logDeriv χ.LFunction s
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q] (χ : DirichletCharacter ℂ q)
/-- Each character is counted with its own multiplicity at the point. -/
def totalMult (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℕ :=
  ∑ χ : DirichletCharacter ℂ q, primitiveMult χ s
/-- The point of the critical line of ordinate `t`. -/
def criticalPoint (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
/-- Multiplicities summed over characters at the indicated critical-line ordinate. -/
def ordinateWeight (q : ℕ) [modulus_nonzero : NeZero q] (t : ℝ) : ℕ :=
  totalMult q (criticalPoint t)
/-- The distinct ordinates that occur in at least one inducing L-function. -/
def Ordinates (q : ℕ) [modulus_nonzero : NeZero q] : Set ℝ := {t | 0 < ordinateWeight q t}
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The positive factor in front of the principal residue and the zero sum. -/
def principalWeight (q : ℕ) : ℂ := (q.totient : ℂ)⁻¹
/-- The Gamma-weighted multiplicity, with the sign of the zero residue taken outside. -/
def gammaWeight (q : ℕ) [modulus_nonzero : NeZero q] (t : ℝ) : ℂ :=
  principalWeight q * (ordinateWeight q t : ℂ) * Gamma (criticalPoint t)
/-- The zero term in the explicit formula, summed over distinct ordinates. -/
def zeroTerm (q : ℕ) [modulus_nonzero : NeZero q] (x : ℝ) : ℂ :=
  ∑' t : Ordinates q, gammaWeight q t * (x : ℂ) ^ (-criticalPoint t)
/-- Ordered pairs of participating ordinates. -/
abbrev OrdinatePair (q : ℕ) [modulus_nonzero : NeZero q] := Ordinates q × Ordinates q
/-- The product of the two Gamma-weighted multiplicities for an ordered pair. -/
def pairWeight (q : ℕ) [modulus_nonzero : NeZero q] (p : OrdinatePair q) : ℂ :=
  gammaWeight q p.1 * gammaWeight q p.2
/-- The sum of the critical-line points for the two ordinates of an ordered pair. -/
def pairPoint (q : ℕ) [modulus_nonzero : NeZero q] (p : OrdinatePair q) : ℂ :=
  criticalPoint p.1 + criticalPoint p.2
/-- The double Cauchy series on the half-plane to the right of all pair locations. -/
def cauchySquare (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  ∑' p : OrdinatePair q, pairWeight q p / (s - pairPoint q p)
end
section
variable (q : ℕ)
/-- The exponential generating sum used in the inverse Mellin formula. -/
def smoothed (x : ℝ) : ℝ :=
  ∑' n : ℕ, mangoldtOne q n * Real.exp (-((n : ℝ) * x))
end
section
variable (q : ℕ)
variable [modulus_nonzero : NeZero q]
/-- The inverse Mellin kernel; the Gamma factor supplies vertical decay. -/
def inverseKernel (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ (-z) * (Gamma z * D q z)
end
section
variable (q : ℕ) [modulus_nonzero : NeZero q]
/-- Completing the Mellin transform of the linear term gives this correction. The rational term subtracts one copy of the squared principal contribution. -/
def W (s : ℂ) : ℂ :=
  2 * principalWeight q * (Gamma (s - 1) * D q (s - 1)) - principalWeight q ^ 2 / (s - 2)
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The smoothed sum with its principal term removed. -/
def smoothedResidual (q : ℕ) (x : ℝ) : ℂ :=
  (smoothed q x : ℂ) - principalWeight q / (x : ℂ)
/-- The Mellin integral from one to infinity of a power of the smoothed sum. -/
def tailMellin (q k : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (smoothed q x : ℂ)^k * (x : ℂ) ^ (s - 1)
/-- Subtracting the zero square leaves two terms with at least one positive-line contour factor. -/
def smallRemainder (q : ℕ) [modulus_nonzero : NeZero q] (x : ℝ) : ℂ :=
  smoothedResidual q x ^ 2 - zeroTerm q x ^ 2
/-- The tail of the binary Mellin transform minus the continued linear tail, plus the small-x square remainder. -/
def holomorphicCorrection (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, smallRemainder q x * (x : ℂ) ^ (s - 1)) +
    tailMellin q 2 s - 2 * principalWeight q * tailMellin q 1 (s - 1)
/-- Normalized binary continuation on the right of the line of pair poles. -/
def phi2Continuation (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (W q s + cauchySquare q s + holomorphicCorrection q s)
/-- The ordered representations of a boundary ordinate as a sum. -/
def pairFibre (q : ℕ) [modulus_nonzero : NeZero q] (τ : ℝ) : Set (OrdinatePair q) :=
  {p | (p.1 : ℝ) + (p.2 : ℝ) = τ}
/-- The summed coefficient at a boundary point. -/
def pairResidue (q : ℕ) [modulus_nonzero : NeZero q] (τ : ℝ) : ℂ :=
  ∑' p : pairFibre q τ, pairWeight q p.1
end
end ResidueClass
section
open Real
variable {E : Type*} [normed_group : NormedAddCommGroup E] [normed_space : NormedSpace ℂ E]
/-- Upward contour integral on Re z = σ, represented by i times the Bochner integral over the height. -/
def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
/-- Upward vertical contour integral divided by 2πi. -/
abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ
end
namespace ResidueClass
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- All distinct off-line strip zeros of the inducing family, including real zeros and the zeros of zeta from the principal character. -/
def OffLineZeros (q : ℕ) [modulus_nonzero : NeZero q] : Set ℂ :=
  {ρ | (∃ χ : DirichletCharacter ℂ q, ρ ∈ primitiveZeros χ) ∧ ρ.re ≠ 1 / 2}
/-- The positive-sign coefficient, so the explicit zero residue is its negative. -/
def exceptionalWeight (q : ℕ) [modulus_nonzero : NeZero q] (ρ : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * (totalMult q ρ : ℂ) * Gamma ρ
/-- The sum of the exceptional zero contributions with the residue sign removed. -/
def exceptionalTerm (q : ℕ) [modulus_nonzero : NeZero q] (E : Finset ℂ) (x : ℝ) : ℂ :=
  ∑ ρ ∈ E, exceptionalWeight q ρ * (x : ℂ) ^ (-ρ)
/-- The remaining vertical integral on the line of real part `δ`. -/
def lineRemainder (q : ℕ) [modulus_nonzero : NeZero q] (δ x : ℝ) : ℂ :=
  VerticalIntegral' (inverseKernel q x) δ
end
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
/-- The factor associated to a prime dividing the raised level. -/
def eulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)
end
end ResidueClass
/-- `Φ_r(s) = ∑_{k_1, …, k_r ≥ 1} Λ(k_1) ⋯ Λ(k_r) (k_1 + ⋯ + k_r)^{-s}`, over ordered `r`-tuples. Meaningful for `Re s > r` only. Indexed by `Fin r → ℕ`: a tuple with some `k_i =
0` contributes `0` because `Λ(0) = 0`, so this is the sum over `k_i ≥ 1` (`PhiR_term_eq_zero` in `Statement.lean`). For `r = 2` it is `Phi2` at every `s` (`PhiR_two`). -/
def PhiR (r : ℕ) (s : ℂ) : ℂ :=
  ∑' k : Fin r → ℕ, (∏ i, ((ArithmeticFunction.vonMangoldt (k i) : ℝ) : ℂ)) *
    (((∑ i, k i : ℕ) : ℂ)) ^ (-s)
/-- The vertical line `σ = a`. (`lineAt 1 = lineOne`, `lineAt_one`.) -/
def lineAt (a : ℝ) : Set ℂ := {s | s.re = a}
namespace ResidueClass
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The principal heat term 1/(φ(q)x). -/
def principalTerm (q : ℕ) (x : ℝ) : ℂ := principalWeight q / (x : ℂ)
/-- The contribution of monomials containing at least three residual factors. -/
def higherTail (q r : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Ico 3 (r + 1), (r.choose j : ℂ) *
    principalTerm q x ^ (r - j) * smoothedResidual q x ^ j
/-- The coefficient of the translated binary Mellin transform in the higher-fold reduction. -/
def binaryFactor (q r : ℕ) : ℂ := (r.choose 2 : ℂ) * principalWeight q ^ (r - 2)
/-- The coefficient of the translated linear Mellin transform in the higher-fold reduction. -/
def linearFactor (q r : ℕ) : ℂ := ((r : ℂ) - 2 * (r.choose 2 : ℂ)) * principalWeight q ^ (r - 1)
/-- The coefficient of the rational term with denominator s − r in the higher-fold reduction. -/
def constantFactor (q r : ℕ) : ℂ := (1 - (r : ℂ) + (r.choose 2 : ℂ)) * principalWeight q ^ r
/-- The Mellin correction from three or more residual factors and the three compensating tails. -/
def higherRemainder (q r : ℕ) (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, higherTail q r x * (x : ℂ) ^ (s - 1)) +
    tailMellin q r s - binaryFactor q r * tailMellin q 2 (s - r + 2) -
      linearFactor q r * tailMellin q 1 (s - r + 1)
/-- The binomial coefficient times the principal weight to power r − 2, with the shifted Gamma ratio. -/
def higherCoefficient (q r : ℕ) (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (binaryFactor q r * Gamma (s - r + 2))
/-- The Gamma-normalized sum of the linear, rational and higher-remainder terms. -/
def higherCorrection (q r : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (linearFactor q r * (Gamma (s - r + 1) * D q (s - r + 1)) +
    constantFactor q r / (s - r) + higherRemainder q r s)
/-- The shifted binary continuation and the meromorphic correction for the higher series. -/
def phiRContinuation (q r : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  higherCorrection q r s + higherCoefficient q r s * phi2Continuation q (s - r + 2)
/-- The entire tail term `Ẽ_r` in the ordinary-GRH Mellin reduction. -/
def phiRMainTail (q r : ℕ) (s : ℂ) : ℂ :=
  tailMellin q r s -
    (r.choose 2 : ℂ) * principalWeight q ^ (r - 2) * tailMellin q 2 (s - r + 2) +
    ((r : ℂ) * (r - 2 : ℂ)) * principalWeight q ^ (r - 1) * tailMellin q 1 (s - r + 1)
/-- The subtraction `𝔐_r(s; q)` under ordinary GRH, including the tail term. Here `principalWeight q = 1 / φ(q)` and the argument of `D` is `s - r + 1`. -/
def phiRMain (q r : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  ((r : ℂ) * principalWeight q ^ (r - 1) * (Gamma (s - r + 1) * D q (s - r + 1)) -
    ((r : ℂ) - 1) * principalWeight q ^ r / (s - r) + phiRMainTail q r s) / Gamma s
end
end ResidueClass
namespace PhiRProof
section
open Paper2
open Phi2Proof
/-- The mass at ordinate zero, the sum of squared multiplicities times squared Gamma norms over distinct nontrivial zeros. -/
def muZero : ℝ :=
  ∑' ρ : NontrivialZeros,
    Real.pi * (zetaMult (ρ : ℂ) : ℝ) ^ 2 / Real.cosh (Real.pi * (ρ : ℂ).im)
/-- Every nontrivial zero has absolute ordinate greater than 14. -/
def H14 : Prop := ∀ ρ : NontrivialZeros, 14 < |(ρ : ℂ).im|
/-- For real heights at least 14, the positive-ordinate zero count with multiplicities is at most the square of the height divided by eight. -/
def HN : Prop := ∀ T : ℝ, 14 ≤ T → Nzero T ≤ T ^ 2 / 8
/-- The contribution of a distinct zero to the mass at ordinate zero. -/
def zeroWeight (ρ : ℂ) : ℝ :=
  Real.pi * (zetaMult ρ : ℝ) ^ 2 / Real.cosh (Real.pi * ρ.im)
/-- The nontrivial zeros with positive imaginary part. -/
def positiveZeros : Set NontrivialZeros := {ρ | 0 < (ρ : ℂ).im}
end
/-- The integer formed by scaling the lower endpoint by 10³⁰ for each of the four positive zero ordinates used by the certificate. -/
def start : Fin 4 → ℕ :=
  ![14134725141734693790457251983562, 21022039638771554992628479593896,
    25010857580145688763213790992562, 30424876125859513210311897530584]
/-- The lower rational endpoint for each of the four low-zero intervals. -/
def lo (i : Fin 4) : ℝ := (start i : ℝ) / ↑(10 ^ 30 : ℕ)
/-- The upper rational endpoint for each of the four low-zero intervals. -/
def hi (i : Fin 4) : ℝ := (↑(start i + 1) : ℝ) / ↑(10 ^ 30 : ℕ)
/-- Four distinct simple critical-line zeros in the specified rational intervals exhaust the positive-ordinate nontrivial zeros up to and including height 32. -/
def ReleaseLowZeros : Prop :=
  ∃ ρ : Fin 4 → ℂ, Function.Injective ρ ∧
    (∀ i, (ρ i).im ∈ Ioo (lo i) (hi i) ∧ (ρ i).re = 1 / 2 ∧ zetaMult (ρ i) = 1) ∧
    {z : ℂ | z ∈ NontrivialZeros ∧ z.im ∈ Ioc 0 32} = Set.range ρ
section
open Paper2
/-- The integer immediately below the real threshold. -/
def gapN : ℕ := 5639249912025015212
/-- The lower endpoint of the certified interval for the mass at ordinate zero. -/
def muLo : ℝ := 6.518161440195427267760e-19
/-- The upper endpoint of the certified interval for the mass at ordinate zero. -/
def muHi : ℝ := 6.518161440195427267830e-19
end
end PhiRProof
namespace ResidueClass
section
open Phi2Proof (FL)
local notation "Λ" => ArithmeticFunction.vonMangoldt
local notation "f₂" => smoothed 2
/-- The heat sum removed on restricting to odd arguments of the von Mangoldt function. -/
def deletedTwoHeat (x : ℝ) : ℝ :=
  Real.log 2 * ∑' k : ℕ, Real.exp (-((2 : ℝ) ^ (k + 1) * x))
end
section
open Phi2Proof (FL hL)
local notation "f₂" => smoothed 2
/-- The difference of the two heat powers after removal of the term linear in the deleted heat sum, with the other factors replaced by the leading heat term. -/
def twoHeatRemainder (r : ℕ) (x : ℝ) : ℝ :=
  FL x ^ r - f₂ x ^ r - (r : ℝ) * x⁻¹ ^ (r - 1) * deletedTwoHeat x
/-- The real heat-power remainder for Euler deletion, regarded as complex-valued. -/
def twoHeatRemainderC (r : ℕ) (x : ℝ) : ℂ := twoHeatRemainder r x
/-- The Euler-factor contribution after shifting the Mellin variable by r − 1 and dividing by the original Gamma factor. -/
def twoEulerCorrection (r : ℕ) (s : ℂ) : ℂ :=
  let z := s - r + 1
  (r : ℂ) * (Real.log 2 : ℂ) * Gamma z * (2 : ℂ) ^ (-z) /
    (Gamma s * (1 - (2 : ℂ) ^ (-z)))
/-- The Mellin remainder after dividing by Gamma. -/
def twoHolomorphicRemainder (r : ℕ) (s : ℂ) : ℂ :=
  mellin (twoHeatRemainderC r) s / Gamma s
end
section
open Paper2 (Z2 Z3 ZLittlewood)
/-- The Euler correction plus the normalized holomorphic Mellin remainder for modulus two. -/
def twoDifference (r : ℕ) (s : ℂ) : ℂ :=
  twoEulerCorrection r s + twoHolomorphicRemainder r s
/-- The odd-summand continuation obtained by deleting the Euler-factor contribution and the holomorphic Mellin remainder from the unrestricted continuation. -/
def phiRTwoContinuation (r : ℕ) (s : ℂ) : ℂ :=
  PhiRProof.PhiRc r s - twoDifference r s
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The Cauchy sum pairing one fixed exceptional zero with every critical-line ordinate. -/
def mixedCauchy (q : ℕ) [modulus_nonzero : NeZero q] (ρ s : ℂ) : ℂ :=
  ∑' t : Ordinates q, exceptionalWeight q ρ * gammaWeight q t / (s - (ρ + criticalPoint t))
/-- Both orders of each mixed pair and each ordered exceptional pair. -/
def exceptionalCauchy (q : ℕ) [modulus_nonzero : NeZero q] (E : Finset ℂ) (s : ℂ) : ℂ :=
  2 * (∑ ρ ∈ E, mixedCauchy q ρ s) +
    ∑ ρ ∈ E, ∑ ξ ∈ E, exceptionalWeight q ρ * exceptionalWeight q ξ / (s - (ρ + ξ))
end
end ResidueClass
namespace PhaseCone
section
open Phi2HInf
/-- Corollary 2.2 (squared-logarithm form used in the sector proof of Lemma 2.3). Assume Stirling on strips. Fix real `B, Y, K, a, δ` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0` and `0 ≤
δ < π(1 − B)`. For every real `τ` with `|τ| ≤ Y`, consider an indexed family of real `bᵢ, cᵢ, uᵢ` and complex `dᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The
heights attain a minimum `uᵢ₀ ≥ U` with `|dᵢ₀| ≥ a`. There is a common unit complex number `ω` and each coefficient is `ω |dᵢ| exp(iφᵢ)` for some real `φᵢ` with `|φᵢ| ≤ δ`.
Every bin `v ≤ uᵢ < v + 1` is finite for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. There is a uniform `U ≥ Y + 1` for which every such
Gamma-weighted sum converges absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_sector (hStir : StirlingStrip) {B Y K a δ : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a) (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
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
/-- Lemma 2.3 (integer weights, sector proof). Assume Stirling on strips. Fix real `B, Y, K` with `1/2 ≤ B < 1` and `Y > 0`. For every real `τ` with `|τ| ≤ Y`, consider an indexed
family of real `bᵢ, cᵢ, uᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The coefficients `qᵢ` are nonnegative integers and the heights attain a minimum `uᵢ₀ ≥ U`
with `qᵢ₀ ≥ 1`. Every bin `v ≤ uᵢ < v + 1` is finite for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. There is a uniform `U ≥ Y + 1` for
which every such Gamma-weighted sum converges absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_hinf_of_sector (hStir : StirlingStrip) {B Y K : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) :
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
/-- Theorem 2.1 (polynomial bins). Assume Stirling on strips. Fix real `B, Y, K, a, δ, A` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0`, `A ≥ 0` and `0 ≤ δ < π(1 − B)`. For every real `τ`
with `|τ| ≤ Y`, consider an indexed family of real `bᵢ, cᵢ, uᵢ` and complex `dᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The heights attain a minimum `uᵢ₀ ≥ U`
with `|dᵢ₀| ≥ a`. There is a common unit complex number `ω` and each coefficient is `ω |dᵢ| exp(iφᵢ)` for some real `φᵢ` with `|φᵢ| ≤ δ`. Every bin `v ≤ uᵢ < v + 1` is finite
for real `v`, and for `v ≥ 0` its coefficient mass is at most `K(v + Y + 4)^A`. There is a uniform `U ≥ Y + 1` for which every such Gamma-weighted sum converges absolutely and
is nonzero. -/
theorem sum_bKer_ne_zero_sector_poly (hStir : StirlingStrip) {B Y K a δ A : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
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
/-- Corollary 2.2 (squared-logarithm bins). Assume Stirling on strips. Fix real `B, Y, K, a, δ` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0` and `0 ≤ δ < π(1 − B)`. For every real `τ`
with `|τ| ≤ Y`, consider an indexed family of real `bᵢ, cᵢ, uᵢ` and complex `dᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The heights attain a minimum `uᵢ₀ ≥ U`
with `|dᵢ₀| ≥ a`. There is a common unit complex number `ω` and each coefficient is `ω |dᵢ| exp(iφᵢ)` for some real `φᵢ` with `|φᵢ| ≤ δ`. Every bin `v ≤ uᵢ < v + 1` is finite
for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. There is a uniform `U ≥ Y + 1` for which every such Gamma-weighted sum converges absolutely
and is nonzero. -/
theorem sum_bKer_ne_zero_sector_of_poly (hStir : StirlingStrip) {B Y K a δ : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) (ha : 0 < a) (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi * (1 - B)) :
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
section
open Paper2
open Phi2Proof
/-- Lemma 2.3 (integer weights). Assume Stirling on strips. Fix real `B, Y, K` with `1/2 ≤ B < 1` and `Y > 0`. For every real `τ` with `|τ| ≤ Y`, consider an indexed family of
real `bᵢ, cᵢ, uᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The coefficients `qᵢ` are nonnegative integers and the heights attain a minimum `uᵢ₀ ≥ U` with `qᵢ₀ ≥
1`. Every bin `v ≤ uᵢ < v + 1` is finite for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. There is a uniform `U ≥ Y + 1` for which every such
Gamma-weighted sum converges absolutely and is nonzero. -/
theorem sum_bKer_ne_zero_hinf (hStir : StirlingStrip) {B Y K : ℝ} (hB : 1 / 2 ≤ B) (hB1 : B < 1) (hY : 0 < Y) :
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
end
end Phi2HInf
namespace Phi2Proof
section
open Paper2
/-- After Proposition 3.7, meromorphic addition. If L is a natural boundary for H on Re s > 1, D is meromorphic on ℂ, and F agrees codiscretely with D + H on Re s > 1, then L is a natural boundary for F there. -/
theorem isNaturalBoundary_of_eventuallyEq_add {F D H : ℂ → ℂ} {L : Set ℂ} (hH : IsNaturalBoundary H HH L) (hD : MeromorphicOn D univ) (hF : F =ᶠ[codiscreteWithin HH] fun s => D s + H s) :
    IsNaturalBoundary F HH L := by
  exact @GoldbachBoundaries.Phi2Proof.isNaturalBoundary_of_eventuallyEq_add F D H L hH hD hF
end
end Phi2Proof
namespace PhiRProof
/-- Proposition 4.4, low-zero certification. Unconditionally, the four specified positive zero intervals each contain exactly one simple critical-line zero and exhaust the positive nontrivial ordinates through height 32. -/
theorem releaseLowZeros_proved : ReleaseLowZeros := by
  exact @GoldbachBoundaries.PhiRProof.releaseLowZeros_proved
section
open Paper2
/-- Proposition 4.4, tail exponential bound. Unconditionally, exp(−32π) is less than 2.1876 × 10⁻⁴⁴. -/
theorem exp_neg_pi_mul_32_lt : Real.exp (-Real.pi * 32) < 2.1876e-44 := by
  exact @GoldbachBoundaries.PhiRProof.exp_neg_pi_mul_32_lt
/-- Proposition 4.4, enclosure from a tail bound. Assume ReleaseLowZeros and summability of weights at ordinates > 32, with twice the sum less than 5.58 × 10⁻³⁹. Then muLo < μ₀ < muHi. -/
theorem muZero_mem_of_positive_tail (hLow : ReleaseLowZeros) (hTailSum : Summable (fun z : {z : positiveZeros | 32 < (z.1 : ℂ).im} =>
      zeroWeight (z.1.1 : ℂ))) (hTailBound : 2 * (∑' z : {z : positiveZeros | 32 < (z.1 : ℂ).im},
      zeroWeight (z.1.1 : ℂ)) < 5.58e-39) :
    muLo < muZero ∧ muZero < muHi := by
  exact @GoldbachBoundaries.PhiRProof.muZero_mem_of_positive_tail hLow hTailSum hTailBound
/-- Proposition 4.4, conditional mass enclosure. Under RH, Z2, the four-zero certificate ReleaseLowZeros and HN, μ₀ is strictly between muLo and muHi. -/
theorem muZero_mem (_hRH : RiemannHypothesis) (_hZ2 : Z2) (hLow : ReleaseLowZeros) (hN : HN) : muLo < muZero ∧ muZero < muHi := by
  exact @GoldbachBoundaries.PhiRProof.muZero_mem _hRH _hZ2 hLow hN
/-- Proposition 4.4, threshold from the mass enclosure. If μ₀ > 0 and muLo < μ₀ < muHi, the threshold lies strictly between gapN and gapN + 1. -/
theorem rStar_gap_of_muZero_mem (hpos : 0 < muZero) (hmem : muLo < muZero ∧ muZero < muHi) :
    (gapN : ℝ) < 1 + 2 * Real.log (2 * Real.pi) / muZero ∧
      1 + 2 * Real.log (2 * Real.pi) / muZero < (gapN : ℝ) + 1 := by
  exact @GoldbachBoundaries.PhiRProof.rStar_gap_of_muZero_mem hpos hmem
/-- Proposition 4.4, conditional threshold enclosure. Under RH, Z2, ReleaseLowZeros and HN, the threshold lies strictly between gapN and gapN + 1. -/
theorem rStar_gap (hRH : RiemannHypothesis) (hZ2 : Z2) (hLow : ReleaseLowZeros) (hN : HN) :
    (gapN : ℝ) < 1 + 2 * Real.log (2 * Real.pi) / muZero ∧
      1 + 2 * Real.log (2 * Real.pi) / muZero < (gapN : ℝ) + 1 := by
  exact @GoldbachBoundaries.PhiRProof.rStar_gap hRH hZ2 hLow hN
/-- Proposition 4.4, sign algebra. If μ₀ > 0, its threshold is strictly between gapN and gapN + 1, and r ≥ 2, the explicit limit value is nonzero with the signs on the two integer ranges. -/
theorem phiR_real_limit_ne_zero_of_gap (hpos : 0 < muZero) (hgap : (gapN : ℝ) < 1 + 2 * Real.log (2 * Real.pi) / muZero ∧
      1 + 2 * Real.log (2 * Real.pi) / muZero < (gapN : ℝ) + 1) (r : ℕ) (hr : 2 ≤ r) :
    let value := ((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
      ((r - 2).factorial : ℝ)
    value ≠ 0 ∧ (r ≤ gapN → value < 0) ∧ (gapN + 1 ≤ r → 0 < value) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit_ne_zero_of_gap hpos hgap r hr
/-- Proposition 4.4, conditional sign of the formula. Under RH, Z2, Z3, ReleaseLowZeros, HN and r ≥ 2, the explicit limit value is nonzero, negative up to gapN and positive from gapN + 1. -/
theorem phiR_real_limit_ne_zero (hRH : RiemannHypothesis) (hZ2 : Z2) (_hZ3 : Z3) (hLow : ReleaseLowZeros) (hN : HN) (r : ℕ) (hr : 2 ≤ r) :
    let value := ((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
      ((r - 2).factorial : ℝ)
    value ≠ 0 ∧ (r ≤ gapN → value < 0) ∧ (gapN + 1 ≤ r → 0 < value) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit_ne_zero hRH hZ2 _hZ3 hLow hN r hr
/-- Proposition 4.4, Hadamard zero-sum input. Under RH, the multiplicity-weighted sum of 1/(1/4 + γ²) over nontrivial zeros converges and equals 2 + Euler's constant − log(4π). -/
theorem d0_identity (hRH : RiemannHypothesis) :
    Summable (fun ρ : NontrivialZeros => (zetaMult (ρ : ℂ) : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) ∧
    (∑' ρ : NontrivialZeros, (zetaMult (ρ : ℂ) : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  exact @GoldbachBoundaries.PhiRProof.d0_identity hRH
/-- Proposition 4.4, RH tail bound. Under RH, weights at absolute ordinate > 32 are summable and their sum is less than 4.1 × 10⁻³⁹. -/
theorem tail_above_32_of_RH (hRH : RiemannHypothesis) :
    let tail := {ρ : NontrivialZeros | 32 < |(ρ : ℂ).im|}
    let f (ρ : tail) := zeroWeight (ρ.1 : ℂ)
    Summable f ∧ (∑' ρ, f ρ) < 4.1e-39 := by
  exact @GoldbachBoundaries.PhiRProof.tail_above_32_of_RH hRH
/-- Proposition 4.4, certified integer gap. Under RH, Z2 and ReleaseLowZeros, the threshold lies strictly between gapN and gapN + 1. -/
theorem rStar_gap_RH (hRH : RiemannHypothesis) (hZ2 : Z2) (hLow : ReleaseLowZeros) :
    (gapN : ℝ) < 1 + 2 * Real.log (2 * Real.pi) / muZero ∧
      1 + 2 * Real.log (2 * Real.pi) / muZero < (gapN : ℝ) + 1 := by
  exact @GoldbachBoundaries.PhiRProof.rStar_gap_RH hRH hZ2 hLow
/-- Proposition 4.4, sign of the explicit coefficient. Under RH, Z2, ReleaseLowZeros and r ≥ 2, the explicit coefficient is nonzero and has the stated signs across the gap. -/
theorem phiR_real_limit_ne_zero_RH (hRH : RiemannHypothesis) (hZ2 : Z2) (hLow : ReleaseLowZeros) (r : ℕ) (hr : 2 ≤ r) :
    let value := ((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
      ((r - 2).factorial : ℝ)
    value ≠ 0 ∧ (r ≤ gapN → value < 0) ∧ (gapN + 1 ≤ r → 0 < value) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit_ne_zero_RH hRH hZ2 hLow r hr
/-- Proposition 4.4, limit using the low-zero premise. Under RH, Z2, Z3, ReleaseLowZeros and r ≥ 2, the η-weighted unsubtracted right normal limit at r − 1 exists, is real and nonzero, and has the stated signs around gapN. -/
theorem phiR_tendsto_ne_zero_RH (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) (hLow : ReleaseLowZeros) {r : ℕ} (hr : 2 ≤ r) :
    ∃ L : ℝ, L ≠ 0 ∧ (r ≤ gapN → L < 0) ∧ (gapN + 1 ≤ r → 0 < L) ∧
      Tendsto (fun η : ℝ => (η : ℂ) * PhiRc r ((r : ℂ) - 1 + η)) (𝓝[>] 0) (𝓝 (L : ℂ)) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_tendsto_ne_zero_RH hRH hZ2 hZ3 hLow r hr
/-- Proposition 4.4, final nonzero limit and signs. Under RH, Z2, Z3 and r ≥ 2, the η-weighted unsubtracted right normal limit at r − 1 exists, is real and nonzero, and is negative for r ≤ 5639249912025015212 and positive for r ≥ 5639249912025015213. -/
theorem phiR_tendsto_ne_zero (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) {r : ℕ} (hr : 2 ≤ r) :
    ∃ L : ℝ, L ≠ 0 ∧ (r ≤ 5639249912025015212 → L < 0) ∧
      (5639249912025015213 ≤ r → 0 < L) ∧
      Tendsto (fun η : ℝ => (η : ℂ) * PhiRc r ((r : ℂ) - 1 + η)) (𝓝[>] 0) (𝓝 (L : ℂ)) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_tendsto_ne_zero hRH hZ2 hZ3 r hr
end
section
open Paper2
open Phi2Proof
/-- Proposition 4.2, reduction identity. For any natural r and Re s > r − 1, the main-term-subtracted unrestricted continuation equals the translated binary remainder times its coefficient plus the normalized higher-fold remainder. -/
theorem PhiRc_sub_phiRMain {r : ℕ} {s : ℂ} (hs : (r : ℝ) - 1 < s.re) :
    PhiRc r s - phiRMain r s =
      phiRCoef r s * Hphi2 (s - r + 2) + KR r s * (Gamma s)⁻¹ := by
  exact @GoldbachBoundaries.PhiRProof.PhiRc_sub_phiRMain r s hs
/-- Proposition 4.2, holomorphy and normal limit. Assume RH, Z2, Z3 and r ≥ 2. The main-term-subtracted unrestricted continuation is holomorphic on Re s > r − 1. At every real τ its right normal limit weighted by η is the ordered-pair atom times the stated binomial and Gamma factor. -/
theorem phiR_sub_main_radial_limit (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) {r : ℕ} (hr : 2 ≤ r) :
    AnalyticOnNhd ℂ (fun s => PhiRc r s - phiRMain r s) (halfPlane ((r : ℝ) - 1)) ∧
    ∀ τ : ℝ, Tendsto (fun η : ℝ => (η : ℂ) *
      (PhiRc r ((r : ℂ) - 1 + τ * I + η) - phiRMain r ((r : ℂ) - 1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 ((r.choose 2 : ℂ) * pairAtom τ / Gamma ((r : ℂ) - 1 + τ * I))) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_sub_main_radial_limit hRH hZ2 hZ3 r hr
/-- Corollary 4.3, positive regularized limit. Assume RH, Z2, Z3 and r ≥ 2. The η-weighted right normal limit at r − 1 after main-term subtraction is the stated sum of squared Gamma weights times a positive factor, and is positive. -/
theorem phiR_sub_main_real_limit (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ => (η : ℂ) *
      (PhiRc r ((r : ℂ) - 1 + η) - phiRMain r ((r : ℂ) - 1 + η))) (𝓝[>] 0)
      (𝓝 (((r.choose 2 : ℝ) / ((r - 2).factorial : ℝ) *
        ∑' ρ : NontrivialZeros, (zetaMult (ρ : ℂ) : ℝ) ^ 2 * ‖Gamma (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ∧
    0 < (r.choose 2 : ℝ) / ((r - 2).factorial : ℝ) *
      ∑' ρ : NontrivialZeros, (zetaMult (ρ : ℂ) : ℝ) ^ 2 * ‖Gamma (ρ : ℂ)‖ ^ 2 := by
  exact @GoldbachBoundaries.PhiRProof.phiR_sub_main_real_limit hRH hZ2 hZ3 r hr
/-- Proposition 4.4, positivity of the zero mass. Under RH and Z2 the multiplicity-squared Gamma mass at ordinate zero is positive. -/
theorem muZero_pos (hRH : RiemannHypothesis) (hZ2 : Z2) : 0 < muZero := by
  exact @GoldbachBoundaries.PhiRProof.muZero_pos hRH hZ2
/-- Proposition 4.4, unsubtracted limit formula. Assume RH, Z2, Z3 and r ≥ 2. The η-weighted unsubtracted right normal limit at r − 1 is the stated zero-mass term minus the real logarithmic term, divided by (r − 2)!. -/
theorem phiR_real_limit (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ => (η : ℂ) * PhiRc r ((r : ℂ) - 1 + η)) (𝓝[>] 0)
      (𝓝 ((((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
        ((r - 2).factorial : ℝ) : ℝ) : ℂ)) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit hRH hZ2 hZ3 r hr
/-- Proposition 4.4, tail pairing. At any real cutoff T, if the zero weights above absolute ordinate T are summable, their sum equals twice the sum over positive-ordinate zeros above T. -/
theorem tsum_zeroWeight_abs_tail_eq_two_mul_positive {T : ℝ} (hTail : Summable (fun ρ : {ρ : NontrivialZeros | T < |(ρ : ℂ).im|} =>
      zeroWeight (ρ.1 : ℂ))) :
    (∑' ρ : {ρ : NontrivialZeros | T < |(ρ : ℂ).im|}, zeroWeight (ρ.1 : ℂ)) =
      2 * ∑' ρ : {ρ : positiveZeros | T < (ρ.1 : ℂ).im}, zeroWeight (ρ.1.1 : ℂ) := by
  exact @GoldbachBoundaries.PhiRProof.tsum_zeroWeight_abs_tail_eq_two_mul_positive T hTail
/-- Proposition 4.4, auxiliary conditional upper bound. If every nontrivial zero has absolute ordinate > 14 (H14) and N(T) ≤ T²/8 for T ≥ 14 (HN), the zero mass μ₀ is less than 8.752 × 10⁻¹⁶. -/
theorem muZero_lt (h14 : H14) (hN : HN) : muZero < 8.752e-16 := by
  exact @GoldbachBoundaries.PhiRProof.muZero_lt h14 hN
/-- Proposition 4.4, auxiliary conditional negative value. Assume RH, Z2, Z3, H14, HN and 2 ≤ r ≤ 4 × 10¹⁵. The explicit real expression for the unsubtracted limit is negative. -/
theorem phiR_real_limit_neg (_hRH : RiemannHypothesis) (_hZ2 : Z2) (_hZ3 : Z3) (h14 : H14) (hN : HN) {r : ℕ} (hr : 2 ≤ r) (hrMax : r ≤ 4 * 10 ^ 15) :
    ((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
      ((r - 2).factorial : ℝ) < 0 := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit_neg _hRH _hZ2 _hZ3 h14 hN r hr hrMax
/-- Proposition 4.4, auxiliary conditional negative normal limit. Assume RH, Z2, Z3, H14, HN and 2 ≤ r ≤ 4 × 10¹⁵. The η-weighted unsubtracted right normal limit at r − 1 exists and is negative. -/
theorem phiR_tendsto_negative_real (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) (h14 : H14) (hN : HN) {r : ℕ} (hr : 2 ≤ r) (hrMax : r ≤ 4 * 10 ^ 15) :
    ∃ L : ℝ, L < 0 ∧
      Tendsto (fun η : ℝ => (η : ℂ) * PhiRc r ((r : ℂ) - 1 + η)) (𝓝[>] 0) (𝓝 (L : ℂ)) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_tendsto_negative_real hRH hZ2 hZ3 h14 hN r hr hrMax
end
end PhiRProof
namespace ResidueClass
section
open Paper2 (Z2 Z3 ZLittlewood)
/-- §3.5, The case q = 2, reduction of zero hypotheses. GRH at modulus two is equivalent to RH without further hypotheses. -/
theorem grh_two_iff_riemannHypothesis : GRH 2 ↔ RiemannHypothesis := by
  exact @GoldbachBoundaries.ResidueClass.grh_two_iff_riemannHypothesis
/-- §3.5, The case q = 2, Euler correction. For any natural r, the explicit Euler correction is meromorphic on ℂ. -/
theorem meromorphic_twoEulerCorrection (r : ℕ) : Meromorphic (twoEulerCorrection r) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphic_twoEulerCorrection r
/-- §3.5, The case q = 2, holomorphic extension. Under RH and r ≥ 2, the continued-series difference after subtracting the Euler correction on Re s > r − 1 extends holomorphically to Re s > r − 3/2. -/
theorem phiRc_sub_phiRTwoContinuation_extends (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (halfPlane ((r : ℝ) - 3 / 2)) ∧
      EqOn H (fun s ↦ PhiRProof.PhiRc r s - phiRTwoContinuation r s - twoEulerCorrection r s)
        (halfPlane ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.phiRc_sub_phiRTwoContinuation_extends hRH r hr
/-- §3.5, The case q = 2, continuation and universal boundary. Under RH, Z2, Z3, Littlewood's gap estimate and r ≥ 2, the explicit odd-series continuation is meromorphic on Re s > r − 1 and agrees pointwise on Re s > r. Every meromorphic continuation with codiscrete agreement there has boundary Re s = r − 1. -/
theorem phiR_two_natural_boundary_of_unrestricted (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood) {r : ℕ} (hr : 2 ≤ r) :
    (MeromorphicOn (phiRTwoContinuation r) (halfPlane ((r : ℝ) - 1)) ∧
      EqOn (phiRTwoContinuation r) (PhiR 2 r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR 2 r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_two_natural_boundary_of_unrestricted hRH hZ2 hZ3 hL r hr
end
section
open Phi2Proof (FL hL)
local notation "f₂" => smoothed 2
/-- §3.5, The case q = 2, subtracted remainder bound. Under RH, r ≥ 2 and δ > 0, the heat-power difference after removing the linear Euler term is at most C x^(−(r − 3/2 + δ)) in absolute value for 0 < x ≤ 1. -/
theorem abs_twoHeatRemainder_le (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1,
      |twoHeatRemainder r x| ≤ C * x ^ (-((r : ℝ) - 3 / 2 + δ)) := by
  exact @GoldbachBoundaries.ResidueClass.abs_twoHeatRemainder_le hRH r hr δ hδ
/-- §3.5, The case q = 2, remainder holomorphy. Under RH and r ≥ 2, the Gamma-normalized Mellin remainder is holomorphic on Re s > r − 3/2. -/
theorem analyticOnNhd_twoHolomorphicRemainder (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) :
    AnalyticOnNhd ℂ (twoHolomorphicRemainder r) (halfPlane ((r : ℝ) - 3 / 2)) := by
  exact @GoldbachBoundaries.ResidueClass.analyticOnNhd_twoHolomorphicRemainder hRH r hr
/-- §3.5, The case q = 2, remainder identity. Under RH and r ≥ 2, on Re s > r the normalized Mellin remainder equals the unrestricted series minus the odd series and the explicit Euler correction. -/
theorem eqOn_twoHolomorphicRemainder (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) :
    EqOn (twoHolomorphicRemainder r)
      (fun s ↦ ClassOnePalomar.PhiR r s - PhiR 2 r s - twoEulerCorrection r s)
      (halfPlane r) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_twoHolomorphicRemainder hRH r hr
end
section
open Phi2Proof (FL)
local notation "Λ" => ArithmeticFunction.vonMangoldt
local notation "f₂" => smoothed 2
/-- §3.5, The case q = 2, heat identity. For x > 0, the difference of the unrestricted and odd heat sums is the deleted powers-of-two heat sum. -/
theorem FL_sub_smoothed_two {x : ℝ} (hx : 0 < x) :
    FL x - f₂ x = deletedTwoHeat x := by
  exact @GoldbachBoundaries.ResidueClass.FL_sub_smoothed_two x hx
/-- §3.5, The case q = 2, heat continuity. The deleted heat sum is continuous on x > 0 with no zero hypotheses. -/
theorem continuousOn_deletedTwoHeat : ContinuousOn deletedTwoHeat (Ioi 0) := by
  exact @GoldbachBoundaries.ResidueClass.continuousOn_deletedTwoHeat
/-- §3.5, The case q = 2, heat bound. For any 0 < ε ≤ 1, the deleted heat sum is at most C x^(−ε) for all x > 0 with C nonnegative. -/
theorem deletedTwoHeat_le_rpow {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → deletedTwoHeat x ≤ C * x ^ (-ε) := by
  exact @GoldbachBoundaries.ResidueClass.deletedTwoHeat_le_rpow ε hε hε₁
/-- §3.5, The case q = 2, heat positivity bound. At every real x, the deleted heat sum is nonnegative. -/
theorem deletedTwoHeat_nonneg (x : ℝ) : 0 ≤ deletedTwoHeat x := by
  exact @GoldbachBoundaries.ResidueClass.deletedTwoHeat_nonneg x
/-- §3.5, The case q = 2, Euler factor. For Re z > 0, the deleted powers-of-two heat sum is Mellin integrable with the stated Gamma and geometric-series value. -/
theorem mellin_deletedTwoHeat {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun x ↦ (deletedTwoHeat x : ℂ)) z ∧
      mellin (fun x ↦ (deletedTwoHeat x : ℂ)) z =
        Gamma z * (Real.log 2 : ℂ) * (2 : ℂ) ^ (-z) / (1 - (2 : ℂ) ^ (-z)) := by
  exact @GoldbachBoundaries.ResidueClass.mellin_deletedTwoHeat z hz
end
section
variable (q : ℕ) [modulus_nonzero : NeZero q]
/-- Lemma 3.1, Dirichlet series identity. For nonzero q and Re s > 1, D agrees pointwise with the Dirichlet series for Λ on the class one modulo q. -/
theorem D_eq_lSeries {s : ℂ} (hs : 1 < s.re) :
    D q s = LSeries (fun n ↦ (mangoldtOne q n : ℂ)) s := by
  exact @GoldbachBoundaries.ResidueClass.D_eq_lSeries q inferInstance s hs
/-- Proposition 3.3, meromorphic correction. For nonzero q, W is meromorphic on ℂ. -/
theorem meromorphic_W : Meromorphic (W q) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphic_W q inferInstance
end
section
variable {m : ℕ} [conductor_nonzero : NeZero m] (ψ : DirichletCharacter ℂ m)
/-- Appendix A, reflection input for the primitive local expansion. For nonzero conductor m, primitive ψ modulo m, and Im z ≠ 0, the vanishing of L(ψ,z) is equivalent to that of L(ψ⁻¹,1−z). -/
theorem lFunction_reflection_zero_iff (hψ : ψ.IsPrimitive) {z : ℂ} (hz : z.im ≠ 0) :
    ψ.LFunction z = 0 ↔ (ψ⁻¹).LFunction (1 - z) = 0 := by
  exact @GoldbachBoundaries.ResidueClass.lFunction_reflection_zero_iff m inferInstance ψ hψ z hz
/-- Appendix A, preservation of order by primitive reflection. For nonzero conductor m, a primitive nonprincipal ψ modulo m, and Im z ≠ 0, the natural analytic orders at z and its reflected point agree for ψ and ψ⁻¹ respectively. -/
theorem lFunction_reflection_order (hψ : ψ.IsPrimitive) (hn : ψ ≠ 1) {z : ℂ} (hz : z.im ≠ 0) :
    analyticOrderNatAt ψ.LFunction z = analyticOrderNatAt (ψ⁻¹).LFunction (1 - z) := by
  exact @GoldbachBoundaries.ResidueClass.lFunction_reflection_order m inferInstance ψ hψ hn z hz
/-- Appendix A, logarithmic derivative reflection bound. For nonzero conductor m and a primitive nonprincipal ψ modulo m, a uniform logarithmic bound holds for the sum of the reflected logarithmic derivatives in 0 < Re z < 1, |Im z| ≥ 2 and away from zeros of L(ψ,z). -/
theorem exists_lFunction_reflection_logDeriv_bound (hψ : ψ.IsPrimitive) (hn : ψ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re < 1 → 2 ≤ |z.im| → ψ.LFunction z ≠ 0 →
      ‖logDeriv ψ.LFunction z + logDeriv (ψ⁻¹).LFunction (1 - z)‖ ≤ C * Real.log (2 + |z.im|) := by
  exact @GoldbachBoundaries.ResidueClass.exists_lFunction_reflection_logDeriv_bound m inferInstance ψ hψ hn
/-- Appendix A, primitive local expansion under GRH. For nonzero q and GRH at q, the local expansion holds for the nonprincipal inducing primitive L-functions. -/
theorem logDerivPrimitiveLocal_of_GRH {q : ℕ} [modulus_nonzero : NeZero q] (hGRH : GRH q) :
    LogDerivPrimitiveLocal q := by
  exact @GoldbachBoundaries.ResidueClass.logDerivPrimitiveLocal_of_GRH q inferInstance hGRH
/-- Appendix A, primitive local expansion under finite exceptions. For nonzero q, finiteness of the distinct off-line strip zeros of the inducing family implies the local expansion for the nonprincipal inducing primitive L-functions. -/
theorem logDerivPrimitiveLocal_of_finite_exceptions {q : ℕ} [modulus_nonzero : NeZero q]
    (hE : (OffLineZeros q).Finite) : LogDerivPrimitiveLocal q := by
  exact @GoldbachBoundaries.ResidueClass.logDerivPrimitiveLocal_of_finite_exceptions q inferInstance hE
end
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
variable [modulus_nonzero : NeZero q]
/-- Lemma 3.1, preservation of zero orders. For nonzero q, any character χ modulo q, Re s > 0 and s ≠ 1, the analytic order as a natural number of L(s,χ) equals the primitive order. -/
theorem analyticOrderNatAt_lFunction_eq_primitiveMult {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    analyticOrderNatAt χ.LFunction s = primitiveMult χ s := by
  exact @GoldbachBoundaries.ResidueClass.analyticOrderNatAt_lFunction_eq_primitiveMult q χ inferInstance s hs hs₁
/-- Lemma 3.1, corrected character average. For nonzero q, Re s > 0, s ≠ 1, and every inducing primitive L-function nonzero at s, D equals the stated character average with the removed Euler factors included. -/
theorem D_eq_primitive_average {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) (hne : ∀ χ : DirichletCharacter ℂ q, primitiveL χ s ≠ 0) :
    D q s = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      (-logDeriv (primitiveL χ) s - ∑ p ∈ q.primeFactors,
        χ.primitiveCharacter p * (p : ℂ) ^ (-s) * (Real.log p : ℂ) / eulerFactor χ p s) := by
  exact @GoldbachBoundaries.ResidueClass.D_eq_primitive_average q inferInstance s hs hs₁ hne
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- Lemma 3.2, weight summability. Under nonzero q and GRH at q, the absolute Gamma-weighted coefficients on the critical line are summable. -/
theorem summable_norm_gammaWeight (hGRH : GRH q) :
    Summable (fun t : Ordinates q ↦ ‖gammaWeight q t‖) := by
  exact @GoldbachBoundaries.ResidueClass.summable_norm_gammaWeight q inferInstance hGRH
/-- Proposition 3.3, holomorphic correction with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion and 0 < δ < 1/2, the correction is complex differentiable on Re s > 1/2 + δ. -/
theorem differentiableOn_holomorphicCorrection (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    DifferentiableOn ℂ (holomorphicCorrection q) (halfPlane (1 / 2 + δ)) := by
  exact @GoldbachBoundaries.ResidueClass.differentiableOn_holomorphicCorrection q inferInstance hGRH hZ3 hLocal δ hδ hδ'
/-- Proposition 3.3, binary Mellin decomposition with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion and Re s > 2, Γ(s) times the binary series equals W plus the ordered pair sum and holomorphic correction. -/
theorem Gamma_mul_Phi2_eq (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {s : ℂ} (hs : 2 < s.re) :
    Gamma s * Phi2 q s = W q s + cauchySquare q s + holomorphicCorrection q s := by
  exact @GoldbachBoundaries.ResidueClass.Gamma_mul_Phi2_eq q inferInstance hGRH hZ3 hLocal s hs
/-- Proposition 3.3, meromorphy with primitive local premise. Under nonzero q, GRH at q, Z3 and the primitive local expansion, the explicit binary continuation is meromorphic on Re s > 1. -/
theorem meromorphicOn_phi2Continuation (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) : MeromorphicOn (phi2Continuation q) HH := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOn_phi2Continuation q inferInstance hGRH hZ3 hLocal
/-- Proposition 3.3, pointwise agreement with primitive local premise. Under nonzero q, GRH at q, Z3 and the primitive local expansion, the explicit binary continuation equals the series at every point of Re s > 2. -/
theorem eqOn_phi2Continuation (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) :
    EqOn (phi2Continuation q) (Phi2 q) (halfPlane 2) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_phi2Continuation q inferInstance hGRH hZ3 hLocal
/-- Lemma 3.4, normal limit of the pair sum. Under nonzero q and GRH at q, for every real τ the right normal η-weighted limit of the ordered pair sum at 1 + iτ is the pair atom. -/
theorem tendsto_radial_cauchySquare (hGRH : GRH q) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) * cauchySquare q (1 + τ * I + η))
      (𝓝[>] 0) (𝓝 (pairResidue q τ)) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_cauchySquare q inferInstance hGRH τ
/-- Lemma 3.4, corrected pair-sum limit with primitive local premise. Under nonzero q, GRH at q, Z3 and the primitive local expansion, for every real τ the right normal η-weighted limit of the pair sum plus holomorphic correction at 1 + iτ is the pair atom. -/
theorem tendsto_radial_regularPart (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (cauchySquare q (1 + τ * I + η) + holomorphicCorrection q (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ)) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_regularPart q inferInstance hGRH hZ3 hLocal τ
/-- Lemma 3.4, Gamma-normalized limit with primitive local premise. Under nonzero q, GRH at q, Z3 and the primitive local expansion, for every real τ the right normal η-weighted limit at 1 + iτ after subtracting W/Γ is the pair atom divided by Γ(1 + iτ). -/
theorem tendsto_radial_phi2Continuation (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phi2Continuation q (1 + τ * I + η) - W q (1 + τ * I + η) / Gamma (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ / Gamma (1 + τ * I))) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_phi2Continuation q inferInstance hGRH hZ3 hLocal τ
/-- Theorem 3.6, regular part boundary with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion, Littlewood's gap estimate and strip Stirling, the pair sum plus holomorphic correction on Re s > 1 has boundary Re s = 1. -/
theorem isNaturalBoundary_regularPart (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    IsNaturalBoundary (fun s ↦ cauchySquare q s + holomorphicCorrection q s) HH lineOne := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_regularPart q inferInstance hGRH hZ3 hLocal hGap hStir
/-- Theorem 3.6, universal boundary with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion, Littlewood's gap estimate and strip Stirling, every F meromorphic on Re s > 1 with codiscrete binary series agreement on Re s > 2 has boundary Re s = 1. -/
theorem isNaturalBoundary_phi2_of_agrees (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) (F : ℂ → ℂ) (hF : MeromorphicOn F HH) (hAgree : F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q) :
    IsNaturalBoundary F HH lineOne := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_phi2_of_agrees q inferInstance hGRH hZ3 hLocal hGap hStir F hF hAgree
/-- Lemma 3.5, density with exclusions. Under nonzero q, GRH at q, Littlewood's gap estimate and strip Stirling, for any real y, ε > 0 and finite set E of ordinates, a distinct τ within ε of y outside E has nonzero atom. -/
theorem exists_nearby_pairResidue_ne_zero (hGRH : GRH q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) (y : ℝ) {ε : ℝ} (hε : 0 < ε) {E : Set ℝ} (hE : E.Finite) :
    ∃ τ : ℝ, τ ≠ y ∧ |τ - y| < ε ∧ τ ∉ E ∧ pairResidue q τ ≠ 0 := by
  exact @GoldbachBoundaries.ResidueClass.exists_nearby_pairResidue_ne_zero q inferInstance hGRH hGap hStir y ε hε E hE
/-- Lemma 3.2, vertical remainder bound. For nonzero q and any real δ, the vertical remainder is bounded in norm by C x^(−δ) for a nonnegative C and all x > 0. -/
theorem norm_lineRemainder_le (q : ℕ) [modulus_nonzero : NeZero q] (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, ‖lineRemainder q δ x‖ ≤ C * x ^ (-δ) := by
  exact @GoldbachBoundaries.ResidueClass.norm_lineRemainder_le q inferInstance δ
/-- Theorem 3.9, heat expansion in the proof. For nonzero q, assume Z3, the primitive local expansion, all strip zeros of absolute height ≥ T on the critical line, 0 < δ < 1/2, x > 0, and a finite set E of exactly the off-line strip zeros all to the right of δ. The expansion gains the exceptional zero sum with the residue sign. -/
theorem smoothed_explicit_formula_with_exceptions {T : ℝ} (hline : ∀ (χ : DirichletCharacter ℂ q) ρ, ρ ∈ primitiveZeros χ →
      T ≤ |ρ.im| → ρ.re = 1 / 2) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : 0 < x) {E : Finset ℂ} (hE : ∀ p, p ∈ E ↔ p ∈ OffLineZeros q) (hleft : ∀ p ∈ E, δ < Complex.re p) :
    (smoothed q x : ℂ) =
      principalWeight q / (x : ℂ) - zeroTerm q x - exceptionalTerm q E x + lineRemainder q δ x := by
  exact @GoldbachBoundaries.ResidueClass.smoothed_explicit_formula_with_exceptions q inferInstance T hline hZ3 hLocal δ x hδ hδ' hx E hE hleft
/-- Lemma 3.2, heat expansion with primitive local premise. For nonzero q, GRH at q, Z3, the primitive local expansion, 0 < δ < 1/2 and x > 0, the heat sum is its principal term minus the critical zero sum plus the vertical remainder. -/
theorem smoothed_explicit_formula (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : 0 < x) :
    (smoothed q x : ℂ) =
      principalWeight q / (x : ℂ) - zeroTerm q x + lineRemainder q δ x := by
  exact @GoldbachBoundaries.ResidueClass.smoothed_explicit_formula q inferInstance hGRH hZ3 hLocal δ x hδ hδ' hx
/-- Proposition 3.7, higher-fold decomposition with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion, r ≥ 2 and Re s > r, Γ times the higher-fold series splits into the translated binary and linear terms, the constant pole term, and the higher remainder. -/
theorem Gamma_mul_PhiR_eq (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : (r : ℝ) < s.re) :
    Gamma s * PhiR q r s =
      binaryFactor q r * (Gamma (s - r + 2) * Phi2 q (s - r + 2)) +
      linearFactor q r * (Gamma (s - r + 1) * D q (s - r + 1)) +
      constantFactor q r / (s - r) + higherRemainder q r s := by
  exact @GoldbachBoundaries.ResidueClass.Gamma_mul_PhiR_eq q inferInstance hGRH hZ3 hLocal r hr s hs
/-- Proposition 3.7, higher-fold meromorphy with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion and r ≥ 2, the explicit higher-fold continuation is meromorphic on Re s > r − 1. -/
theorem meromorphicOn_phiRContinuation (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {r : ℕ} (hr : 2 ≤ r) :
    MeromorphicOn (phiRContinuation q r) (halfPlane ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOn_phiRContinuation q inferInstance hGRH hZ3 hLocal r hr
/-- Proposition 3.7, higher-fold agreement with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion and r ≥ 2, the explicit continuation agrees pointwise on Re s > r with the series. -/
theorem eqOn_phiRContinuation (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {r : ℕ} (hr : 2 ≤ r) :
    EqOn (phiRContinuation q r) (PhiR q r) (halfPlane r) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_phiRContinuation q inferInstance hGRH hZ3 hLocal r hr
/-- Theorem 3.8, universal boundary with primitive local premise. Under nonzero q, GRH at q, Z3, the primitive local expansion, Littlewood's gap estimate, strip Stirling and r ≥ 2, every F meromorphic on Re s > r − 1 with codiscrete series agreement on Re s > r has boundary Re s = r − 1. -/
theorem isNaturalBoundary_phiR_of_agrees (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) {r : ℕ} (hr : 2 ≤ r) (F : ℂ → ℂ) (hF : MeromorphicOn F (halfPlane ((r : ℝ) - 1))) (hAgree : F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r) :
    IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_phiR_of_agrees q inferInstance hGRH hZ3 hLocal hGap hStir r hr F hF hAgree
/-- Lemma 3.5, pole exclusions in the boundary proof. For nonzero q and real a,b, only finitely many t ∈ [a,b] give a pole of W at 1 + it. -/
theorem finite_W_poles_line_Icc (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ meromorphicOrderAt (W q) (1 + t * I) < 0}.Finite := by
  exact @GoldbachBoundaries.ResidueClass.finite_W_poles_line_Icc q inferInstance a b
/-- Theorem 4.1, positive regularized limit with primitive local premise. Under nonzero q, q ≥ 2, GRH at q, Z3, the primitive local expansion and r ≥ 2, the η-weighted class-one right normal limit at r − 1 after main-term subtraction equals the stated φ(q)-normalized squared-weight sum and is positive. -/
theorem phiR_sub_main_real_limit (_hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phiRContinuation q r ((r : ℂ) - 1 + η) - phiRMain q r ((r : ℂ) - 1 + η))) (𝓝[>] 0)
      (𝓝 (((r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
        ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 : ℝ) : ℂ)) ∧
    0 < (r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
      ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 := by
  exact @GoldbachBoundaries.ResidueClass.phiR_sub_main_real_limit q inferInstance _hq hGRH hZ3 hLocal r hr
/-- Theorem 3.6, continuation and universal boundary with primitive local premise. Under nonzero q, q ≥ 2, GRH at q, Z3, the primitive local expansion, Littlewood's gap estimate
and strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2, and every meromorphic function on Re s > 1 with codiscrete agreement there has
boundary Re s = 1. -/
theorem phi2_natural_boundary (_hq : 2 ≤ q) (_hGRH : GRH q) (_hZ3 : Paper2.Z3) (_hLocal : LogDerivPrimitiveLocal q) (_hGap : Paper2.ZLittlewood) (_hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary q inferInstance _hq _hGRH _hZ3 _hLocal _hGap _hStir
/-- Theorem 3.8, continuation and universal boundary with primitive local premise. Under nonzero q, q ≥ 2, GRH at q, Z3, the primitive local expansion, Littlewood's gap estimate,
strip Stirling and r ≥ 2, a meromorphic continuation to Re s > r − 1 agrees pointwise on Re s > r, and every meromorphic continuation with codiscrete agreement there has
boundary Re s = r − 1. -/
theorem phiR_natural_boundary (_hq : 2 ≤ q) (_hGRH : GRH q) (_hZ3 : Paper2.Z3) (_hLocal : LogDerivPrimitiveLocal q) (_hGap : Paper2.ZLittlewood) (_hStir : Phi2HInf.StirlingStrip) {r : ℕ} (_hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧
      EqOn F (PhiR q r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_natural_boundary q inferInstance _hq _hGRH _hZ3 _hLocal _hGap _hStir r _hr
/-- Lemma 3.2, uniform local bound in the heat expansion. For nonzero q, GRH at q and Z3, the local logarithmic-derivative expansion has uniform logarithmic error over all characters modulo q for 0 < Re z ≤ 2 at large absolute height, away from zeros. -/
theorem exists_logDeriv_primitive_local_bound_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) :
    ∃ A T₀ : ℝ, 0 ≤ A ∧ 2 ≤ T₀ ∧
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.re → z.re ≤ 2 → T₀ ≤ |z.im| →
        primitiveL χ z ≠ 0 →
        ‖logDeriv (primitiveL χ) z -
          ∑ᶠ (ρ) (_hm : ρ ∈ {ρ ∈ primitiveZeros χ | |ρ.im - z.im| ≤ 1}),
            (primitiveMult χ ρ : ℂ) / (z - ρ)‖ ≤ A * Real.log (2 + |z.im|) := by
  exact @GoldbachBoundaries.ResidueClass.exists_logDeriv_primitive_local_bound_of_proved q inferInstance hGRH hZ3
/-- Lemma 3.2, separated local logarithmic-derivative bound. For nonzero q, GRH at q and Z3, in 0 < Re z ≤ 2 at large absolute height and away from zeros, distance at least d > 0 from every strip zero in the unit height window gives the stated A log(2 + |Im z|) + B log(|Im z| + 4)/d bound. -/
theorem exists_norm_logDeriv_primitive_le_of_separated_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) :
    ∃ A B T₀ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ) (d : ℝ), 0 < d → 0 < z.re → z.re ≤ 2 →
        T₀ ≤ |z.im| → primitiveL χ z ≠ 0 →
        (∀ ρ ∈ primitiveZeros χ, |ρ.im - z.im| ≤ 1 → d ≤ ‖z - ρ‖) →
        ‖logDeriv (primitiveL χ) z‖ ≤ A * Real.log (2 + |z.im|) + B * Real.log (|z.im| + 4) / d := by
  exact @GoldbachBoundaries.ResidueClass.exists_norm_logDeriv_primitive_le_of_separated_of_proved q inferInstance hGRH hZ3
/-- Lemma 3.2, left vertical contour bound. For nonzero q, GRH at q, Z3 and 0 < δ < 1/2, the norm of D on Re z = δ has a uniform K(1 + |Im z|) bound. -/
theorem exists_norm_D_left_bound_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ K : ℝ, ∀ y : ℝ, ‖D q (δ + y * I)‖ ≤ K * (1 + |y|) := by
  exact @GoldbachBoundaries.ResidueClass.exists_norm_D_left_bound_of_proved q inferInstance hGRH hZ3 δ hδ hδ'
/-- Lemma 3.2, left vertical contour integrability. For nonzero q, GRH at q, Z3 and 0 < δ < 1/2, ΓD is integrable in height on Re z = δ. -/
theorem integrable_Gamma_mul_D_left_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    Integrable fun y : ℝ ↦ Gamma (δ + y * I) * D q (δ + y * I) := by
  exact @GoldbachBoundaries.ResidueClass.integrable_Gamma_mul_D_left_of_proved q inferInstance hGRH hZ3 δ hδ hδ'
/-- Lemma 3.2, horizontal contours. For nonzero q, GRH at q, Z3 and δ > 0, each sufficiently high unit window has a height H avoiding the absolute critical ordinates with a K(1 + H)² bound for D on δ ≤ Re z ≤ 2 and |Im z| = H. -/
theorem exists_D_horizontal_bounds_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∃ H ∈ Icc Y (Y + 1),
      (∀ t ∈ Ordinates q, |t| ≠ H) ∧
      ∀ z : ℂ, δ ≤ z.re → z.re ≤ 2 → |z.im| = H → ‖D q z‖ ≤ K * (1 + H) ^ 2 := by
  exact @GoldbachBoundaries.ResidueClass.exists_D_horizontal_bounds_of_proved q inferInstance hGRH hZ3 δ hδ
/-- Lemma 3.2, heat expansion. For nonzero q, GRH at q, Z3, 0 < δ < 1/2 and x > 0, the heat sum equals its principal term minus the critical zero sum plus the vertical remainder. -/
theorem smoothed_explicit_formula_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : 0 < x) :
    (smoothed q x : ℂ) =
      principalWeight q / (x : ℂ) - zeroTerm q x + lineRemainder q δ x := by
  exact @GoldbachBoundaries.ResidueClass.smoothed_explicit_formula_of_proved q inferInstance hGRH hZ3 δ x hδ hδ' hx
/-- Proposition 3.3, small-x square-remainder bound. For nonzero q, GRH at q, Z3 and 0 < δ < 1/2, the small remainder is bounded by C x^(−1/2−δ) on 0 < x ≤ 1. -/
theorem exists_norm_smallRemainder_bound_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, ‖smallRemainder q x‖ ≤ C * x ^ (-(1 / 2 + δ)) := by
  exact @GoldbachBoundaries.ResidueClass.exists_norm_smallRemainder_bound_of_proved q inferInstance hGRH hZ3 δ hδ hδ'
/-- Proposition 3.3, holomorphic correction. Under nonzero q, GRH at q, Z3 and 0 < δ < 1/2, the correction is complex differentiable on Re s > 1/2 + δ. -/
theorem differentiableOn_holomorphicCorrection_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    DifferentiableOn ℂ (holomorphicCorrection q) (halfPlane (1 / 2 + δ)) := by
  exact @GoldbachBoundaries.ResidueClass.differentiableOn_holomorphicCorrection_of_proved q inferInstance hGRH hZ3 δ hδ hδ'
/-- Proposition 3.3, binary Mellin decomposition. Under nonzero q, GRH at q, Z3 and Re s > 2, Γ(s) times the binary series equals W plus the ordered pair sum and holomorphic correction. -/
theorem Gamma_mul_Phi2_eq_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {s : ℂ} (hs : 2 < s.re) :
    Gamma s * Phi2 q s = W q s + cauchySquare q s + holomorphicCorrection q s := by
  exact @GoldbachBoundaries.ResidueClass.Gamma_mul_Phi2_eq_of_proved q inferInstance hGRH hZ3 s hs
/-- Proposition 3.3, meromorphy. Under nonzero q, GRH at q and Z3, the explicit binary continuation is meromorphic on Re s > 1. -/
theorem meromorphicOn_phi2Continuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) :
    MeromorphicOn (phi2Continuation q) HH := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOn_phi2Continuation_of_proved q inferInstance hGRH hZ3
/-- Proposition 3.3, pointwise agreement. Under nonzero q, GRH at q and Z3, the explicit binary continuation equals the series pointwise on Re s > 2. -/
theorem eqOn_phi2Continuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) :
    EqOn (phi2Continuation q) (Phi2 q) (halfPlane 2) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_phi2Continuation_of_proved q inferInstance hGRH hZ3
/-- Lemma 3.4, corrected pair-sum normal limit. Under nonzero q, GRH at q and Z3, at every real τ the η-weighted right normal limit of the pair sum plus holomorphic correction at 1 + iτ is the pair atom. -/
theorem tendsto_radial_regularPart_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (cauchySquare q (1 + τ * I + η) + holomorphicCorrection q (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ)) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_regularPart_of_proved q inferInstance hGRH hZ3 τ
/-- Lemma 3.4, Gamma-normalized normal limit. Under nonzero q, GRH at q and Z3, at every real τ the η-weighted right normal limit at 1 + iτ after subtracting W/Γ is the pair atom divided by Γ(1 + iτ). -/
theorem tendsto_radial_phi2Continuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phi2Continuation q (1 + τ * I + η) - W q (1 + τ * I + η) / Gamma (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ / Gamma (1 + τ * I))) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_phi2Continuation_of_proved q inferInstance hGRH hZ3 τ
/-- Theorem 3.6, regular part boundary. Under nonzero q, GRH at q, Z3, Littlewood's gap estimate and strip Stirling, the pair sum plus holomorphic correction on Re s > 1 has boundary Re s = 1. -/
theorem isNaturalBoundary_regularPart_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    IsNaturalBoundary (fun s ↦ cauchySquare q s + holomorphicCorrection q s) HH lineOne := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_regularPart_of_proved q inferInstance hGRH hZ3 hGap hStir
/-- Theorem 3.6, universal boundary. Under nonzero q, GRH at q, Z3, Littlewood's gap estimate and strip Stirling, every F meromorphic on Re s > 1 with codiscrete binary series agreement on Re s > 2 has boundary Re s = 1. -/
theorem isNaturalBoundary_phi2_of_agrees_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) (F : ℂ → ℂ) (hF : MeromorphicOn F HH) (hAgree : F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q) :
    IsNaturalBoundary F HH lineOne := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_phi2_of_agrees_of_proved q inferInstance hGRH hZ3 hGap hStir F hF hAgree
/-- Proposition 3.7, higher-fold decomposition. Under nonzero q, GRH at q, Z3, r ≥ 2 and Re s > r, Γ times the higher-fold series splits into the translated binary and linear terms, the constant pole term and higher remainder. -/
theorem Gamma_mul_PhiR_eq_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : (r : ℝ) < s.re) :
    Gamma s * PhiR q r s =
      binaryFactor q r * (Gamma (s - r + 2) * Phi2 q (s - r + 2)) +
      linearFactor q r * (Gamma (s - r + 1) * D q (s - r + 1)) +
      constantFactor q r / (s - r) + higherRemainder q r s := by
  exact @GoldbachBoundaries.ResidueClass.Gamma_mul_PhiR_eq_of_proved q inferInstance hGRH hZ3 r hr s hs
/-- Proposition 3.7, higher-fold meromorphy. Under nonzero q, GRH at q, Z3 and r ≥ 2, the explicit continuation is meromorphic on Re s > r − 1. -/
theorem meromorphicOn_phiRContinuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    MeromorphicOn (phiRContinuation q r) (halfPlane ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOn_phiRContinuation_of_proved q inferInstance hGRH hZ3 r hr
/-- Proposition 3.7, higher-fold agreement. Under nonzero q, GRH at q, Z3 and r ≥ 2, the explicit continuation equals the series pointwise on Re s > r. -/
theorem eqOn_phiRContinuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    EqOn (phiRContinuation q r) (PhiR q r) (halfPlane r) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_phiRContinuation_of_proved q inferInstance hGRH hZ3 r hr
/-- Theorem 3.8, universal boundary. Under nonzero q, GRH at q, Z3, Littlewood's gap estimate, strip Stirling and r ≥ 2, every F meromorphic on Re s > r − 1 with codiscrete series agreement on Re s > r has boundary Re s = r − 1. -/
theorem isNaturalBoundary_phiR_of_agrees_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) {r : ℕ} (hr : 2 ≤ r) (F : ℂ → ℂ) (hF : MeromorphicOn F (halfPlane ((r : ℝ) - 1))) (hAgree : F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r) :
    IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.isNaturalBoundary_phiR_of_agrees_of_proved q inferInstance hGRH hZ3 hGap hStir r hr F hF hAgree
/-- Theorem 4.1, positive regularized limit. Under nonzero q, q ≥ 2, GRH at q, Z3 and r ≥ 2, the η-weighted class-one right normal limit at r − 1 after main-term subtraction equals the stated φ(q)-normalized squared-weight sum and is positive. -/
theorem phiR_sub_main_real_limit_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phiRContinuation q r ((r : ℂ) - 1 + η) - phiRMain q r ((r : ℂ) - 1 + η))) (𝓝[>] 0)
      (𝓝 (((r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
        ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 : ℝ) : ℂ)) ∧
    0 < (r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
      ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 := by
  exact @GoldbachBoundaries.ResidueClass.phiR_sub_main_real_limit_of_proved q inferInstance hq hGRH hZ3 r hr
/-- Theorem 3.6, continuation and universal boundary. Under nonzero q, q ≥ 2, GRH at q, Z3, Littlewood's gap estimate and strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2, and every meromorphic continuation with codiscrete agreement there has boundary Re s = 1. -/
theorem phi2_natural_boundary_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary_of_proved q inferInstance hq hGRH hZ3 hGap hStir
/-- Theorem 3.8, continuation and universal boundary. Under nonzero q, q ≥ 2, GRH at q, Z3, Littlewood's gap estimate, strip Stirling and r ≥ 2, a meromorphic continuation to Re s > r − 1 agrees pointwise on Re s > r, and every meromorphic continuation with codiscrete agreement there has boundary Re s = r − 1. -/
theorem phiR_natural_boundary_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) {r : ℕ} (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧
      EqOn F (PhiR q r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_natural_boundary_of_proved q inferInstance hq hGRH hZ3 hGap hStir r hr
/-- Theorem 3.9, meromorphy of exceptional terms in the proof. For nonzero q and any finite set E of complex points, the mixed and finite-pair contribution is meromorphic on ℂ. -/
theorem meromorphic_exceptionalCauchy (E : Finset ℂ) : Meromorphic (exceptionalCauchy q E) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphic_exceptionalCauchy q inferInstance E
/-- Theorem 3.9, binary case with primitive local premise. Under nonzero q, q ≥ 2, finite off-line strip zeros, Z3, the primitive local expansion, Littlewood's gap estimate and
strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2, and every meromorphic continuation with codiscrete agreement there has boundary Re s = 1. -/
theorem phi2_natural_boundary_finite_exceptions_of_local (_hq : 2 ≤ q) (hE : (OffLineZeros q).Finite) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary_finite_exceptions_of_local q inferInstance _hq hE hZ3 hLocal hGap hStir
/-- Theorem 3.9, binary case. Under nonzero q, q ≥ 2, finite off-line strip zeros, Z3, Littlewood's gap estimate and strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2, and every meromorphic continuation with codiscrete agreement there has boundary Re s = 1. -/
theorem phi2_natural_boundary_finite_exceptions (hq : 2 ≤ q) (hE : (OffLineZeros q).Finite) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary_finite_exceptions q inferInstance hq hE hZ3 hGap hStir
/-- Theorem 3.9, continuation and universal boundary. Under nonzero q, q ≥ 2, finite off-line strip zeros, Z3, Littlewood's gap estimate, strip Stirling and r ≥ 2, a meromorphic continuation to Re s > r − 1 agrees pointwise on Re s > r, and every meromorphic continuation with codiscrete agreement there has boundary Re s = r − 1. -/
theorem phiR_natural_boundary_finite_exceptions (hq : 2 ≤ q) (hE : (OffLineZeros q).Finite) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) {r : ℕ} (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧
      EqOn F (PhiR q r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_natural_boundary_finite_exceptions q inferInstance hq hE hZ3 hGap hStir r hr
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q] (χ : DirichletCharacter ℂ q)
/-- Lemma 3.1, zero-free region input. For nonzero q and any character χ modulo q, its inducing primitive L-function is nonzero at each s with Re s ≥ 1, using Mathlib's totalized value at a pole. -/
theorem primitiveL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    primitiveL χ s ≠ 0 := by
  exact @GoldbachBoundaries.ResidueClass.primitiveL_ne_zero_of_one_le_re q inferInstance χ s hs
/-- Lemma 3.1, global meromorphy. For nonzero q, D is meromorphic on ℂ. -/
theorem meromorphic_D : Meromorphic (D q) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphic_D q inferInstance
/-- Lemma 3.1, regular points. For nonzero q, Re s > 0 and s ≠ 1, D is analytic at s if all inducing primitive L-functions are nonzero there. -/
theorem analyticAt_D {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) (hne : ∀ χ : DirichletCharacter ℂ q, primitiveL χ s ≠ 0) :
    AnalyticAt ℂ (D q) s := by
  exact @GoldbachBoundaries.ResidueClass.analyticAt_D q inferInstance s hs hs₁ hne
/-- Lemma 3.1, residue at one. For nonzero q, D has punctured product limit 1/φ(q) at s = 1. -/
theorem hasResidue_D_one : HasResidue (D q) 1 (q.totient : ℂ)⁻¹ := by
  exact @GoldbachBoundaries.ResidueClass.hasResidue_D_one q inferInstance
/-- Lemma 3.1, residues away from one. For nonzero q, Re s > 0 and s ≠ 1, the punctured product limit for D is minus the aggregate primitive multiplicity divided by φ(q). -/
theorem hasResidue_D {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    HasResidue (D q) s (-(q.totient : ℂ)⁻¹ * (totalMult q s : ℂ)) := by
  exact @GoldbachBoundaries.ResidueClass.hasResidue_D q inferInstance s hs hs₁
/-- Lemma 3.1, simple pole at one. For nonzero q, D has order −1 at s = 1. -/
theorem meromorphicOrderAt_D_one :
    meromorphicOrderAt (D q) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOrderAt_D_one q inferInstance
/-- Lemma 3.1, simple poles at zeros. For nonzero q, Re s > 0, s ≠ 1 and positive aggregate multiplicity at s, D has order −1 there. -/
theorem meromorphicOrderAt_D_of_pos_mult {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) (hm : 0 < totalMult q s) : meromorphicOrderAt (D q) s = ((-1 : ℤ) : WithTop ℤ) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOrderAt_D_of_pos_mult q inferInstance s hs hs₁ hm
/-- Lemma 3.2, critical-line count for Theorem 3.9. For nonzero q, every centered unit window has critical-line multiplicity mass at most a constant times log(|V| + 4). -/
theorem exists_ordinate_window_mass_bound_unconditional (q : ℕ) [modulus_nonzero : NeZero q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ,
      (∑ᶠ (t) (_hm : t ∈ Ordinates q ∩ Icc (V - 1 / 2) (V + 1 / 2)), (ordinateWeight q t : ℝ)) ≤
        C * Real.log (|V| + 4) := by
  exact @GoldbachBoundaries.ResidueClass.exists_ordinate_window_mass_bound_unconditional q inferInstance
/-- Lemma 3.2, local zero count. Under nonzero q and GRH at q, the critical-line multiplicity mass in every centered unit window is at most a constant times log(|V| + 4). -/
theorem exists_ordinate_window_mass_bound (hGRH : GRH q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ,
      (∑ᶠ (t) (_hm : t ∈ Ordinates q ∩ Icc (V - 1 / 2) (V + 1 / 2)), (ordinateWeight q t : ℝ)) ≤
        C * Real.log (|V| + 4) := by
  exact @GoldbachBoundaries.ResidueClass.exists_ordinate_window_mass_bound q inferInstance hGRH
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q] {τ : ℝ}
/-- Lemma 3.5, large-ordinate noncancellation. Under nonzero q, GRH at q, strip Stirling and Y > 0, there is U ≥ Y + 1 such that for |τ| ≤ Y, a nonempty fibre whose pairs all have both absolute ordinates > U gives a nonzero atom. -/
theorem exists_pairResidue_ne_zero (hGRH : GRH q) (hStir : Phi2HInf.StirlingStrip) {Y : ℝ} (hY : 0 < Y) :
    ∃ U : ℝ, Y + 1 ≤ U ∧ ∀ τ : ℝ, |τ| ≤ Y →
      Nonempty (pairFibre q τ) →
      (∀ p : pairFibre q τ, U < |(p.1.1 : ℝ)| ∧ U < |(p.1.2 : ℝ)|) →
      pairResidue q τ ≠ 0 := by
  exact @GoldbachBoundaries.ResidueClass.exists_pairResidue_ne_zero q inferInstance hGRH hStir Y hY
end
end ResidueClass
end ClassOnePalomar
