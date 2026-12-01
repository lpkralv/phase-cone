module

public import Mathlib
import GoldbachBoundaries
import all GoldbachBoundaries.ResidueClass.TwoDeletionRemainder
import all GoldbachBoundaries.ResidueClass.TwoBoundary
import all GoldbachBoundaries.ResidueClass.LocalProved
import all GoldbachBoundaries.ResidueClass.HigherReduction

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
/-- The open right half-plane `Re s > a`. -/
def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}
/-- The open right half-plane `Re s > 1`. -/
abbrev HH : Set ℂ := halfPlane 1
/-- The vertical line `Re s = 1`. -/
def lineOne : Set ℂ := {s | s.re = 1}
/-- The zeros of ζ in the open critical strip 0 < Re ρ < 1. -/
def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The meromorphic order of ζ at `ρ`, with infinite order and negative orders mapped to zero.
At a nontrivial zero this gives its multiplicity. -/
def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat
/-- The punctured limit of (s − a) f(s) at a is c. For a meromorphic germ of order at least −1 this is its Laurent residue. -/
def HasResidue (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun s => (s - a) * f s) (𝓝[≠] a) (𝓝 c)
/-- No positive-radius disc centered at `z₀` admits a meromorphic function agreeing with `F` on its overlap with `U` except on a set with no accumulation point in that overlap. -/
def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F
/-- At each point of `L`, the no-disc-extension property for `F` on `U` with codiscrete agreement.
The boundary theorems supply meromorphy on `U` and identify `L` as the boundary line. -/
def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀
/-- The negative logarithmic derivative `−ζ′(z)/ζ(z)`, with totalized division. -/
def negLogDerivZeta (z : ℂ) : ℂ := -(deriv riemannZeta z / riemannZeta z)
namespace Phi2Proof
/-- `FL(t) = ∑_{n ≥ 1} Λ(n) e^{-nt}` (Sol's `F(x)`; `Λ(0) = 0`). Meaningful for `t > 0`. -/
def FL (t : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-((n : ℝ) * t))
/-- The unrestricted von Mangoldt heat sum with its leading term `1/t` subtracted. -/
def hL (t : ℝ) : ℝ := FL t - 1 / t
/-- The Mellin integral of the unrestricted heat sum over `t > 1`. -/
def e1L (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (FL t : ℂ) * (t : ℂ) ^ (z - 1)
/-- The Mellin integral of the square of the unrestricted heat sum over `t > 1`. -/
def E2L (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- The Mellin integral over `0 < t ≤ 1` of the squared residual heat sum `(FL t − 1/t)^2`. -/
def RrL (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, ((hL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- The binary Mellin remainder `(E2L s − 2 e1L (s − 1) + RrL s) / Γ(s)`. -/
def Hphi2 (s : ℂ) : ℂ := (E2L s - 2 * e1L (s - 1) + RrL s) * (Gamma s)⁻¹
/-- The unrestricted binary main term `2(−ζ′/ζ)(s − 1)/(s − 1) − 1/(Γ(s)(s − 2))`. -/
def phi2Main (s : ℂ) : ℂ := 2 * negLogDerivZeta (s - 1) / (s - 1) - 1 / (Gamma s * (s - 2))
/-- The explicit unrestricted binary continuation formula, `phi2Main + Hphi2`. -/
def Phi2c (s : ℂ) : ℂ := phi2Main s + Hphi2 s
/-- The Gamma weight of a zeta zero, its multiplicity times `Γ(ρ)`. -/
def zeroCoef (ρ : ℂ) : ℂ := (zetaMult ρ : ℂ) * Gamma ρ
/-- Ordered pairs of nontrivial zeta zeros summing to `1 + iτ`. A diagonal pair is allowed. -/
def pairIdx (τ : ℝ) : Type := {p : NontrivialZeros × NontrivialZeros // (p.1 : ℂ) + p.2 = 1 + τ * I}
/-- The totalized sum of products of Gamma weights over ordered strip-zero pairs summing
to `1 + iτ`. Each zero is indexed once, its multiplicity is in the weight, and diagonal pairs
are allowed. Proposition 4.2 gives the normal-limit interpretation under RH, Z2 and Z3 for `r ≥ 2`. -/
def pairAtom (τ : ℝ) : ℂ := ∑' p : pairIdx τ, zeroCoef p.1.1 * zeroCoef p.1.2
end Phi2Proof
namespace PhiRProof
section
open Phi2Proof
/-- The quadratic heat coefficient `r(r − 1)/2`, equal to the binomial coefficient for `r ≥ 2`. -/
def cC (r : ℕ) : ℝ := (r : ℝ) * ((r : ℝ) - 1) / 2
/-- The signed linear heat coefficient `−r(r − 2)` in the unrestricted reduction. -/
def cB (r : ℕ) : ℝ := -((r : ℝ) * ((r : ℝ) - 2))
/-- The constant heat coefficient `(r − 1)(r − 2)/2` in the unrestricted reduction. -/
def cA (r : ℕ) : ℝ := ((r : ℝ) - 1) * ((r : ℝ) - 2) / 2
/-- `Q_r(t) = FL^r - C(r,2) t^{-(r-2)} FL² - B_r t^{-(r-1)} FL - A_r t^{-r}` (Sol's eq. (10)). Meaningful for `t > 0` and `r ≥ 2` (natural-number exponents `r - 2`, `r - 1`). -/
def QR (r : ℕ) (t : ℝ) : ℝ :=
  FL t ^ r - cC r * FL t ^ 2 / t ^ (r - 2) - cB r * FL t / t ^ (r - 1) - cA r / t ^ r
/-- The Mellin integral of the unrestricted power remainder `QR r` over `0 < t ≤ 1`. -/
def JR (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, (QR r t : ℂ) * (t : ℂ) ^ (s - 1)
/-- The Mellin integral of the unrestricted heat power `FL^r` over `t > 1`. -/
def ER (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ r : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
/-- The unrestricted Mellin remainder `JR + ER` minus the shifted quadratic and linear heat tails weighted by `cC` and `cB`. -/
def KR (r : ℕ) (s : ℂ) : ℂ :=
  JR r s + ER r s - (cC r : ℂ) * E2L (s - r + 2) - (cB r : ℂ) * e1L (s - r + 1)
/-- The unrestricted binary multiplier `cC r · Γ(s − r + 2)/Γ(s)`. -/
def phiRCoef (r : ℕ) (s : ℂ) : ℂ := (cC r : ℂ) * Gamma (s - r + 2) * (Gamma s)⁻¹
/-- The remaining terms of the unrestricted continuation, divided by `Γ(s)`: the shifted
logarithmic derivative weighted by `cB`, the rational term weighted by `cA`, and the Mellin remainder `KR`. -/
def phiRRest (r : ℕ) (s : ℂ) : ℂ :=
  ((cB r : ℂ) * Gamma (s - r + 1) * negLogDerivZeta (s - r + 1) + (cA r : ℂ) / (s - r) + KR r s) *
    (Gamma s)⁻¹
/-- The totalized formula `phiRCoef r s * Phi2c (s − r + 2) + phiRRest r s`.
For `r ≥ 2` it agrees pointwise with `PhiR r` on `Re s > r`. -/
def PhiRc (r : ℕ) (s : ℂ) : ℂ := phiRCoef r s * Phi2c (s - r + 2) + phiRRest r s
end
end PhiRProof
namespace Paper2
/-- The count of nontrivial zeta zeros with `0 < Im ρ ≤ t`, as a real number.
The finite sum weights each distinct zero by its multiplicity. -/
def Nzero (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ 0 < ρ.im ∧ ρ.im ≤ t}, (zetaMult ρ : ℝ)
/-- (Z2), Riemann–von Mangoldt: `N(t) = (t/2π) log(t/2π) - t/2π + O(log t)` as `t → ∞`, and `N(t+1) - N(t) ≤ C₁ log(t+3)` for all `t ≥ 0`. (The paper's further consequences, "hence ...", are derived from these two.) -/
def Z2 : Prop :=
  (∃ C : ℝ, ∀ᶠ t in atTop,
      |Nzero t - (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi))| ≤
        C * Real.log t) ∧
    ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)
/-- (Z3), a uniform pointwise bound on the error in approximating `ζ′/ζ(z)` by the finite sum of
`m(ρ)/(z − ρ)` over nontrivial zeros with `|Im ρ − Im z| ≤ 1`. The error is at most
`C log |Im z|` on `−1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`, at points where `ζ(z) ≠ 0`. -/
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
/-- The main term of `Φ_r`, with `ψ = -ζ'/ζ` and `z = s - r + 1`. -/
def phiRMain (r : ℕ) (s : ℂ) : ℂ :=
  ((r : ℂ) * Gamma (s - r + 1) * negLogDerivZeta (s - r + 1) -
    ((r : ℂ) - 1) / (s - r)) / Gamma s
end PhiRProof
namespace ResidueClass
/-- The von Mangoldt weight on the class `1 mod q`, with zero weight outside that class. -/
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
/-- The distinct zeros of the primitive L-function inducing `χ` in `0 < Re ρ < 1`. -/
def primitiveZeros (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ | primitiveL χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The analytic order of the inducing L-function at `ρ` as a natural number. In the open critical strip it is the zero multiplicity, with value zero at regular nonzeros. -/
def primitiveMult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (primitiveL χ) ρ
/-- Ordinary GRH at modulus `q`. Every zero in the open critical strip of the primitive L-function inducing any character modulo `q` lies on the critical line. The principal character contributes the Riemann zeta function. -/
def GRH (q : ℕ) [modulus_nonzero : NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, ∀ ρ ∈ primitiveZeros χ, ρ.re = 1 / 2
/-- The primitive local log-derivative estimate in §2.5. At fixed nonzero `q`, common constants
`C ≥ 0` and `T₀ ≥ 2` work for every nonprincipal character. For `0 < Re z ≤ 2`, `|Im z| ≥ T₀`
and `primitiveL χ z ≠ 0`, the error from the finite sum of `mχ(ρ)/(z − ρ)` over strip zeros within
one unit of `Im z` is at most `C log (2 + |Im z|)`. Section 5 and Appendix A describe the Lean
derivations under GRH and under finite exceptions. The principal case uses `Paper2.Z3`. -/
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
/-- The sum of primitive analytic orders at `s`, counting the inducing function once for each character modulo `q`. -/
def totalMult (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℕ :=
  ∑ χ : DirichletCharacter ℂ q, primitiveMult χ s
/-- The critical-line point `1/2 + it` at ordinate `t`. -/
def criticalPoint (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
/-- The total primitive multiplicity at the critical-line point of ordinate `t`, summed over characters modulo `q`. -/
def ordinateWeight (q : ℕ) [modulus_nonzero : NeZero q] (t : ℝ) : ℕ :=
  totalMult q (criticalPoint t)
/-- The set of distinct real ordinates with positive total primitive multiplicity on the critical line. -/
def Ordinates (q : ℕ) [modulus_nonzero : NeZero q] : Set ℝ := {t | 0 < ordinateWeight q t}
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The principal heat coefficient `1/φ(q)`, as a complex number. -/
def principalWeight (q : ℕ) : ℂ := (q.totient : ℂ)⁻¹
/-- The critical-line multiplicity times `Γ(1/2 + it)/φ(q)`. The explicit formula subtracts the resulting zero sum. -/
def gammaWeight (q : ℕ) [modulus_nonzero : NeZero q] (t : ℝ) : ℂ :=
  principalWeight q * (ordinateWeight q t : ℂ) * Gamma (criticalPoint t)
/-- The totalized sum of `gammaWeight q t · x^(−1/2−it)` over the distinct critical-line ordinates. -/
def zeroTerm (q : ℕ) [modulus_nonzero : NeZero q] (x : ℝ) : ℂ :=
  ∑' t : Ordinates q, gammaWeight q t * (x : ℂ) ^ (-criticalPoint t)
/-- An ordered pair of critical-line ordinates, with diagonal pairs allowed. -/
abbrev OrdinatePair (q : ℕ) [modulus_nonzero : NeZero q] := Ordinates q × Ordinates q
/-- The product of the two Gamma weights of an ordered ordinate pair. -/
def pairWeight (q : ℕ) [modulus_nonzero : NeZero q] (p : OrdinatePair q) : ℂ :=
  gammaWeight q p.1 * gammaWeight q p.2
/-- The sum of the two critical-line points, `1 + i(t₁ + t₂)`. -/
def pairPoint (q : ℕ) [modulus_nonzero : NeZero q] (p : OrdinatePair q) : ℂ :=
  criticalPoint p.1 + criticalPoint p.2
/-- For nonzero `q` and any complex `s`, the totalized sum of
`pairWeight q p / (s − pairPoint q p)` over ordered ordinate pairs.
Proposition 3.3 gives holomorphy on `Re s > 1` under GRH at `q`. -/
def cauchySquare (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  ∑' p : OrdinatePair q, pairWeight q p / (s - pairPoint q p)
end
section
variable (q : ℕ)
/-- The class-one heat sum of `mangoldtOne q n · exp(−nx)` over natural numbers. -/
def smoothed (x : ℝ) : ℝ :=
  ∑' n : ℕ, mangoldtOne q n * Real.exp (-((n : ℝ) * x))
end
section
variable (q : ℕ) [modulus_nonzero : NeZero q]
/-- The inverse Mellin integrand `x^(−z) Γ(z) D(q,z)`. -/
def inverseKernel (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ (-z) * (Gamma z * D q z)
/-- Completing the Mellin transform of the linear term gives this correction. The rational term subtracts one copy of the squared principal contribution. -/
def W (s : ℂ) : ℂ :=
  2 * principalWeight q * (Gamma (s - 1) * D q (s - 1)) - principalWeight q ^ 2 / (s - 2)
end
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The class-one heat sum with its principal term `1/(φ(q)x)` subtracted. -/
def smoothedResidual (q : ℕ) (x : ℝ) : ℂ :=
  (smoothed q x : ℂ) - principalWeight q / (x : ℂ)
/-- The Mellin integral of the `k`th power of the class-one heat sum over `x > 1`. -/
def tailMellin (q k : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (smoothed q x : ℂ)^k * (x : ℂ) ^ (s - 1)
/-- The difference of squares of the residual class-one heat sum and its critical-line zero term. -/
def smallRemainder (q : ℕ) [modulus_nonzero : NeZero q] (x : ℝ) : ℂ :=
  smoothedResidual q x ^ 2 - zeroTerm q x ^ 2
/-- The tail of the binary Mellin transform minus the continued linear tail, plus the small-x square remainder. -/
def holomorphicCorrection (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, smallRemainder q x * (x : ℂ) ^ (s - 1)) +
    tailMellin q 2 s - 2 * principalWeight q * tailMellin q 1 (s - 1)
/-- The explicit binary class-one continuation formula, `(W + cauchySquare + holomorphicCorrection)/Γ(s)`. -/
def phi2Continuation (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (W q s + cauchySquare q s + holomorphicCorrection q s)
/-- The set of ordered ordinate pairs whose ordinates sum to `τ`, including a diagonal pair when present. -/
def pairFibre (q : ℕ) [modulus_nonzero : NeZero q] (τ : ℝ) : Set (OrdinatePair q) :=
  {p | (p.1 : ℝ) + (p.2 : ℝ) = τ}
/-- For nonzero `q`, the totalized sum of `pairWeight q p` over ordered pairs of ordinates
summing to `τ`. Under GRH at `q` and Z3, Lemma 3.4 identifies it with the limit of
`η(C_q + H_q)(1 + iτ + η)` as `η ↓ 0`, where `C_q` is `cauchySquare q` and `H_q` is
`holomorphicCorrection q`. -/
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
/-- The upward vertical integral normalized by multiplication by `1/(2πi)`. -/
abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ
end
namespace ResidueClass
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- All distinct off-line strip zeros of the inducing family, including real zeros and the zeros of zeta from the principal character. -/
def OffLineZeros (q : ℕ) [modulus_nonzero : NeZero q] : Set ℂ :=
  {ρ | (∃ χ : DirichletCharacter ℂ q, ρ ∈ primitiveZeros χ) ∧ ρ.re ≠ 1 / 2}
/-- The normalized vertical integral of the inverse Mellin kernel on `Re z = δ`.
The Bochner integral is totalized, with value zero when the integrand is nonintegrable. -/
def lineRemainder (q : ℕ) [modulus_nonzero : NeZero q] (δ x : ℝ) : ℂ :=
  VerticalIntegral' (inverseKernel q x) δ
end
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
/-- The factor `1 − χ*(p) p^(−s)` for the primitive character `χ*` inducing `χ`. -/
def eulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)
end
end ResidueClass
/-- The vertical line `Re s = a`. -/
def lineAt (a : ℝ) : Set ℂ := {s | s.re = a}
namespace ResidueClass
section
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The principal class-one heat term `1/(φ(q)x)`. -/
def principalTerm (q : ℕ) (x : ℝ) : ℂ := principalWeight q / (x : ℂ)
/-- The terms in the `r`th heat power with at least three factors of the residual heat sum. -/
def higherTail (q r : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Ico 3 (r + 1), (r.choose j : ℂ) *
    principalTerm q x ^ (r - j) * smoothedResidual q x ^ j
/-- The coefficient of the shifted binary Mellin term, `choose(r,2)/φ(q)^(r−2)` for `r ≥ 2`. -/
def binaryFactor (q r : ℕ) : ℂ := (r.choose 2 : ℂ) * principalWeight q ^ (r - 2)
/-- The coefficient of the shifted linear Mellin term, `(r − 2 choose(r,2))/φ(q)^(r−1)` for `r ≥ 2`. -/
def linearFactor (q r : ℕ) : ℂ := ((r : ℂ) - 2 * (r.choose 2 : ℂ)) * principalWeight q ^ (r - 1)
/-- The coefficient of the rational term `1/(s − r)`, `(1 − r + choose(r,2))/φ(q)^r`. It vanishes at `r = 2`. -/
def constantFactor (q r : ℕ) : ℂ := (1 - (r : ℂ) + (r.choose 2 : ℂ)) * principalWeight q ^ r
/-- The Mellin integral of `higherTail q r` over `0 < x ≤ 1`, plus
`E_r(s) − b_r E_2(s − r + 2) − ℓ_r E_1(s − r + 1)`, where `E_k = tailMellin q k`,
`b_r = binaryFactor q r` and `ℓ_r = linearFactor q r`. -/
def higherRemainder (q r : ℕ) (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, higherTail q r x * (x : ℂ) ^ (s - 1)) +
    tailMellin q r s - binaryFactor q r * tailMellin q 2 (s - r + 2) -
      linearFactor q r * tailMellin q 1 (s - r + 1)
/-- The binomial coefficient times the principal weight to power r − 2, with the shifted Gamma ratio. -/
def higherCoefficient (q r : ℕ) (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (binaryFactor q r * Gamma (s - r + 2))
/-- The shifted linear term, rational term and higher Mellin remainder, divided by `Γ(s)`. -/
def higherCorrection (q r : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (linearFactor q r * (Gamma (s - r + 1) * D q (s - r + 1)) +
    constantFactor q r / (s - r) + higherRemainder q r s)
/-- The shifted binary continuation and the meromorphic correction for the higher series. -/
def phiRContinuation (q r : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℂ :=
  higherCorrection q r s + higherCoefficient q r s * phi2Continuation q (s - r + 2)
/-- The heat-tail correction to the subtracted main term, formed from the `r`th tail and the shifted binary and linear tails. -/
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
/-- The totalized real sum of `π m(ρ)^2 / cosh(π Im ρ)` over distinct nontrivial zeta zeros.
This is the expression used for the ordinate-zero mass in the compared Proposition 4.4 formula. -/
def muZero : ℝ :=
  ∑' ρ : NontrivialZeros,
    Real.pi * (zetaMult (ρ : ℂ) : ℝ) ^ 2 / Real.cosh (Real.pi * (ρ : ℂ).im)
/-- The real weight `π m(ρ)^2/cosh(π Im ρ)` used in the unrestricted ordinate-zero mass. -/
def zeroWeight (ρ : ℂ) : ℝ :=
  Real.pi * (zetaMult ρ : ℝ) ^ 2 / Real.cosh (Real.pi * ρ.im)
end
/-- The integer numerators of the four lower endpoints in the low-zero certificate, in increasing order. -/
def start : Fin 4 → ℕ :=
  ![14134725141734693790457251983562, 21022039638771554992628479593896,
    25010857580145688763213790992562, 30424876125859513210311897530584]
/-- The lower endpoint of the `i`th open low-zero interval, `start i / 10^30`. -/
def lo (i : Fin 4) : ℝ := (start i : ℝ) / ↑(10 ^ 30 : ℕ)
/-- The upper endpoint of the `i`th open low-zero interval, `(start i + 1) / 10^30`. -/
def hi (i : Fin 4) : ℝ := (↑(start i + 1) : ℝ) / ↑(10 ^ 30 : ℕ)
/-- Four distinct simple critical-line zeros in the specified rational intervals exhaust the positive-ordinate nontrivial zeros up to and including height 32. -/
def ReleaseLowZeros : Prop :=
  ∃ ρ : Fin 4 → ℂ, Function.Injective ρ ∧
    (∀ i, (ρ i).im ∈ Ioo (lo i) (hi i) ∧ (ρ i).re = 1 / 2 ∧ zetaMult (ρ i) = 1) ∧
    {z : ℂ | z ∈ NontrivialZeros ∧ z.im ∈ Ioc 0 32} = Set.range ρ
section
open Paper2
/-- The integer `N` used in the conditional enclosure `N < r_* < N + 1` in Proposition 4.4. -/
def gapN : ℕ := 5639249912025015212
end
end PhiRProof
namespace ResidueClass
/-- The heat contribution of the positive powers of two, each with von Mangoldt weight `log 2`. -/
def deletedTwoHeat (x : ℝ) : ℝ :=
  Real.log 2 * ∑' k : ℕ, Real.exp (-((2 : ℝ) ^ (k + 1) * x))
section
open Phi2Proof (FL)
local notation "f₂" => smoothed 2
/-- The real expression `F(x)^r − F₂(x)^r − r(x⁻¹)^(r−1) P(x)`, where `F = FL`,
`F₂ = smoothed 2` and `P = deletedTwoHeat`. The exponent `r − 1` is natural-number subtraction. -/
def twoHeatRemainder (r : ℕ) (x : ℝ) : ℝ :=
  FL x ^ r - f₂ x ^ r - (r : ℝ) * x⁻¹ ^ (r - 1) * deletedTwoHeat x
/-- The complex-valued version of the real heat difference `twoHeatRemainder r`. -/
def twoHeatRemainderC (r : ℕ) (x : ℝ) : ℂ := twoHeatRemainder r x
/-- The modulus-two correction from the term linear in the deleted heat,
`r log(2) Γ(z) 2^(−z)/(Γ(s)(1 − 2^(−z)))` with `z = s − r + 1`. -/
def twoEulerCorrection (r : ℕ) (s : ℂ) : ℂ :=
  let z := s - r + 1
  (r : ℂ) * (Real.log 2 : ℂ) * Gamma z * (2 : ℂ) ^ (-z) /
    (Gamma s * (1 - (2 : ℂ) ^ (-z)))
/-- The Mellin transform `mellin (twoHeatRemainderC r) s` divided by `Γ(s)`. Under RH and
`r ≥ 2`, the modulus-two extension theorem supplies an analytic `H` on `Re s > r − 3/2` agreeing
with `PhiRc − phiRTwoContinuation − twoEulerCorrection` on `Re s > r − 1`. -/
def twoHolomorphicRemainder (r : ℕ) (s : ℂ) : ℂ :=
  mellin (twoHeatRemainderC r) s / Gamma s
end
/-- The Euler correction plus the Mellin remainder subtracted from the unrestricted continuation at modulus two. -/
def twoDifference (r : ℕ) (s : ℂ) : ℂ :=
  twoEulerCorrection r s + twoHolomorphicRemainder r s
/-- The explicit modulus-two formula `PhiRc r s − twoEulerCorrection r s − twoHolomorphicRemainder r s`.
Under RH and `r ≥ 2`, the difference `PhiRc r − phiRTwoContinuation r − twoEulerCorrection r`
agrees on `Re s > r − 1` with an analytic function on `Re s > r − 3/2`. -/
def phiRTwoContinuation (r : ℕ) (s : ℂ) : ℂ :=
  PhiRProof.PhiRc r s - twoDifference r s
end ResidueClass
namespace PhaseCone
open Phi2HInf
/-- Theorem 2.1 (polynomial bins). Assume Stirling on strips. Fix real `B, Y, K, a, δ, A` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0`, `A ≥ 0` and `0 ≤ δ < π(1 − B)`. There is `U ≥ Y + 1`, depending only on the fixed parameters. For every real `τ`
with `|τ| ≤ Y`, consider an indexed family of real `bᵢ, cᵢ, uᵢ` and complex `dᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The heights attain a minimum `uᵢ₀ ≥ U`
with `|dᵢ₀| ≥ a`. There is a common unit complex number `ω` and each coefficient is `ω |dᵢ| exp(iφᵢ)` for some real `φᵢ` with `|φᵢ| ≤ δ`. Every bin `v ≤ uᵢ < v + 1` is finite
for real `v`, and for `v ≥ 0` its coefficient mass is at most `K(v + Y + 4)^A`. Each such Gamma-weighted sum converges absolutely and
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
/-- Corollary 2.2 (squared-logarithm bins). Assume Stirling on strips. Fix real `B, Y, K, a, δ` with `1/2 ≤ B < 1`, `Y > 0`, `a > 0` and `0 ≤ δ < π(1 − B)`. There is `U ≥ Y + 1`, depending only on the fixed parameters. For every real `τ`
with `|τ| ≤ Y`, consider an indexed family of real `bᵢ, cᵢ, uᵢ` and complex `dᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The heights attain a minimum `uᵢ₀ ≥ U`
with `|dᵢ₀| ≥ a`. There is a common unit complex number `ω` and each coefficient is `ω |dᵢ| exp(iφᵢ)` for some real `φᵢ` with `|φᵢ| ≤ δ`. Every bin `v ≤ uᵢ < v + 1` is finite
for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. Each such Gamma-weighted sum converges absolutely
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
end PhaseCone
namespace Phi2HInf
/-- Lemma 2.3 (integer weights). Assume Stirling on strips. Fix real `B, Y, K` with `1/2 ≤ B < 1` and `Y > 0`. There is `U ≥ Y + 1`, depending only on the fixed parameters. For every real `τ` with `|τ| ≤ Y`, consider an indexed family of
real `bᵢ, cᵢ, uᵢ` with `bᵢ, cᵢ ∈ [1 − B, B]` and constant sum `bᵢ + cᵢ`. The coefficients `qᵢ` are nonnegative integers and the heights attain a minimum `uᵢ₀ ≥ U` with `qᵢ₀ ≥
1`. Every bin `v ≤ uᵢ < v + 1` is finite for real `v`, and for `v ≥ 0` its coefficient mass is at most `K log²(v + Y + 4)`. Each such Gamma-weighted sum converges absolutely and is nonzero. -/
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
end Phi2HInf
namespace PhiRProof
/-- The unrestricted von Mangoldt Dirichlet series over ordered `r`-tuples,
including zero entries with zero weight. Its initial half-plane is `Re s > r`. -/
def PhiR (r : ℕ) (s : ℂ) : ℂ :=
  ∑' k : Fin r → ℕ, (∏ i, ((ArithmeticFunction.vonMangoldt (k i) : ℝ) : ℂ)) *
    (((∑ i, k i : ℕ) : ℂ)) ^ (-s)
/-- §4.2, initial-half-plane agreement. For `r ≥ 2`, the unrestricted series `PhiR r`
equals `PhiRc r` at each point of `Re s > r`. This is the formula used in Proposition 4.2,
Corollary 4.3 and Proposition 4.4. -/
theorem PhiR_eq_PhiRc {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : (r : ℝ) < s.re) : PhiR r s = PhiRc r s := by
  exact GoldbachBoundaries.PhiRProof.PhiR_eq_PhiRc hr hs
/-- Proposition 4.4, low-zero certification. Unconditionally, the four specified positive zero intervals each contain exactly one simple critical-line zero and exhaust the positive nontrivial ordinates through height 32. -/
theorem releaseLowZeros_proved : ReleaseLowZeros := by
  exact @GoldbachBoundaries.PhiRProof.releaseLowZeros_proved
section
open Paper2
/-- Proposition 4.4, Hadamard zero-sum input. Under RH, the multiplicity-weighted sum of 1/(1/4 + γ²) over nontrivial zeros converges and equals 2 + Euler's constant − log(4π). -/
theorem d0_identity (hRH : RiemannHypothesis) :
    Summable (fun ρ : NontrivialZeros => (zetaMult (ρ : ℂ) : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) ∧
    (∑' ρ : NontrivialZeros, (zetaMult (ρ : ℂ) : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  exact @GoldbachBoundaries.PhiRProof.d0_identity hRH
/-- Proposition 4.4, RH tail bound. Under RH, weights `π m(ρ)^2/cosh(π Im ρ)` at absolute ordinate > 32 are summable and their sum is less than 4.1 × 10⁻³⁹. -/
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
/-- Proposition 4.2, holomorphy and normal limit. Under RH, Z2, Z3 and `r ≥ 2`, the actual Lean
difference `PhiRc r − phiRMain r` is analytic at every point with `Re s > r − 1`.
For every real `τ`, `η` times this difference at `r − 1 + iτ + η` tends to
`choose(r, 2) * pairAtom τ / Γ(r − 1 + iτ)` as `η ↓ 0`. -/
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
/-- Proposition 4.4, unsubtracted limit formula. Assume RH, Z2, Z3 and r ≥ 2. The η-weighted unsubtracted right normal limit at r − 1 is the stated zero-mass term minus the real logarithmic term, divided by (r − 2)!. -/
theorem phiR_real_limit (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ => (η : ℂ) * PhiRc r ((r : ℂ) - 1 + η)) (𝓝[>] 0)
      (𝓝 ((((r.choose 2 : ℝ) * muZero - (r : ℝ) * Real.log (2 * Real.pi)) /
        ((r - 2).factorial : ℝ) : ℝ) : ℂ)) := by
  exact @GoldbachBoundaries.PhiRProof.phiR_real_limit hRH hZ2 hZ3 r hr
end
end PhiRProof
namespace ResidueClass
section
open Paper2 (Z2 Z3 ZLittlewood)
/-- Section 3.5, the case q = 2, reduction of zero hypotheses. GRH at modulus two is equivalent to RH without further hypotheses. -/
theorem grh_two_iff_riemannHypothesis : GRH 2 ↔ RiemannHypothesis := by
  exact @GoldbachBoundaries.ResidueClass.grh_two_iff_riemannHypothesis
/-- Section 3.5, the case q = 2, holomorphic extension. Under RH and r ≥ 2, the continued-series difference after subtracting the Euler correction on Re s > r − 1 extends holomorphically to Re s > r − 3/2. -/
theorem phiRc_sub_phiRTwoContinuation_extends (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (halfPlane ((r : ℝ) - 3 / 2)) ∧
      EqOn H (fun s ↦ PhiRProof.PhiRc r s - phiRTwoContinuation r s - twoEulerCorrection r s)
        (halfPlane ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.phiRc_sub_phiRTwoContinuation_extends hRH r hr
/-- Section 3.5, the case q = 2, continuation and universal boundary. Under RH, Z2, Z3, Littlewood's gap estimate and r ≥ 2, the explicit odd-series continuation is meromorphic on Re s > r − 1 and agrees pointwise on Re s > r.
Every function meromorphic on `Re s > r − 1` that agrees codiscretely with the defining series
on `Re s > r` has natural boundary `Re s = r − 1`. -/
theorem phiR_two_natural_boundary_of_unrestricted (hRH : RiemannHypothesis) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood) {r : ℕ} (hr : 2 ≤ r) :
    (MeromorphicOn (phiRTwoContinuation r) (halfPlane ((r : ℝ) - 1)) ∧
      EqOn (phiRTwoContinuation r) (PhiR 2 r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR 2 r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_two_natural_boundary_of_unrestricted hRH hZ2 hZ3 hL r hr
end
section
variable (q : ℕ) [modulus_nonzero : NeZero q]
/-- Lemma 3.1, Dirichlet series identity. For every nonzero natural modulus `q` and complex
`s` with `Re s > 1`, `D(q,s) = ∑_{n≥1} Λ(n) 𝟙_{n≡1 mod q} n^(−s)`. -/
theorem D_eq_lSeries {s : ℂ} (hs : 1 < s.re) :
    D q s = LSeries (fun n ↦ (mangoldtOne q n : ℂ)) s := by
  exact GoldbachBoundaries.ResidueClass.D_eq_lSeries q hs
/-- Proposition 3.3, meromorphic correction. For nonzero q, W is meromorphic on ℂ. -/
theorem meromorphic_W : Meromorphic (W q) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphic_W q inferInstance
end
/-- Section 5 and Appendix A, primitive local expansion under GRH. For nonzero q and GRH at q, the local expansion holds for the nonprincipal inducing primitive L-functions. -/
theorem logDerivPrimitiveLocal_of_GRH {q : ℕ} [modulus_nonzero : NeZero q] (hGRH : GRH q) :
    LogDerivPrimitiveLocal q := by
  exact @GoldbachBoundaries.ResidueClass.logDerivPrimitiveLocal_of_GRH q inferInstance hGRH
/-- Section 5 and Appendix A, primitive local expansion under finite exceptions. For nonzero q, finiteness of the distinct off-line strip zeros of the inducing family implies the local expansion for the nonprincipal inducing primitive L-functions. -/
theorem logDerivPrimitiveLocal_of_finite_exceptions {q : ℕ} [modulus_nonzero : NeZero q]
    (hE : (OffLineZeros q).Finite) : LogDerivPrimitiveLocal q := by
  exact @GoldbachBoundaries.ResidueClass.logDerivPrimitiveLocal_of_finite_exceptions q inferInstance hE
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
/-- Lemma 3.1, zero-free region input. For every character `χ` modulo nonzero `q` and every
complex `s` with `Re s ≥ 1`, `primitiveL χ s ≠ 0`.
At `s = 1` for the principal character this concerns Mathlib’s assigned value at the zeta pole. -/
theorem primitiveL_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    primitiveL χ s ≠ 0 := by
  exact GoldbachBoundaries.ResidueClass.primitiveL_ne_zero_of_one_le_re χ hs
/-- Lemma 3.2, weight summability. Under nonzero q and GRH at q, the absolute Gamma-weighted coefficients on the critical line are summable. -/
theorem summable_norm_gammaWeight (hGRH : GRH q) :
    Summable (fun t : Ordinates q ↦ ‖gammaWeight q t‖) := by
  exact @GoldbachBoundaries.ResidueClass.summable_norm_gammaWeight q inferInstance hGRH
/-- Lemma 3.5, density with exclusions. Under nonzero `q`, GRH at `q`, Littlewood's gap estimate
and strip Stirling, for any real `y`, `ε > 0` and arbitrary finite set `E ⊆ ℝ`, there is a
real `τ` with `τ ≠ y`, `|τ − y| < ε`, `τ ∉ E` and `pairResidue q τ ≠ 0`. -/
theorem exists_nearby_pairResidue_ne_zero (hGRH : GRH q) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) (y : ℝ) {ε : ℝ} (hε : 0 < ε) {E : Set ℝ} (hE : E.Finite) :
    ∃ τ : ℝ, τ ≠ y ∧ |τ - y| < ε ∧ τ ∉ E ∧ pairResidue q τ ≠ 0 := by
  exact @GoldbachBoundaries.ResidueClass.exists_nearby_pairResidue_ne_zero q inferInstance hGRH hGap hStir y ε hε E hE
/-- Lemma 3.2, vertical remainder bound. For nonzero q and any real δ, the vertical remainder is bounded in norm by C x^(−δ) for a nonnegative C and all x > 0.
For arbitrary real δ, this bounds the totalized Bochner integral, which is zero when the integrand is not integrable. -/
theorem norm_lineRemainder_le (q : ℕ) [modulus_nonzero : NeZero q] (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, ‖lineRemainder q δ x‖ ≤ C * x ^ (-δ) := by
  exact @GoldbachBoundaries.ResidueClass.norm_lineRemainder_le q inferInstance δ
/-- Lemma 3.5, pole exclusions in the boundary proof. For nonzero q and real a,b, only finitely many t ∈ [a,b] give a pole of W at 1 + it. -/
theorem finite_W_poles_line_Icc (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ meromorphicOrderAt (W q) (1 + t * I) < 0}.Finite := by
  exact @GoldbachBoundaries.ResidueClass.finite_W_poles_line_Icc q inferInstance a b
/-- Lemma 3.2, heat expansion. For nonzero q, GRH at q, Z3, 0 < δ < 1/2 and x > 0, the heat sum equals its principal term minus the critical zero sum plus the vertical remainder. -/
theorem smoothed_explicit_formula_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : 0 < x) :
    (smoothed q x : ℂ) =
      principalWeight q / (x : ℂ) - zeroTerm q x + lineRemainder q δ x := by
  exact @GoldbachBoundaries.ResidueClass.smoothed_explicit_formula_of_proved q inferInstance hGRH hZ3 δ x hδ hδ' hx
/-- Proposition 3.3, pair-sum holomorphy. For nonzero q under GRH at q, the ordered pair sum is holomorphic on Re s > 1. -/
theorem differentiableOn_cauchySquare (hGRH : GRH q) :
    DifferentiableOn ℂ (cauchySquare q) HH := by
  exact GoldbachBoundaries.ResidueClass.differentiableOn_cauchySquare hGRH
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
/-- Lemma 3.4, Gamma-multiplied normal limit. Under nonzero q, GRH at q and Z3, at every real τ the η-weighted right normal limit of the pair sum plus holomorphic correction at 1 + iτ is the pair atom. -/
theorem tendsto_radial_regularPart_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (cauchySquare q (1 + τ * I + η) + holomorphicCorrection q (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ)) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_regularPart_of_proved q inferInstance hGRH hZ3 τ
/-- Lemma 3.4, divided-by-Gamma normal limit. Under nonzero q, GRH at q and Z3, at every real τ the η-weighted right normal limit at 1 + iτ after subtracting W/Γ is the pair atom divided by Γ(1 + iτ). -/
theorem tendsto_radial_phi2Continuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phi2Continuation q (1 + τ * I + η) - W q (1 + τ * I + η) / Gamma (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (pairResidue q τ / Gamma (1 + τ * I))) := by
  exact @GoldbachBoundaries.ResidueClass.tendsto_radial_phi2Continuation_of_proved q inferInstance hGRH hZ3 τ
/-- Proposition 3.7, higher-fold decomposition. Under nonzero q, GRH at q, Z3, r ≥ 2 and Re s > r, Γ times the higher-fold series splits into the translated binary and linear terms, the rational term and higher remainder. -/
theorem Gamma_mul_PhiR_eq_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : (r : ℝ) < s.re) :
    Gamma s * PhiR q r s =
      binaryFactor q r * (Gamma (s - r + 2) * Phi2 q (s - r + 2)) +
      linearFactor q r * (Gamma (s - r + 1) * D q (s - r + 1)) +
      constantFactor q r / (s - r) + higherRemainder q r s := by
  exact @GoldbachBoundaries.ResidueClass.Gamma_mul_PhiR_eq_of_proved q inferInstance hGRH hZ3 r hr s hs
/-- Proposition 3.7, remainder holomorphy. For nonzero q under GRH at q and Z3, and for r ≥ 2, the Mellin remainder is holomorphic on Re s > r − 3/2. -/
theorem differentiableOn_higherRemainder_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3)
    {r : ℕ} (hr : 2 ≤ r) :
    DifferentiableOn ℂ (higherRemainder q r) (halfPlane ((r : ℝ) - 3 / 2)) := by
  exact GoldbachBoundaries.ResidueClass.differentiableOn_higherRemainder_of_proved hGRH hZ3 hr
/-- Proposition 3.7, multiplier holomorphy. For natural q and r, the multiplier is analytic at every s with Re s > r − 2. -/
theorem analyticAt_higherCoefficient {q r : ℕ} {s : ℂ} (hs : (r : ℝ) - 2 < s.re) :
    AnalyticAt ℂ (higherCoefficient q r) s := by
  exact GoldbachBoundaries.ResidueClass.analyticAt_higherCoefficient hs
/-- Proposition 3.7, multiplier nonvanishing. For nonzero q and r ≥ 2, the multiplier is nonzero at every s with Re s > r − 2. -/
theorem higherCoefficient_ne_zero {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : (r : ℝ) - 2 < s.re) :
    higherCoefficient q r s ≠ 0 := by
  exact GoldbachBoundaries.ResidueClass.higherCoefficient_ne_zero hr hs
/-- Proposition 3.7, higher-fold meromorphy. Under nonzero q, GRH at q, Z3 and r ≥ 2, the explicit continuation is meromorphic on Re s > r − 1. -/
theorem meromorphicOn_phiRContinuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    MeromorphicOn (phiRContinuation q r) (halfPlane ((r : ℝ) - 1)) := by
  exact @GoldbachBoundaries.ResidueClass.meromorphicOn_phiRContinuation_of_proved q inferInstance hGRH hZ3 r hr
/-- Proposition 3.7, higher-fold agreement. Under nonzero q, GRH at q, Z3 and r ≥ 2, the explicit continuation equals the series pointwise on Re s > r. -/
theorem eqOn_phiRContinuation_of_proved (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    EqOn (phiRContinuation q r) (PhiR q r) (halfPlane r) := by
  exact @GoldbachBoundaries.ResidueClass.eqOn_phiRContinuation_of_proved q inferInstance hGRH hZ3 r hr
/-- Theorem 4.1, positive regularized limit. Under nonzero q, q ≥ 2, GRH at q, Z3 and r ≥ 2, the η-weighted class-one right normal limit at r − 1 after main-term subtraction equals the stated φ(q)-normalized squared-weight sum and is positive. -/
theorem phiR_sub_main_real_limit_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (phiRContinuation q r ((r : ℂ) - 1 + η) - phiRMain q r ((r : ℂ) - 1 + η))) (𝓝[>] 0)
      (𝓝 (((r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
        ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 : ℝ) : ℂ)) ∧
    0 < (r.choose 2 : ℝ) / ((q.totient : ℝ) ^ r * ((r - 2).factorial : ℝ)) *
      ∑' t : Ordinates q, (ordinateWeight q t : ℝ) ^ 2 * ‖Gamma (criticalPoint t)‖ ^ 2 := by
  exact @GoldbachBoundaries.ResidueClass.phiR_sub_main_real_limit_of_proved q inferInstance hq hGRH hZ3 r hr
/-- Theorem 3.6, continuation and universal boundary. Under nonzero q, q ≥ 2, GRH at q, Z3, Littlewood's gap estimate and strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2.
Every function meromorphic on `Re s > 1` that agrees codiscretely with the defining series
on `Re s > 2` has natural boundary `Re s = 1`. -/
theorem phi2_natural_boundary_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary_of_proved q inferInstance hq hGRH hZ3 hGap hStir
/-- Theorem 3.8, continuation and universal boundary. Under nonzero q, q ≥ 2, GRH at q, Z3, Littlewood's gap estimate, strip Stirling and r ≥ 2, a meromorphic continuation to Re s > r − 1 agrees pointwise on Re s > r.
Every function meromorphic on `Re s > r − 1` that agrees codiscretely with the defining series
on `Re s > r` has natural boundary `Re s = r − 1`. -/
theorem phiR_natural_boundary_of_proved (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) {r : ℕ} (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧
      EqOn F (PhiR q r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR q r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact @GoldbachBoundaries.ResidueClass.phiR_natural_boundary_of_proved q inferInstance hq hGRH hZ3 hGap hStir r hr
/-- Theorem 3.9, binary case. Under nonzero q, q ≥ 2, finite off-line strip zeros, Z3, Littlewood's gap estimate and strip Stirling, a meromorphic continuation to Re s > 1 agrees pointwise on Re s > 2.
Every function meromorphic on `Re s > 1` that agrees codiscretely with the defining series
on `Re s > 2` has natural boundary `Re s = 1`. -/
theorem phi2_natural_boundary_finite_exceptions (hq : 2 ≤ q) (hE : (OffLineZeros q).Finite) (hZ3 : Paper2.Z3) (hGap : Paper2.ZLittlewood) (hStir : Phi2HInf.StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F (Phi2 q) (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 q →
      IsNaturalBoundary F HH lineOne) := by
  exact @GoldbachBoundaries.ResidueClass.phi2_natural_boundary_finite_exceptions q inferInstance hq hE hZ3 hGap hStir
/-- Theorem 3.9, continuation and universal boundary. Under nonzero q, q ≥ 2, finite off-line strip zeros, Z3, Littlewood's gap estimate, strip Stirling and r ≥ 2, a meromorphic continuation to Re s > r − 1 agrees pointwise on Re s > r.
Every function meromorphic on `Re s > r − 1` that agrees codiscretely with the defining series
on `Re s > r` has natural boundary `Re s = r − 1`. -/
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
/-- Lemma 3.2, local zero count. Under nonzero q and GRH at q, the critical-line multiplicity mass in every centered unit window is at most a constant times log(|V| + 4). -/
theorem exists_ordinate_window_mass_bound (hGRH : GRH q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ,
      (∑ᶠ (t) (_hm : t ∈ Ordinates q ∩ Icc (V - 1 / 2) (V + 1 / 2)), (ordinateWeight q t : ℝ)) ≤
        C * Real.log (|V| + 4) := by
  exact @GoldbachBoundaries.ResidueClass.exists_ordinate_window_mass_bound q inferInstance hGRH
end
end ResidueClass
end ClassOnePalomar
