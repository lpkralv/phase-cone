module

public import GoldbachBoundaries.ResidueClass.Correction

/-! # Finiteness of the correction's boundary poles in bounded windows -/

public noncomputable section

open Complex Set

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

/-- Pole ordinates of the correction in a closed bounded interval form a finite set. -/
theorem finite_meromorphic_poles_line_Icc {F : ℂ → ℂ} (hF : Meromorphic F) (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ meromorphicOrderAt F (1 + t * I) < 0}.Finite := by
  let z (t : ℝ) : ℂ := 1 + (t : ℂ) * I
  have hz : Function.Injective z := fun x y h ↦ by simpa [z] using congrArg Complex.im h
  let S := z '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image (show Continuous z by dsimp [z]; fun_prop)
  have hW : MeromorphicOn F S := fun w _ ↦ hF w
  refine (((MeromorphicOn.divisor F S).finiteSupport hS).preimage hz.injOn).subset ?_
  intro t ht
  have ht' : z t ∈ S := ⟨t, ht.1, rfl⟩
  have hneg : meromorphicOrderAt F (z t) < 0 := ht.2
  change MeromorphicOn.divisor F S (z t) ≠ 0
  rw [MeromorphicOn.divisor_apply hW ht']
  cases h : meromorphicOrderAt F (z t) with
  | top => simp [h] at hneg
  | coe n =>
    rw [h] at hneg
    have hn : n < 0 := by exact_mod_cast hneg
    simpa [h] using hn.ne

theorem finite_W_poles_line_Icc (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ meromorphicOrderAt (W q) (1 + t * I) < 0}.Finite :=
  finite_meromorphic_poles_line_Icc (meromorphic_W q) a b

end GoldbachBoundaries.ResidueClass
