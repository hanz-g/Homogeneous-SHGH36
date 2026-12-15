module

public import SHGH36.Outer
public import SHGH36.Bounds

@[expose] public section

/-!
Xu's moving-point estimate bounds the projected excess by the
average of the light multiplicities.
-/

namespace SHGH36.Outer

open scoped Real

/-- Moving one marked point at a time bounds the excess of the sum of
squares by each nonzero multiplicity. -/
def Xu {b e : ℕ} (l : ℕ) (a : Fin b → ℕ) (c : Fin e → ℕ) : Prop :=
  (∀ i, 0 < a i → squares a + squares c - (l:ℝ)^2 ≤ a i) ∧
  (∀ j, 0 < c j → squares a + squares c - (l:ℝ)^2 ≤ c j)

variable {b e l n m d : ℕ}

private lemma xu_sum {r : ℕ} (u : Fin r → ℕ) {E : ℝ}
    (h : ∀ i, 0 < u i → E ≤ u i) :
    (total u:ℝ)*E ≤ squares u := by
  unfold total squares
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos (u i) with hi | hi
  · simp [hi]
  rw [sq]
  exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)

/-- The light multiplicities alone bound the projected excess by their
average. Zero light multiplicities cause no problem as long as the total
is positive. -/
theorem spread_le_light_of_xu (hb : 0 < b) (a : Fin b → ℕ) (c : Fin 5 → ℕ)
    (hX : Xu l a c) (hc : 0 < total c) :
    spread b l (total a) (total c) ≤ (total c:ℝ)/5 := by
  have hA := cauchy hb a
  have hC : (total c:ℝ)^2/5 ≤ squares c := by simpa using cauchy (by decide : 0 < 5) c
  have hP : spread b l (total a) (total c) ≤ squares a + squares c - (l:ℝ)^2 := by
    unfold spread
    linarith only [hA, hC]
  have hc' : 1 ≤ (total c:ℝ) := by exact_mod_cast hc
  have h := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hc')
  apply le_of_mul_le_mul_left _ (show 0 < (total c:ℝ) by exact_mod_cast hc)
  unfold spread at *
  linarith only [h, hA, xu_sum c hX.2]

end SHGH36.Outer
