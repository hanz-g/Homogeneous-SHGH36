module

public import SHGH36.TenVertex

@[expose] public section

/-! Residual nefness from the moving-point estimate and exact integer arithmetic.
No adjunction or enumeration of individual multiplicity vectors is required. -/

namespace SHGH36.TenCheck

open scoped Real

variable {b m k l A B : ℕ}

lemma below_cap {s : ℕ} (hs : (s:ℝ) < √(4*b+5:ℕ)*l) : s ≤ Check.sumCap b l := by
  have h : ((s:ℝ))^2 < (√(4*b+5:ℕ)*l)^2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr hs
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  have h' : s^2 < (4*b+5)*l^2 := by exact_mod_cast h
  rw [sq, sq, ← mul_assoc] at h'
  exact Nat.le_sqrt.mpr (by omega)

theorem exclude_ten (ht : Outer.Ten b m k) (hl : 0 < l)
    (hs : 2*(A:ℝ)+B < √(4*b+5:ℕ)*l)
    (hneg : (k:ℝ)*l < (2*(m:ℝ)+1)*A+(m+1)*B)
    (hp : spread b l A B ≤ (B:ℝ)/5) : False := by
  have hn : k*l < (2*m+1)*A+(m+1)*B := by exact_mod_cast hneg
  have hu := degree_lt ht hn hp
  have hs' := below_cap (b := b) (l := l) (s := 2*A+B) (by simpa using hs)
  have hcheck := vertex_sound (at_degree ht hl hu) hs' hn
  have hb : (0:ℝ) < b := by exact_mod_cast (checked ht).1
  have hv : 5*(b:ℝ)*l*l+b*B < 5*(A:ℝ)*A+b*(B:ℝ)*B := by exact_mod_cast hcheck
  have hdiv : (b:ℝ)*((A:ℝ)^2/b) = (A:ℝ)^2 := by field_simp
  unfold spread at hp
  linarith only [hv, hdiv, mul_le_mul_of_nonneg_left hp hb.le]

theorem nef (ht : Outer.Ten b m k) (hl : 0 < l) (a : Fin b → ℕ) (c : Fin 5 → ℕ)
    (hs : 2*(total a:ℝ)+total c < √(4*b+5:ℕ)*l) (hX : Outer.Xu l a c) :
    (2*(m:ℝ)+1)*total a+(m+1)*total c ≤ (k:ℝ)*l := by
  by_contra! hneg
  have hpos : 0 < total c := by
    by_contra! hh
    have hz : (total c:ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hh
    rw [hz] at hneg hs
    have h₂ : (2*(m:ℝ)+1)*√(4*b+5:ℕ) < 2*k := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith only [big ht, Nat.cast_nonneg (α := ℝ) m]
    linarith only [hneg, mul_lt_mul_of_pos_right h₂
      (show (0:ℝ) < l by exact_mod_cast hl),
      mul_lt_mul_of_pos_left hs (show 0 < 2*(m:ℝ)+1 by positivity)]
  exact exclude_ten ht hl hs hneg (Outer.spread_le_light_of_xu (checked ht).1 a c hX hpos)

end SHGH36.TenCheck
