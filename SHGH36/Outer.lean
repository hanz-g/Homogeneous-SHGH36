module

public import SHGH36.Weights
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Numerical tests for the two outer jet maps in §§4–5. We use the adjacent
triangular-number inequalities directly, so the arguments apply to either
critical degree, including the case of a square jet matrix.
-/

namespace SHGH36.Outer

open scoped Real

variable {n b e d m l : ℕ}

/-- The remainder one is replaced by five to allow the conic configuration. -/
theorem decompose (hn : 36 ≤ n) :
    ∃ b e : ℕ, n = 4*b + e ∧ 8 ≤ b ∧ 9 ≤ b+e ∧ (e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5) := by
  by_cases h : n % 4 = 1
  · exact ⟨n/4-1, 5, by omega, by omega, by omega, by decide⟩
  · exact ⟨n/4, n%4, by omega, by omega, by omega, by omega⟩

private lemma sqrt_lower (hn : 36 ≤ n) : 6 ≤ √(n:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  norm_num
  exact_mod_cast hn

/-- Upper half of the critical window. -/
theorem critical_upper (hn : 36 ≤ n)
    (hd : (d:ℝ)*(d+1) ≤ (n:ℝ)*m*(m+1)) :
    (d:ℝ)+1/2 < √(n:ℝ)*((m:ℝ)+1/2) := by
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hd, show (36:ℝ) ≤ n by exact_mod_cast hn]

/-- The weighted volume test excludes the upper system. -/
theorem upper (hn : 36 ≤ n) (hbe : n = 4*b + e)
    (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hd : (d:ℝ)*(d+1) ≤ (n:ℝ)*m*(m+1)) :
    √(n:ℝ)*d < (n:ℝ)*m + 2*b := by
  have hx := sqrt_lower hn
  have h := mul_lt_mul_of_pos_left (critical_upper hn hd)
    (show 0 < √(n:ℝ) by linarith)
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at h
  have he' : (e:ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
  have hn' : (n:ℝ) = 4*b + e := by exact_mod_cast hbe
  linarith only [h, hx, hn', he']

/-- A rational bound on the loss in completing the square. The hypothesis on
`u` expresses the estimate `δ ≤ x/(8m+2) ≤ u` without any division by a
variable. -/
theorem critical_lower {x d m u : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hcrit : x^2*m*(m+1) < (d+2)*(d+3))
    (hu : 0 ≤ u) (hu' : u ≤ x/2) (h : x ≤ (8*m+2)*u) :
    m*x + (x/2+(1/2-u)) < d+3 := by
  by_contra! hb
  have hs : (d+5/2)^2 ≤ (x*m+x/2-u)^2 :=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr (by linarith)
  linarith only [hcrit, hs, mul_le_mul_of_nonneg_left h hx, mul_nonneg hu (sub_nonneg.mpr hu')]

private lemma volume (hbe : n = 4*b + e) :
    4*((b+e:ℕ):ℝ) = √(n:ℝ)^2 + 3*e := by
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  linarith only [show (n:ℝ) = 4*b+e by exact_mod_cast hbe]

/-- The baseline range includes all even point counts and all `n ≥ 225`. -/
theorem residual_of_three (hn : 36 ≤ n) (hx : √(n:ℝ) < 2*m) (hbe : n = 4*b + e)
    (hthree : 3*(e:ℝ) ≤ √(n:ℝ)) (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) :
    (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) < (d:ℝ)+3 := by
  have hx₀ := sqrt_lower hn
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)] at hd
  have h := critical_lower (u := 1/4) (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hd
    (by norm_num) (by linarith only [hx₀]) (by linarith only [hx])
  refine lt_of_le_of_lt (add_le_add_right ?_ _) h
  apply (Real.sqrt_le_left (by linarith only [hx₀])).mpr
  linarith only [volume hbe, hthree]

/-- The ordinary residual bound or one of the five exceptional point counts.
The three rational losses are `1/4` for `x ≥ 3e`, `1/20` for `8 ≤ x < 3e`,
and `1/40` for `x < 8`. -/
theorem residual (hn : 36 ≤ n) (hm : 43 ≤ m) (hx : √(n:ℝ) < 2*m)
    (hbe : n = 4*b + e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) :
    (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) < (d:ℝ)+3 ∨
    (e = 5 ∧ 8 ≤ b ∧ b ≤ 12 ∧ (m:ℝ)*√(n:ℝ) + (√(n:ℝ)/2+19/40) < (d:ℝ)+3) := by
  have hx₀ := sqrt_lower hn
  have hm' : (43:ℝ) ≤ m := by exact_mod_cast hm
  have he' : (e:ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
  have hq := volume hbe
  by_cases h₁ : 3*(e:ℝ) ≤ √(n:ℝ)
  · exact Or.inl (residual_of_three hn hx hbe h₁ hd)
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)] at hd
  have lower (u : ℝ) := critical_lower (u := u) (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hd
  by_cases h₂ : 8 ≤ √(n:ℝ)
  · left
    have h := lower (u := 1/20) (by norm_num) (by linarith only [hx₀])
      (by linarith only [h₁, he', hm'])
    refine lt_of_le_of_lt (add_le_add_right ?_ _) h
    apply (Real.sqrt_le_left (by linarith only [hx₀])).mpr
    linarith only [hq, he', h₂]
  have h := lower (u := 1/40) (by norm_num) (by linarith only [hx₀])
    (by linarith only [h₂, hm'])
  by_cases h₃ : e = 5 ∧ b ≤ 12
  · exact Or.inr ⟨h₃.1, by omega, h₃.2, by linarith only [h]⟩
  left
  refine lt_of_le_of_lt (add_le_add_right ?_ _) h
  apply (Real.sqrt_le_left (by linarith only [hx₀])).mpr
  by_cases h₄ : e = 5
  · have h₅ : (15:ℝ)/2 ≤ √(n:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [show (57:ℝ) ≤ n by exact_mod_cast (show 57 ≤ n by omega)]
    linarith only [hq, he', h₅]
  · have h₅ : (e:ℝ) ≤ 3 := by exact_mod_cast (show e ≤ 3 by omega)
    linarith only [hq, hx₀, h₅]

/-! ### Positive self-intersection -/

private lemma cross (hbe : n = 4*b+e) :
    (√(n:ℝ)*√((b+e:ℕ):ℝ))^2 = (2*(b:ℝ)+e)^2 + (b:ℝ)*e := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  subst n
  push_cast
  ring

private lemma square_difference (hbe : n = 4*b+e) (m : ℕ) :
    ((m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ))^2 -
      ((b:ℝ)*(2*m+1)^2 + e*((m:ℝ)+1)^2) =
    2*m*(√(n:ℝ)*√((b+e:ℕ):ℝ) - (2*b+e)) := by
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  subst n
  push_cast
  ring

/-- The positive coefficient of the line suffices, even if the two volume
rays coincide. -/
theorem big_of_strict_residual (hbe : n = 4*b+e)
    (hres : (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) < (d:ℝ)+3) :
    (b:ℝ)*(2*m+1)^2 + e*((m:ℝ)+1)^2 < ((d:ℝ)+3)^2 := by
  have h : 2*(b:ℝ)+e ≤ √(n:ℝ)*√((b+e:ℕ):ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [cross hbe]
    exact le_add_of_nonneg_right (by positivity)
  have hs := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hres
  linarith only [hs, square_difference hbe m, mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h)]

/-- In the supplement's bounded-order range the line coefficient may be
zero. Both groups are nonempty, so the two volume rays have positive pairing. -/
theorem big_of_residual (hb : 0 < b) (he : 0 < e) (hm : 0 < m) (hbe : n = 4*b+e)
    (hres : (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ (d:ℝ)+3) :
    (b:ℝ)*(2*m+1)^2 + e*((m:ℝ)+1)^2 < ((d:ℝ)+3)^2 := by
  have h : 2*(b:ℝ)+e < √(n:ℝ)*√((b+e:ℕ):ℝ) := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [cross hbe]
    exact lt_add_of_pos_right _ (by positivity)
  have hs := (sq_le_sq₀ (by positivity) (by positivity)).mpr hres
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  linarith only [hs, square_difference hbe m, mul_pos hm' (sub_pos.mpr h)]

theorem big_of_three (hn : 36 ≤ n) (hx : √(n:ℝ) < 2*m) (hbe : n = 4*b+e)
    (hthree : 3*(e:ℝ) ≤ √(n:ℝ)) (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) :
    (b:ℝ)*(2*m+1)^2 + e*((m:ℝ)+1)^2 < ((d:ℝ)+3)^2 :=
  big_of_strict_residual hbe (residual_of_three hn hx hbe hthree hd)

private lemma square_five {b x m : ℝ} (hx₂ : x^2 = 4*b+5)
    (hx : 6 ≤ x) (hb : b ≤ 12) (hm : 43 ≤ m) :
    b*(2*m+1)^2 + 5*(m+1)^2 < (m*x + (x/2+19/40))^2 := by
  have h : (m*x + (x/2+19/40))^2 - (b*(2*m+1)^2 + 5*(m+1)^2) =
      2*m*(19*x/40-5/2) + (x/2+19/40)^2 - (b+5) := by
    linear_combination (m^2+m) * hx₂
  linarith only [h, hb, hm, sq_nonneg (x/2+19/40),
    mul_nonneg (show 0 ≤ m by linarith only [hm]) (sub_nonneg.mpr hx)]

/-- The adjoint of the lower system has positive square. -/
theorem big (hn : 36 ≤ n) (hm : 43 ≤ m) (hx : √(n:ℝ) < 2*m)
    (hbe : n = 4*b+e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) :
    (b:ℝ)*(2*m+1)^2 + e*((m:ℝ)+1)^2 < ((d:ℝ)+3)^2 := by
  rcases residual hn hm hx hbe he hd with h | ⟨rfl, _, hb, h⟩
  · exact big_of_strict_residual hbe h
  have hx₂ : √(n:ℝ)^2 = 4*(b:ℝ)+5 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hbe
  push_cast
  exact lt_trans (square_five hx₂ (sqrt_lower hn) (by exact_mod_cast hb) (by exact_mod_cast hm))
    ((sq_lt_sq₀ (by positivity) (by positivity)).mpr h)

/-! ### Intersection against a plane curve -/

/-- A nonnegative coefficient of the line and the two numerical nef bounds
imply nonnegative intersection with the adjoint. -/
theorem nef_of_residual (hres : (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ (d:ℝ)+3)
    (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hs : 2*(total a:ℝ)+total c ≤ √(n:ℝ)*l)
    (hu : (total a:ℝ)+total c ≤ √((b+e:ℕ):ℝ)*l) :
    (2*(m:ℝ)+1)*total a + (m+1)*total c ≤ ((d:ℝ)+3)*l := by
  linarith only [hu, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hres (Nat.cast_nonneg l)]

theorem nef_of_three (hn : 36 ≤ n) (hx : √(n:ℝ) < 2*m) (hbe : n = 4*b+e)
    (hthree : 3*(e:ℝ) ≤ √(n:ℝ)) (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3))
    (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hs : 2*(total a:ℝ)+total c ≤ √(n:ℝ)*l)
    (hu : (total a:ℝ)+total c ≤ √((b+e:ℕ):ℝ)*l) :
    (2*(m:ℝ)+1)*total a + (m+1)*total c ≤ ((d:ℝ)+3)*l :=
  nef_of_residual (residual_of_three hn hx hbe hthree hd).le a c hs hu

end SHGH36.Outer
