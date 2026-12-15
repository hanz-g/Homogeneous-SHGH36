module

public import SHGH36.OuterXu
public import SHGH36.OuterXuCheck

@[expose] public section

/-!
A version of the exceptional-family argument using only the moving-point
estimate. Bounding the projected excess by the light average reduces the
degree cutoff to 60. No transpositions or arithmetic genus formula enter
this version.
-/

namespace SHGH36.Outer

open scoped Real

namespace XuCheck

private lemma bounded {l σ t : ℝ}
    (hl : 0 < l) (hσ : 0 < σ) (ht : 0 < t)
    (h : (l/8 + 87*σ + t)^2/5 - l*σ/3 ≤ (19*l/20 + 87*σ + t)/5) :
    l < 61 ∧ σ < 1 := by
  constructor
  · by_contra! hL
    have h₀ := sub_nonneg.mpr hL
    linarith only [h, hl, hσ, ht, mul_nonneg h₀ hl.le, mul_nonneg h₀ hσ.le,
      mul_nonneg h₀ ht.le, sq_nonneg σ, sq_nonneg t, mul_pos hσ ht]
  · by_contra! hS
    have h₀ := sub_nonneg.mpr hS
    linarith only [h, hl, hσ, ht, mul_nonneg h₀ hl.le, mul_nonneg h₀ hσ.le,
      mul_nonneg h₀ ht.le, sq_nonneg l, sq_nonneg t, mul_pos hl ht]

/-- The projected excess has a lower bound from the light-point deviation
from the volume ray and an upper bound from Xu's inequality. -/
theorem obstruction_bounds {b l x A B σ : ℝ} (hb : 8 ≤ b) (hb' : b ≤ 12)
    (hx : 0 ≤ x) (hx₂ : x^2 = 4*b+5) (hl : 0 < l)
    (hσ : 0 < σ) (hs : 2*A+B = x*l-σ)
    (hB : 19*l/20 + 87*σ < B) (hP : spread b l A B ≤ B/5) :
    l < 61 ∧ σ < 1 := by
  have hx₀ := (Check.sqrtWindow hb hb' hx hx₂).1
  have hxp : 0 < x := by linarith only [hx₀]
  have hb₀ : 0 < b := by linarith only [hb]
  let t := B-(19*l/20+87*σ)
  have ht : 0 < t := sub_pos.mpr hB
  have hL : l/x < 33*l/200 := by
    rw [div_lt_iff₀ hxp]
    linarith only [mul_pos hl (sub_pos.mpr hx₀)]
  have hc : 2*(l/x)*σ ≤ l*σ/3 := by
    linarith only [mul_pos (sub_pos.mpr hL) hσ, mul_pos hl hσ]
  have hd : (l/8 + 87*σ + t)^2 ≤ (B - 5*(l/x))^2 := by
    have h₁ : l/8 + 87*σ + t ≤ B - 5*(l/x) := by
      unfold t
      linarith only [hL]
    exact (sq_le_sq₀ (by positivity) (le_trans (by positivity) h₁)).mpr h₁
  apply bounded hl hσ ht
  have he : 19*l/20+87*σ+t = B := by unfold t; ring
  rw [he]
  linarith only [Check.varianceBound hb₀ hxp hx₂ hs, hP, hd, hc]

theorem no_obstruction {b l A B : ℕ} {x : ℝ} (hb : 8 ≤ b) (hb' : b ≤ 12)
    (hl : 0 < l) (hx : 0 ≤ x) (hx₂ : x^2 = 4*(b:ℝ)+5)
    (hs : 2*(A:ℝ)+B < x*l)
    (hB : 19*(l:ℝ)/20 + 87*(x*l-(2*A+B)) < B)
    (hP : spread b l A B ≤ (B:ℝ)/5) : False := by
  obtain ⟨hl', hg⟩ := obstruction_bounds (by exact_mod_cast hb) (by exact_mod_cast hb')
    hx hx₂ (by exact_mod_cast hl) (sub_pos.mpr hs) (by ring) hB hP
  have hL : l < 61 := by exact_mod_cast hl'
  have hh : ((↑(2*A+B) : ℝ)) < x*l := by push_cast; exact hs
  have hS := Check.exact_cap hx hx₂ hh (by push_cast; exact hg)
  have hT := Check.exact_lower (B := B) hx hx₂ hh (by push_cast; exact hB)
  have h := exclude hb hb' hl hL hS hT
  have h' : (10*(2*(A:ℝ)+B)+4*b)*B + 20*b*l*l <
      (4*(b:ℝ)+5)*B*B + 5*(2*(A:ℝ)+B)*(2*A+B) := by exact_mod_cast h
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have eq : (b:ℝ)*spread b l A B = (A:ℝ)^2 + b*(B:ℝ)^2/5 - b*(l:ℝ)^2 := by
    unfold spread
    field_simp
  linarith only [h', eq, mul_le_mul_of_nonneg_left hP hb₀.le]

end XuCheck

variable {n b e d m l : ℕ}

theorem nef_five_of_xu (hm : 43 ≤ m) (hbe : n = 4*b+5) (hb : 8 ≤ b) (hb' : b ≤ 12)
    (hres : (m:ℝ)*√(n:ℝ) + (√(n:ℝ)/2+19/40) < (d:ℝ)+3)
    (hl : 0 < l) (a : Fin b → ℕ) (c : Fin 5 → ℕ)
    (hs : 2*(total a:ℝ)+total c < √(n:ℝ)*l) (hX : Xu l a c) :
    (2*(m:ℝ)+1)*total a + (m+1)*total c ≤ ((d:ℝ)+3)*l := by
  by_contra! hneg
  have hx₂ : √(n:ℝ)^2 = 4*(b:ℝ)+5 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hbe
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hm' : (43:ℝ) ≤ m := by exact_mod_cast hm
  have hB : 19*(l:ℝ)/20 + 87*(√(n:ℝ)*l-(2*total a+total c)) < total c := by
    linarith only [hneg, mul_lt_mul_of_pos_right hres hl',
      mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hs.le)]
  have hc : 0 < (total c:ℝ) := by linarith only [hB, hs, hl']
  exact XuCheck.no_obstruction hb hb' hl (Real.sqrt_nonneg _) hx₂ hs hB
    (spread_le_light_of_xu (by omega) a c hX (by exact_mod_cast hc))

/-- The two ray inequalities and the moving-point estimate suffice for the
adjoint intersection in the large-order range. -/
theorem nef_of_xu (hn : 36 ≤ n) (hm : 43 ≤ m) (hx : √(n:ℝ) < 2*m)
    (hbe : n = 4*b+e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3))
    (hl : 0 < l) (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hs : 2*(total a:ℝ)+total c ≤ √(n:ℝ)*l)
    (hs' : e ≠ 0 → 2*(total a:ℝ)+total c < √(n:ℝ)*l)
    (hu : (total a:ℝ)+total c ≤ √((b+e:ℕ):ℝ)*l)
    (hX : Xu l a c) :
    (2*(m:ℝ)+1)*total a + (m+1)*total c ≤ ((d:ℝ)+3)*l := by
  rcases residual hn hm hx hbe he hd with h | ⟨rfl, hb, hb', h⟩
  · exact nef_of_residual h.le a c hs hu
  exact nef_five_of_xu hm hbe hb hb' h hl a c (hs' (by decide)) hX

end SHGH36.Outer
