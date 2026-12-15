module

public import SHGH36.Symmetry
public import SHGH36.CurvesXu
public import SHGH36.OuterFinal

@[expose] public section

/-! The volume inequalities on arbitrary plane curves and the two outer
systems. Orders below are actual Taylor orders of polynomials. -/

namespace SHGH36
open MvPolynomial
open scoped Real
noncomputable section

variable {b e n m d : ℕ} {P : Fin b ⊕ Fin e → Plane ℂ}

theorem both_rays (hv : PlaneValuations) (hn : 36 ≤ 4*b+e)
    (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5) (hp : VeryGeneral P)
    (a : Fin b → ℕ) (c : Fin e → ℕ) (hd : 0 < d)
    (hs : ¬ Function.Injective (jets P (Sum.elim a c) d)) :
    2*(total a:ℝ)+total c ≤ √(4*b+e:ℕ)*d ∧
    (e ≠ 0 → 2*(total a:ℝ)+total c < √(4*b+e:ℕ)*d) ∧
    (total a:ℝ)+total c ≤ √(b+e:ℕ)*d := by
  have hu := uniform_bound hv (show 9 ≤ b+e by omega) (by simp) P hp _ hd hs
  rw [Fintype.sum_sum_type, Nat.cast_add] at hu
  simp only [Sum.elim_inl, Sum.elim_inr] at hu
  refine ⟨?_,fun he' => weighted_strict hp (by omega) (hv _ (by omega)) hd a c hs,hu⟩
  by_cases h : e = 0
  · subst e
    simp only [total, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.cast_zero, add_zero] at hu ⊢
    have hx : √(4*b:ℕ) = 2*√(b:ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity),
        show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  exact (weighted_strict hp (by omega) (hv _ (by omega)) hd a c hs).le

theorem upper_injective (hv : PlaneValuations) (hn : 36 ≤ 4*b+e)
    (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5) (hp : VeryGeneral P)
    (hd : (d:ℝ)*(d+1) ≤ (↑(4*b+e:ℕ):ℝ)*m*(m+1)) :
    Function.Injective (jets P (orders (2*m+1) m) d) := by
  have hb : 0 < b := by omega
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · exact jets_injective_of_lt_order (Sum.inl ⟨0,hb⟩) (show 0 < 2*m+1 by omega)
  by_contra hs
  have hl := (both_rays hv hn he hp (fun _ => 2*m+1) (fun _ => m) hd' hs).1
  have hu := Outer.upper hn rfl he hd
  simp only [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl
  push_cast at hu hl
  linarith only [hu, hl]

lemma curve_degree_pos {f : MvPolynomial (Fin 2) ℂ} (hf : Irreducible f) :
    0 < f.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := totalDegree_eq_zero_iff_eq_C.mp h
  have hn : f.coeff 0 ≠ 0 := fun hz => hf.ne_zero (he.trans (by rw [hz,map_zero]))
  apply hf.not_isUnit
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C (σ := Fin 2))

theorem adjoint_square (hg : Outer.Good b e m d) :
    ∑ i : Fin b ⊕ Fin e, ((orders (2*m) m i : ℝ)+1)^2 < ((d:ℝ)+3)^2 := by
  simpa [Fintype.sum_sum_type, orders] using hg.1

theorem adjoint_intersection (hv : PlaneValuations) (hn : 36 ≤ 4*b+e)
    (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5) (hp : VeryGeneral P)
    (hg : Outer.Good b e m d) (f : MvPolynomial (Fin 2) ℂ) (hf : Irreducible f)
    (w : Fin b ⊕ Fin e → ℕ) (hw : ∀ i, f.orderAt (P i) = (w i : ℕ∞)) :
    ∑ i, ((orders (2*m) m i : ℝ)+1)*w i ≤ ((d:ℝ)+3)*f.totalDegree := by
  let a := fun i => w (Sum.inl i)
  let c := fun i => w (Sum.inr i)
  have ha : Sum.elim a c = w := by funext i; cases i <;> rfl
  have hs : ¬ Function.Injective (jets P (Sum.elim a c) f.totalDegree) := by
    rw [ha]
    exact not_inj_iff.mpr
      ⟨⟨f,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩,
        fun h => hf.ne_zero (congrArg Subtype.val h),
        fun i => vanishes_iff_orderAt.mpr (hw i).ge⟩
  have hl := curve_degree_pos hf
  obtain ⟨h1,h2,h3⟩ := both_rays hv hn he hp a c hl hs
  have hx := curve_xu hp hf a c (by rw [ha]; exact hw)
  have h := hg.2 _ hl a c h1 h2 h3 hx
  simpa only [Fintype.sum_sum_type, orders, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, total, Nat.cast_sum, a, c] using h

end
end SHGH36
