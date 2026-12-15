module

public import SHGH36.TateChart
public import SHGH36.TateCubic
public import TauCeti.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-! A usable normal direction at the formal point of the plane cubic.
Specializing the three level-one series gives three monomials taking value
one at z = 1. The coefficient of the last cube specializes to zero, so
the indicated partial derivative is a unit. -/

namespace SHGH36.Tate
open MvPolynomial
noncomputable section

def planeCubic (a b c : Scal) : Forms Scal 3 := by
  refine ⟨X 0 * X 1 - (C a + C b * X 0 ^ 3 + C c * X 1 ^ 3),?_⟩
  apply (mem_restrictTotalDegree _ _ _).mpr
  have hc (d : Scal) (j : Fin 2) : (C d * X j ^ 3).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_pow _ _).trans
    rw [totalDegree_X, mul_one]
  apply (totalDegree_sub _ _).trans
  refine max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_add _ _).trans ?_)
  exact max_le ((totalDegree_add _ _).trans (max_le (by simp) (hc b 0))) (hc c 1)

theorem cubic_eval (a b c : Scal) (p : Fin 2 → Series) :
    aeval p (planeCubic a b c).val =
      p 0 * p 1 - (PowerSeries.C a + PowerSeries.C b * p 0 ^ 3 + PowerSeries.C c * p 1 ^ 3) := by
  simp only [planeCubic, map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C]
  rfl

theorem cubic_deriv (a b c : Scal) (p : Fin 2 → Series) :
    aeval p (pderiv 1 (planeCubic a b c).val) =
      p 0 - 3 * PowerSeries.C c * p 1 ^ 2 := by
  simp [planeCubic, pderiv_X]
  ring

private theorem spec_one {D R i : ℕ} (hg : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hi : i < 3) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff (family (theta D R 1 i))) = 1 := by
  have h := constantCoeff_theta hg (show i < 3*1 from hi)
  rw [← Nat.cast_add] at h
  exact spec_unit _ _ h

private theorem deriv_unit {D R : ℕ} (hg : 0 < gap D R 1 ∧ gap D R 1 < D)
    (c : Base) (hc : PowerSeries.constantCoeff c = 0) :
    IsUnit (germ (theta D R 1 0) * germ (theta D R 1 1) -
      3 * PowerSeries.C (inc c) * germ (theta D R 1 2) ^ 2) := by
  let g := theta D R 1 0 * theta D R 1 1 - 3 * lift c * theta D R 1 2 ^ 2
  have h : IsUnit (germ g) := by
    apply germ_isUnit
    simp only [g, map_sub, map_mul, map_pow, map_ofNat, family_lift,
      PowerSeries.constantCoeff_C, hc, spec_one hg (by decide : 0 < 3),
      spec_one hg (by decide : 1 < 3)]
    simp
  simpa only [g, map_sub, map_mul, map_pow, map_ofNat, germ_lift] using h

/-- Take the first coordinate as denominator in the three level-one
theta functions. The resulting pair lies on a cubic and is smooth in
the second affine coordinate. -/
theorem smooth_chart {D R : ℕ} (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D) :
    ∃ (Z W : Series) (p : Fin 2 → Series) (f : Forms Scal 3),
      Z * W = 1 ∧ Z = germ (theta D R 1 0) ∧
      Z * p 0 = germ (theta D R 1 1) ∧ Z * p 1 = germ (theta D R 1 2) ∧
      aeval p f.val = 0 ∧ IsUnit (aeval p (pderiv 1 f.val)) := by
  obtain ⟨a,b,c,hc,he⟩ := cubic_relation hD hg
  let Z := germ (theta D R 1 0)
  have hz : IsUnit Z := theta_unit (hg 1 le_rfl (by decide)) (by decide)
  obtain ⟨W, hw⟩ := hz.exists_right_inv
  let p : Fin 2 → Series := ![W*germ (theta D R 1 1), W*germ (theta D R 1 2)]
  have hx : Z * p 0 = germ (theta D R 1 1) := by
    change Z * (W * _) = _
    rw [← mul_assoc,hw,one_mul]
  have hy : Z * p 1 = germ (theta D R 1 2) := by
    change Z * (W * _) = _
    rw [← mul_assoc,hw,one_mul]
  refine ⟨Z,W,p,planeCubic (inc a) (inc b) (inc c),hw,rfl,hx,hy,?_,?_⟩
  · have h := congrArg germ he
    simp only [map_mul, map_add, map_pow, germ_lift, ← hx, ← hy] at h
    change Z * (Z * p 0) * (Z * p 1) =
      PowerSeries.C (inc a) * Z ^ 3 + PowerSeries.C (inc b) * (Z*p 0)^3 +
        PowerSeries.C (inc c) * (Z*p 1)^3 at h
    rw [cubic_eval]
    apply (hz.pow 3).mul_left_cancel
    linear_combination h
  · rw [cubic_deriv]
    have hu := deriv_unit (hg 1 le_rfl (by decide)) c hc
    rw [← hx, ← hy] at hu
    apply isUnit_of_mul_isUnit_right (x := Z^2)
    convert hu using 1
    change Z^2 * _ = Z * (Z * p 0) - _
    ring

end
end SHGH36.Tate
