module

public import SHGH36.TateNormalFamily
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Lifting the normal-cone matrix to a polynomial chart

The displacement parameter scales the normal direction to the cubic.
For an index at distance `e` from the vertex, the column is tested on
`F * C^(h-e)`. Dividing by the known power of the parameter, its limit
is the product of a series in the tangential variable and `(1+y)^(h-e)`.
Full column rank of this limit suffices by the dimension of plane forms.
-/

namespace SHGH36.Tate
open Normal MvPolynomial Module
noncomputable section

variable {L : Type*} [Field L] {h K n : ℕ}

/-- Columns at distance `e` come from degree `3*e` forms multiplied by
the complementary power of the cubic. -/
def Normal.normalForm (C : Forms L 3)
    (F : ∀ i : Triangle.Col h, Forms L (3 * i.1.val)) (i : Triangle.Col h) :
    Forms L (3*h) :=
  ⟨(F i).val * C.val ^ Triangle.j i, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have hC := (mem_restrictTotalDegree _ _ _).mp C.property
    have hF := (mem_restrictTotalDegree _ _ _).mp (F i).property
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add hF
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hC))).trans ?_)
    unfold Triangle.j
    omega⟩

/-- An injective limit matrix on a formal arc of a smooth cubic gives a
polynomial chart over the same field. The two series `G` and `G'` allow
common factors and factors depending on the normal exponent, respectively. -/
theorem chart_of_normal [CharZero L] (X : Fin 2 → PowerSeries L) (G G' : PowerSeries L)
    (C : Forms L 3) (hc : aeval X C.val = 0)
    (hu : IsUnit (aeval X (pderiv 1 C.val)))
    (F : ∀ i : Triangle.Col h, Forms L (3 * i.1.val))
    (hI : Function.Injective (Matrix.of (fun (r : Triangle.Row 4 n K) (i : Triangle.Col h) =>
      PowerSeries.coeff r.val.2 (G * aeval X (F i).val * G' ^ Triangle.j i) *
        ((Triangle.j i).choose r.val.1 : L))).mulVec) :
    Chart L n h K := by
  obtain ⟨q, V, hq, hV⟩ := exists_factor X G' C.val hc hu
  let A := direction V
  let p (i : Triangle.Col h) := aeval (line X) (F i).val * q ^ Triangle.j i
  have h0 : LinearIndependent L (fun i => rows n K G (family A (p i) (Triangle.j i) 0)) := by
    convert Matrix.mulVec_injective_iff.mp hI using 1
    funext i r
    dsimp only [A, p, Matrix.col_apply, Matrix.of_apply]
    rw [family_zero X (F i).val hV, rows_constant, mul_assoc]
  let _ := CharZero.infinite L
  obtain ⟨s, hs, hlin⟩ :=
    exists_family_independent (rows n K G) A p Triangle.j h0
  apply chart_of_test G (moved X A s)
  have hi : LinearIndependent L (test n h K G (moved X A s) ∘ normalForm C F) := by
    convert hlin.units_smul (fun i => Units.mk0 (s ^ Triangle.j i) (pow_ne_zero _ hs)) using 1
    funext i
    rw [Function.comp_apply, test_apply]
    change rows n K G (aeval (moved X A s) ((F i).val * C.val ^ Triangle.j i)) = _
    rw [family_spec X A _ _ hq, map_smul]
    rfl
  refine LinearMap.injective_of_linearIndependent ?_ hi
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (hi.of_comp _), Triangle.card_col, dim_forms]

end
end SHGH36.Tate
