module

public import SHGH36.Bezout
public import SHGH36.Moving
public import SHGH36.OuterXu

@[expose] public section

/-! The moving-point inequality for the actual orders of an irreducible plane curve. -/
namespace SHGH36
open MvPolynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Lowering just the `i`-th positive multiplicity by one decreases the scalar
product with the original multiplicity vector by exactly `a i`. -/
private theorem xu_bound [DecidableEq ι] (a : ι → ℕ) {l : ℕ} (i : ι) (hi : 0 < a i)
    (h : ∑ j, a j * Function.update a i (a i - 1) j ≤ l*l) :
    (∑ j, (a j : ℝ)^2) - (l : ℝ)^2 ≤ a i := by
  have hsum : ∑ j, a j ^ 2 ≤ l ^ 2 + a i := by
    calc
      _ = ∑ j, (a j * Function.update a i (a i - 1) j + if i = j then a i else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          rw [Function.update_self, ite_eq_left rfl, sq]
          calc
            _ = a i * ((a i - 1) + 1) := by rw [Nat.sub_add_cancel hi]
            _ = _ := by rw [mul_add, mul_one]
        · simp [hij, Function.update_of_ne (Ne.symm hij), sq]
      _ = (∑ j, a j * Function.update a i (a i - 1) j) + a i := by simp [sum_add_distrib]
      _ ≤ _ := by rw [sq]; exact Nat.add_le_add_right h _
  rw [sub_le_iff_le_add']
  exact_mod_cast hsum

theorem sum_sq_elim {b e : ℕ} (a : Fin b → ℕ) (c : Fin e → ℕ) :
    (∑ i, ((Sum.elim a c i : ℕ) : ℝ)^2) = squares a + squares c := by
  simp [Fintype.sum_sum_type, squares]

/-- Xu's estimate at any point with positive multiplicity. The companion from
moving that point is tested by Bézout against the original irreducible curve. -/
theorem moving_point_bound {P : ι → Plane ℂ} (hP : VeryGeneral P)
    {f : MvPolynomial (Fin 2) ℂ} (hir : Irreducible f) (a : ι → ℕ)
    (ha : ∀ i, f.orderAt (P i) = (a i : ℕ∞)) (i : ι) (hi : 0 < a i) :
    (∑ j, (a j : ℝ)^2) - (f.totalDegree : ℝ)^2 ≤ a i := by
  classical
  obtain ⟨g, hg, hfg, hd, hgi, hgj⟩ := moving_witness hP hir a ha i hi
  have hf : ∀ j, Vanishes (P j) (a j) f := fun j => vanishes_iff_orderAt.mpr (ha j).ge
  have hv : ∀ j, Vanishes (P j) (Function.update a i (a i - 1) j) g := by
    intro j
    by_cases h : j = i
    · subst j
      simpa using hgi
    · rw [Function.update_of_ne h]
      exact hgj j h
  apply xu_bound a i hi
  exact (bezout hP.distinct hir.ne_zero hg hfg a _ hf hv).trans (Nat.mul_le_mul_left _ hd)

/-- The two blocks of actual multiplicities satisfy the moving-point test. -/
theorem curve_xu {b e : ℕ} {P : Fin b ⊕ Fin e → Plane ℂ} (hP : VeryGeneral P)
    {f : MvPolynomial (Fin 2) ℂ} (hir : Irreducible f)
    (a : Fin b → ℕ) (c : Fin e → ℕ)
    (ha : ∀ i, f.orderAt (P i) = ((Sum.elim a c i : ℕ) : ℕ∞)) :
    Outer.Xu f.totalDegree a c := by
  have h := moving_point_bound hP hir (Sum.elim a c) ha
  rw [sum_sq_elim] at h
  exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩

end
end SHGH36
