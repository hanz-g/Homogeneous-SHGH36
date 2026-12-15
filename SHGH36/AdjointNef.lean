module

public import SHGH36.Bezout

@[expose] public section

/-! Reduction of the adjoint numerical inequality to irreducible plane curves. -/

namespace SHGH36

open MvPolynomial
noncomputable section

variable {K ι : Type*} [Field K]

/-- A nonzero polynomial has finite orders at all the marked points. -/
theorem exists_actual_orders (P : ι → Plane K) {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) :
    ∃ a : ι → ℕ, ∀ i, f.orderAt (P i) = (a i : ℕ∞) := by
  refine ⟨fun i => (f.orderAt (P i)).toNat, fun i => ?_⟩
  exact (ENat.natCast_toNat ((orderAt_le_totalDegree hf (P i)).trans_lt
    (ENat.natCast_lt_top _)).ne).symm

/-- Factor a nonzero polynomial into irreducibles. The orders and degrees
add under multiplication, and decreasing the required orders only weakens
the intersection inequality. -/
theorem adjoint_nef [Fintype ι] (P : ι → Plane K) (w : ι → ℕ) (d : ℕ)
    (hnef : ∀ f : MvPolynomial (Fin 2) K, Irreducible f → ∀ a : ι → ℕ,
      (∀ i, f.orderAt (P i) = (a i : ℕ∞)) →
      ∑ i, ((w i:ℝ)+1)*a i ≤ ((d:ℝ)+3)*f.totalDegree)
    {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) (a : ι → ℕ)
    (ha : ∀ i, Vanishes (P i) (a i) f) :
    ∑ i, ((w i:ℝ)+1)*a i ≤ ((d:ℝ)+3)*f.totalDegree := by
  induction f using WfDvdMonoid.induction_on_irreducible generalizing a with
  | zero => exact (hf rfl).elim
  | unit f hu =>
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hg₀ : g ≠ 0 := right_ne_zero_of_mul (show f*g ≠ 0 by rw [hg]; exact one_ne_zero)
    have hdeg := congrArg MvPolynomial.totalDegree hg
    rw [totalDegree_mul_of_isDomain hf hg₀, totalDegree_one] at hdeg
    have hd : f.totalDegree = 0 := by omega
    have hz (i : ι) : a i = 0 := Nat.eq_zero_of_le_zero
      (((ha i).le_totalDegree hf).trans_eq hd)
    simp [hz, hd]
  | mul g f hg hir ih =>
    obtain ⟨b, hb⟩ := exists_actual_orders P hir.ne_zero
    obtain ⟨c, hc⟩ := exists_actual_orders P hg
    have h₁ := hnef f hir b hb
    have h₂ := ih hg c (fun i => vanishes_iff_orderAt.mpr (hc i).ge)
    calc
      _ ≤ ∑ i, ((w i:ℝ)+1)*((b i:ℝ)+c i) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := vanishes_iff_orderAt.mp (ha i)
        rw [orderAt_mul, hb, hc] at h
        exact_mod_cast (show a i ≤ b i + c i by exact_mod_cast h)
      _ = (∑ i, ((w i:ℝ)+1)*b i) + ∑ i, ((w i:ℝ)+1)*c i := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by
        rw [← mul_add, totalDegree_mul_of_isDomain hir.ne_zero hg, Nat.cast_add])

end
end SHGH36
