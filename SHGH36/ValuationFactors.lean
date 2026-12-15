module

public import SHGH36.ValuationDegree
public import SHGH36.Order

@[expose] public section

/-! Pullbacks of fat points and products of parallel lines. If a
polynomial substitution carries a whole line to the point p, a
multiplicity m at p gives the m-th power of that line as a factor. -/

namespace SHGH36.Weighted
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {n m : ℕ}

theorem vanishes_aeval {p : Plane K} {f : Poly K} (φ : Fin 2 → Poly K)
    (h : Vanishes (fun i => eval p (φ i)) m f) : Vanishes p m (aeval φ f) :=
  vanishes_iff_orderAt.mpr ((vanishes_iff_orderAt.mp h).trans (orderAt_le_orderAt_aeval φ p f))

theorem pow_dvd_aeval {p : Plane K} {f q : Poly K} (φ : Fin 2 → Poly K)
    (h : Vanishes p m f) (hφ : ∀ i, q ∣ φ i - C (p i)) : q ^ m ∣ aeval φ f := by
  conv_rhs => rw [← taylor_neg_taylor p f, aeval_taylor, (taylor p f).as_sum, map_sum]
  apply Finset.dvd_sum
  intro α hα
  have hα' : m ≤ α.degree := le_of_not_gt fun hlt => (mem_support_iff.mp hα) (h α hlt)
  rw [aeval_monomial, Finsupp.prod_pow]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow q hα')
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  simpa [algebraMap_eq, sub_eq_add_neg] using pow_dvd_pow_of_dvd (hφ i) (α i)

theorem line_support (i : Fin 2) (c : K) :
    Finsupp.single i 1 ∈ (X i - C c).support := by
  have hs : (0 : Exp2) ≠ Finsupp.single i 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_X, coeff_C]
  simp [hs]

theorem line_ne_zero (i : Fin 2) (c : K) : X i - C c ≠ 0 :=
  support_nonempty.mp ⟨_, line_support i c⟩

theorem degree_line (w : Plane ℕ) (i : Fin 2) (c : K) :
    weightedTotalDegree w (X i - C c) = w i := by
  apply le_antisymm
  · refine (degree_sub_le w _ _).trans ?_
    simp [degree_X, degree_C]
  · simpa [Finsupp.weight_single] using le_weightedTotalDegree w (line_support i c)

theorem coprime_lines (i : Fin 2) {a b : K} (h : a ≠ b) :
    IsCoprime (X i - C a) (X i - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  calc
    _ = C (b - a)⁻¹ * C (b - a) := by rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]

def lines (i : Fin 2) (c : Fin n → K) (a : Fin n → ℕ) : Poly K :=
  ∏ j, (X i - C (c j)) ^ a j

theorem lines_ne_zero (i : Fin 2) (c : Fin n → K) (a : Fin n → ℕ) :
    lines i c a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (line_ne_zero i (c j))

theorem eval_lines (i : Fin 2) (c : Fin n → K) (a : Fin n → ℕ) (p : Plane K) :
    eval p (lines i c a) = ∏ j, (p i - c j) ^ a j := by
  simp [lines]

theorem degree_lines (w : Plane ℕ) (i : Fin 2) (c : Fin n → K) (a : Fin n → ℕ) :
    weightedTotalDegree w (lines i c a) = w i * ∑ j, a j := by
  unfold lines
  rw [degree_prod w _ _ (fun j => pow_ne_zero _ (line_ne_zero i (c j)))]
  simp only [degree_pow, degree_line, Finset.mul_sum, mul_comm]

theorem lines_dvd {g : Poly K} (i : Fin 2) {c : Fin n → K} (hc : Function.Injective c)
    (a : Fin n → ℕ) (h : ∀ j, (X i - C (c j)) ^ a j ∣ g) : lines i c a ∣ g :=
  Fintype.prod_dvd_of_coprime (fun _ _ hij => (coprime_lines i (hc.ne hij)).pow) h

end
end SHGH36.Weighted
