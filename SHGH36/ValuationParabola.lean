module

public import SHGH36.ValuationFactors

@[expose] public section

/-! One configuration for all the residual point counts.

Take the e points (t²,t) on the graph u = w². Pullback to this
parabola gives twice the ordinary degree at most the original
weighted degree, since 2(2i+j) ≤ 4i+ej whenever e ≥ 2. A nonzero
restriction therefore gives the lower bound 2eμ by counting roots.
If the restriction is zero, divide by u - w², which has order one
at each point and contributes 2e to the weighted degree. -/

namespace SHGH36.Weighted
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {e μ : ℕ}

theorem dvd_sub_aeval (q : Poly K) (φ : Fin 2 → Poly K)
    (h : ∀ i, q ∣ X i - φ i) (f : Poly K) : q ∣ f - aeval φ f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X, show f * X i - aeval φ f * φ i =
      (f - aeval φ f) * X i + aeval φ f * (X i - φ i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (h i) _)

def graph (t : K) : Plane K := ![t ^ 2, t]

def graphMap (K : Type*) [Field K] : Fin 2 → Poly K := ![X 1 ^ 2, X 1]

def conic (K : Type*) [Field K] : Poly K := X 0 - X 1 ^ 2

theorem conic_dvd {f : Poly K} (h : aeval (graphMap K) f = 0) : conic K ∣ f := by
  have hd : ∀ i, conic K ∣ X i - graphMap K i := by
    rw [Fin.forall_fin_two]
    simp [graphMap, conic]
  simpa [h] using dvd_sub_aeval _ _ hd f

theorem conic_order (t : K) : (conic K).orderAt (graph t) = 1 := by
  exact orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0)
    (by simp [conic, graph]) (by simp [conic])

theorem residual_vanishes (t : K) {g : Poly K}
    (h : Vanishes (graph t) (μ + 1) (conic K * g)) : Vanishes (graph t) μ g := by
  rw [vanishes_iff_orderAt, orderAt_mul, conic_order, Nat.cast_add, Nat.cast_one,
    add_comm (μ : ℕ∞)] at h
  exact vanishes_iff_orderAt.mpr ((ENat.add_le_add_iff_left (by simp)).mp h)

theorem conic_degree (e : ℕ) : 2 * e ≤ weightedTotalDegree (weights e) (conic K) := by
  have hm : Finsupp.single 1 2 ∈ (conic K).support := by
    rw [mem_support_iff, conic, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_single_X, coeff_X_pow]
    simp
  simpa [Finsupp.weight_single, weights] using le_weightedTotalDegree (weights e) hm

theorem graphMap_degree (he : 2 ≤ e) (f : Poly K) :
    weightedTotalDegree ![0,2] (aeval (graphMap K) f) ≤ weightedTotalDegree (weights e) f := by
  apply degree_aeval_le
  rw [Fin.forall_fin_two]
  simp [graphMap, degree_pow, degree_X, weights, he]

theorem graphMap_lines {t : Fin e → K} (ht : Function.Injective t) {f : Poly K}
    (h : ∀ j, Vanishes (graph (t j)) μ f) :
    lines 1 t (fun _ => μ) ∣ aeval (graphMap K) f := by
  apply lines_dvd _ ht
  intro j
  apply pow_dvd_aeval _ (h j)
  rw [Fin.forall_fin_two]
  simp only [graphMap, graph, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by rw [map_pow]; exact sub_dvd_pow_sub_pow _ _ _, dvd_refl _⟩

theorem degree_of_nonzero_graph (he : 2 ≤ e) {t : Fin e → K} (ht : Function.Injective t)
    {f : Poly K} (h : ∀ j, Vanishes (graph (t j)) μ f) (hf : aeval (graphMap K) f ≠ 0) :
    2 * e * μ ≤ weightedTotalDegree (weights e) f := by
  obtain ⟨g, hg⟩ := graphMap_lines ht h
  have hgn : g ≠ 0 := fun h0 => hf (by rw [hg, h0, mul_zero])
  refine le_trans ?_ (graphMap_degree he f)
  rw [hg, degree_mul _ (lines_ne_zero 1 t (fun _ => μ)) hgn, degree_lines]
  simp [mul_assoc]

/-- The first e nonnegative integer parameters work over any field in
which they are distinct. The proof only uses distinctness. -/
theorem parabola_bound (he : 2 ≤ e) {t : Fin e → K} (ht : Function.Injective t)
    {f : Poly K} (hf : f ≠ 0) (h : ∀ j, Vanishes (graph (t j)) μ f) :
    2 * e * μ ≤ weightedTotalDegree (weights e) f := by
  induction μ generalizing f with
  | zero => simp
  | succ μ ih =>
    by_cases hr : aeval (graphMap K) f = 0
    · obtain ⟨g,hg⟩ := conic_dvd hr
      have hgn : g ≠ 0 := fun h0 => hf (by rw [hg, h0, mul_zero])
      have hcn : conic K ≠ 0 := fun h0 => hf (by rw [hg, h0, zero_mul])
      have hh := ih hgn (fun j => residual_vanishes _ (hg ▸ h j))
      rw [hg, degree_mul _ hcn hgn, Nat.mul_succ, add_comm (_ * μ)]
      exact Nat.add_le_add (conic_degree e) hh
    · exact degree_of_nonzero_graph he ht h hr

end
end SHGH36.Weighted
