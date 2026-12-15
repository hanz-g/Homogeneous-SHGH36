module

public import SHGH36.Jets
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

@[expose] public section

/-! Maximum weighted degree estimates for the two polynomial substitutions
in the proof of the weighted inequality. We use the maximum weight to
bound the support of a polynomial, and later use a coefficient witness
for the minimum weight in the valuative Nagata bound. -/

namespace SHGH36.Weighted
open MvPolynomial

noncomputable section
variable {K : Type*} [Field K] {ι : Type*}

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

def weights (n : ℕ) : Plane ℕ := ![4,n]

theorem weight_eq (n : ℕ) (α : Exp2) :
    Finsupp.weight (weights n) α = 4 * α 0 + n * α 1 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_two, weights, mul_comm]

variable (w : Plane ℕ)

theorem degree_C (r : K) : weightedTotalDegree w (C r) = 0 := by
  classical
  unfold weightedTotalDegree
  rw [support_C]
  split <;> simp

theorem degree_X (i : Fin 2) : weightedTotalDegree w (X i : Poly K) = w i := by
  simp [weightedTotalDegree, support_X, Finsupp.weight_single]

theorem degree_sub_le (f g : Poly K) :
    weightedTotalDegree w (f - g) ≤ max (weightedTotalDegree w f) (weightedTotalDegree w g) := by
  rw [sub_eq_add_neg]
  refine (weightedTotalDegree_add_le w f (-g)).trans ?_
  simp [weightedTotalDegree, support_neg]

theorem degree_mul {f g : Poly K} (hf : f ≠ 0) (hg : g ≠ 0) :
    weightedTotalDegree w (f * g) = weightedTotalDegree w f + weightedTotalDegree w g := by
  apply le_antisymm (weightedTotalDegree_mul_le w f g)
  by_contra! hlt
  have hz := weightedHomogeneousComponent_eq_zero _ _ hlt
  rw [weightedHomogeneousComponent_weightedTotalDegree_add,
    ← weightInitialForm_def, ← weightInitialForm_def] at hz
  exact mul_ne_zero ((weightInitialForm_eq_zero_iff w f).not.mpr hf)
    ((weightInitialForm_eq_zero_iff w g).not.mpr hg) hz

theorem degree_pow (f : Poly K) (m : ℕ) :
    weightedTotalDegree w (f ^ m) = m * weightedTotalDegree w f := by
  induction m with
  | zero => simpa using degree_C w (1 : K)
  | succ m ih =>
    by_cases hf : f = 0
    · simp [hf, weightedTotalDegree_zero]
    · rw [pow_succ, degree_mul w (pow_ne_zero m hf) hf, ih, Nat.succ_mul]

theorem degree_prod (s : Finset ι) (f : ι → Poly K) (hf : ∀ i, f i ≠ 0) :
    weightedTotalDegree w (∏ i ∈ s, f i) = ∑ i ∈ s, weightedTotalDegree w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_C w (1 : K)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      degree_mul w (hf i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)), ih]

theorem degree_sum_le (s : Finset ι) (f : ι → Poly K) (D : ℕ)
    (h : ∀ i ∈ s, weightedTotalDegree w (f i) ≤ D) :
    weightedTotalDegree w (∑ i ∈ s, f i) ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (weightedTotalDegree_add_le w _ _).trans
      (max_le (h i (Finset.mem_insert_self ..))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

/-- Substitution respects the weighted degree filtration when the images
of the coordinates satisfy the corresponding bounds. -/
theorem degree_aeval_le (u : Plane ℕ) (φ : Fin 2 → Poly K)
    (hφ : ∀ i, weightedTotalDegree w (φ i) ≤ u i) (f : Poly K) :
    weightedTotalDegree w (aeval φ f) ≤ weightedTotalDegree u f := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply degree_sum_le
  intro α hα
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_pow, Fin.prod_univ_two]
  refine (weightedTotalDegree_mul_le w _ _).trans ?_
  rw [degree_C, zero_add]
  refine (weightedTotalDegree_mul_le w _ _).trans (le_trans ?_ (le_weightedTotalDegree u hα))
  rw [degree_pow, degree_pow, Finsupp.weight_eq_sum, Fin.sum_univ_two]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hφ 0)) (Nat.mul_le_mul_left _ (hφ 1))

/-- A degree bound uniform over the finite-dimensional source. -/
theorem degree_forms_bound (φ : Fin 2 → Poly K) (d : ℕ) :
    ∃ D, ∀ f : Forms K d, weightedTotalDegree w (aeval φ f.val) ≤ D := by
  let M := max (weightedTotalDegree w (φ 0)) (weightedTotalDegree w (φ 1))
  refine ⟨d * M, fun f => ?_⟩
  have hφ : ∀ i, weightedTotalDegree w (φ i) ≤ M :=
    Fin.forall_fin_two.mpr ⟨le_max_left _ _, le_max_right _ _⟩
  refine (degree_aeval_le w (fun _ => M) φ hφ f.val).trans ?_
  apply Finset.sup_le_iff.mpr
  intro α hα
  have hα' : α.degree ≤ d := (mem_restrictSupport_iff K).mp f.property hα
  rw [Finsupp.weight_eq_sum]
  rw [Finsupp.degree_eq_sum] at hα'
  simpa only [Finset.sum_mul, smul_eq_mul] using Nat.mul_le_mul_right M hα'

end
end SHGH36.Weighted
