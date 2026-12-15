module

public import SHGH36.Nine

@[expose] public section

/-! Restriction to the graph `(t³,t)`. A polynomial of degree at most `d`
has restriction of degree at most `3d` with no term of degree `3d-1`.
At distinct positive integer parameters even the borderline total of `3d`
zeros, counted with multiplicity, forces the restriction to vanish. -/

namespace SHGH36.Roe
open MvPolynomial Weighted PowerGraph
open scoped Polynomial
noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] {d : ℕ}

/-- The univariate restriction to the cubic graph. -/
def onCubic (K : Type*) [Field K] : Poly K →ₐ[K] K[X] :=
  aeval ![Polynomial.X ^ 3, Polynomial.X]

theorem onCubic_subst (f : Poly K) :
    onCubic K (aeval (PowerGraph.subst K 3) f) = onCubic K f := by
  suffices (onCubic K).comp (aeval (PowerGraph.subst K 3)) = onCubic K from
    DFunLike.congr_fun this f
  apply algHom_ext
  rw [Fin.forall_fin_two]
  simp [onCubic, PowerGraph.subst]

theorem onCubic_gap (hd : 0 < d) {f : Poly K} (hf : f.totalDegree ≤ d) :
    (onCubic K f).coeff (3 * d - 1) = 0 := by
  rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro α hα
  have ha : α.degree ≤ d := (le_totalDegree hα).trans hf
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at ha
  rw [onCubic, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add,
    Polynomial.algebraMap_eq]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem product_nextCoeff (t : ι → ℕ) (w : ι → ℕ) :
    (∏ i, (Polynomial.X - Polynomial.C (t i : K)) ^ w i).nextCoeff =
      -((∑ i, w i * t i : ℕ) : K) := by
  rw [Polynomial.Monic.nextCoeff_prod _ _ (fun i _ =>
    (Polynomial.monic_X_sub_C _).pow _)]
  simp only [Polynomial.Monic.nextCoeff_pow (Polynomial.monic_X_sub_C _),
    Polynomial.nextCoeff_X_sub_C, smul_neg, nsmul_eq_mul, Finset.sum_neg_distrib,
    Nat.cast_sum, Nat.cast_mul]

private theorem product_degree (t : ι → ℕ) (w : ι → ℕ) :
    (∏ i, (Polynomial.X - Polynomial.C (t i : K)) ^ w i).natDegree = ∑ i, w i := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ =>
    (Polynomial.monic_X_sub_C _).pow _)]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private theorem product_gap_ne [CharZero K] (hd : 0 < d) {t : ι → ℕ}
    (ht : ∀ i, 0 < t i) {w : ι → ℕ} (hw : ∑ i, w i = 3 * d) :
    (∏ i, (Polynomial.X - Polynomial.C (t i : K)) ^ w i).coeff (3 * d - 1) ≠ 0 := by
  let L := ∏ i, (Polynomial.X - Polynomial.C (t i : K)) ^ w i
  have hL : L.natDegree = 3 * d := (product_degree t w).trans hw
  have hn : 0 < ∑ i, w i * t i := by
    refine lt_of_lt_of_le (show 0 < ∑ i, w i by omega) ?_
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (ht i)
  change L.coeff _ ≠ _
  rw [← hL, ← Polynomial.nextCoeff_of_natDegree_pos (by omega)]
  rw [show L.nextCoeff = _ from product_nextCoeff t w]
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')

/-- A borderline assignment of jets on the cubic has the cubic as a fixed
component. Distinct positive integer parameters make the next coefficient
of the product of all prescribed root factors nonzero. -/
theorem cubic_dvd [CharZero K] (hd : 0 < d) {t : ι → ℕ}
    (ht : Function.Injective t) (ht0 : ∀ i, 0 < t i) {w : ι → ℕ}
    (hw : ∑ i, w i = 3 * d) {f : Poly K} (hf : f.totalDegree ≤ d)
    (h : ∀ i, Vanishes (point 3 (t i : K)) (w i) f) : equation K 3 ∣ f := by
  apply equation_dvd
  by_contra hn
  let L (i : ι) : Poly K := (X 1 - C (t i : K)) ^ w i
  have hL (i : ι) : L i ≠ 0 := pow_ne_zero _ (line_ne_zero _ _)
  have hdvd : ∏ i, L i ∣ aeval (PowerGraph.subst K 3) f := by
    have hi : Function.Injective (fun i => (t i : K)) := Nat.cast_injective.comp ht
    refine Fintype.prod_dvd_of_coprime (fun _ _ hij => (coprime_lines 1 (hi.ne hij)).pow) ?_
    intro i
    apply pow_dvd_aeval _ (h i)
    rw [Fin.forall_fin_two]
    simp only [PowerGraph.subst, point, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [map_pow]; exact sub_dvd_pow_sub_pow _ _ _, dvd_refl _⟩
  obtain ⟨g, hg⟩ := hdvd
  have hgn : g ≠ 0 := fun h0 => hn (by rw [hg, h0, mul_zero])
  have hdeg := (degree_restriction (s := 3) (by decide) f).trans (Nat.mul_le_mul_left 3 hf)
  rw [hg, ← weightedTotalDegree_one,
    degree_mul _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hL i)) hgn, degree_prod _ _ _ hL,
    weightedTotalDegree_one] at hdeg
  simp only [L, degree_pow, degree_line, Pi.one_apply, mul_one, hw] at hdeg
  let c := g.coeff 0
  have hc : g = C c := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree = 0 by omega)
  have hcn : c ≠ 0 := fun h0 => hgn (by rw [hc, h0, map_zero])
  have he := onCubic_subst f
  rw [hg, hc] at he
  simp only [onCubic, L, map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C,
    Polynomial.algebraMap_eq, Matrix.cons_val_one] at he
  have hgap := onCubic_gap hd hf
  rw [onCubic, ← he, Polynomial.coeff_mul_C] at hgap
  exact mul_ne_zero (product_gap_ne hd ht0 hw) hcn hgap

end
end SHGH36.Roe
