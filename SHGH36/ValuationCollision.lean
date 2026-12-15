module

public import SHGH36.ValuationFactors
public import SHGH36.CollisionRank

@[expose] public section

/-! Weighted collision of points in an arbitrary polynomial chart.
We pull the equations back by the chart and then by the diagonal
scaling with entries z^(uᵢ). The coefficients of each power of z
are the jet evaluations of the corresponding weighted homogeneous
pieces. The rank lemma gives one nonzero source form for which
each graded piece can be corrected by terms of smaller weight. -/

namespace SHGH36.Weighted
open MvPolynomial

noncomputable section
variable {K : Type*} [Field K] {ι : Type*} {d : ℕ}

def rowMap (Q : ι → Plane K) (m : ι → ℕ) : Poly K →ₗ[K] Rows m → K :=
  LinearMap.pi fun i => (aeval (Q i.1)).toLinearMap ∘ₗ hasseDeriv i.2.val

theorem rowMap_eq_zero {Q : ι → Plane K} {m : ι → ℕ} {f : Poly K} :
    rowMap Q m f = 0 ↔ ∀ i, Vanishes (Q i) (m i) f := by
  constructor
  · intro h i α hα
    rw [coeff_taylor]
    exact congrFun h (⟨i,α,hα⟩ : Rows m)
  · intro h
    funext i
    simpa [rowMap, coeff_taylor] using h i.1 i.2 i.2.property

def lowerRows (Q : ι → Plane K) (m : ι → ℕ) (u : Plane ℕ) (k : ℕ) :
    Submodule K (Rows m → K) :=
  (restrictSupport K {α : Exp2 | Finsupp.weight u α < k}).map (rowMap Q m)

theorem component_mem {Q : ι → Plane K} {m : ι → ℕ} {u : Plane ℕ} {i j : ℕ}
    (hij : j < i) (f : Poly K) :
    rowMap Q m (weightedHomogeneousComponent u j f) ∈ lowerRows Q m u i := by
  refine ⟨_, (mem_restrictSupport_iff K).mpr ?_, rfl⟩
  intro α hα
  rw [Finset.mem_coe, support_weightedHomogeneousComponent] at hα
  exact (Finset.mem_filter.mp hα).2.trans_lt hij

theorem grade_bound {Q : ι → Plane K} {m : ι → ℕ} {u : Plane ℕ} {L : ℕ}
    (hQ : ∀ g : Poly K, g ≠ 0 → (∀ i, Vanishes (Q i) (m i) g) →
      L ≤ weightedTotalDegree u g)
    {f : Poly K} {α : Exp2} (hα : f.coeff α ≠ 0)
    (h : rowMap Q m (weightedHomogeneousComponent u (Finsupp.weight u α) f) ∈
      lowerRows Q m u (Finsupp.weight u α)) :
    L ≤ Finsupp.weight u α := by
  let k := Finsupp.weight u α
  let p := weightedHomogeneousComponent u k f
  obtain ⟨g, hg, hgj⟩ := h
  have hgm : ∀ β ∈ g.support, Finsupp.weight u β < k :=
    fun _ hβ => (mem_restrictSupport_iff K).mp hg hβ
  have hgα : g.coeff α = 0 := by
    by_contra hn
    exact lt_irrefl k (hgm α (mem_support_iff.mpr hn))
  have hn : p - g ≠ 0 := by
    refine MvPolynomial.ne_zero_iff.mpr ⟨α, ?_⟩
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hgα, sub_zero]
    simpa [p, k, coeff_weightedHomogeneousComponent] using hα
  have hv : ∀ i, Vanishes (Q i) (m i) (p - g) := by
    rw [← rowMap_eq_zero, map_sub, sub_eq_zero]
    exact hgj.symm
  refine (hQ _ hn hv).trans ((degree_sub_le u p g).trans (max_le ?_ ?_))
  · apply Finset.sup_le_iff.mpr
    intro β hβ
    unfold p at hβ
    rw [support_weightedHomogeneousComponent] at hβ
    exact (Finset.mem_filter.mp hβ).2.le
  · exact Finset.sup_le_iff.mpr fun β hβ => (hgm β hβ).le

theorem scale_sum (u : Plane ℕ) (z : K) {D : ℕ} {f : Poly K}
    (hf : weightedTotalDegree u f ≤ D) :
    aeval (fun i => C (z ^ u i) * X i) f =
      ∑ j ∈ Finset.range (D + 1), z ^ j • weightedHomogeneousComponent u j f := by
  ext α
  rw [coeff_aeval_C_pow_mul_X, coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_weightedHomogeneousComponent,
    smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hα : f.coeff α = 0
  · simp [hα]
  · rw [ite_eq_left (Nat.lt_succ_of_le ((le_weightedTotalDegree u (mem_support_iff.mpr hα)).trans hf))]

def gradeMap (Q : ι → Plane K) (m : ι → ℕ) (u : Plane ℕ) (φ : Fin 2 → Poly K)
    (d j : ℕ) : Forms K d →ₗ[K] Rows m → K :=
  rowMap Q m ∘ₗ weightedHomogeneousComponent u j ∘ₗ (aeval φ).toLinearMap ∘ₗ
    (restrictTotalDegree (Fin 2) K d).subtype

theorem scaled_noninjective (Q : ι → Plane K) (m : ι → ℕ) (u : Plane ℕ)
    (φ : Fin 2 → Poly K) {D : ℕ}
    (hD : ∀ f : Forms K d, weightedTotalDegree u (aeval φ f.val) ≤ D)
    (h : ∀ P : ι → Plane K, ¬ Function.Injective (jets P m d)) (z : K) :
    ¬ Function.Injective (∑ j ∈ Finset.range (D + 1),
      z ^ j • gradeMap Q m u φ d j : Forms K d →ₗ[K] Rows m → K) := by
  let σ : Fin 2 → Poly K := fun i => C (z ^ u i) * X i
  let P : ι → Plane K := fun i k => eval (fun l => eval (Q i) (σ l)) (φ k)
  intro hi
  apply h P
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hv := mem_system.mp (LinearMap.mem_ker.mpr hf)
  have hs : rowMap Q m (aeval σ (aeval φ f.val)) = 0 :=
    rowMap_eq_zero.mpr (fun i => vanishes_aeval σ (vanishes_aeval φ (hv i)))
  unfold σ at hs
  rw [scale_sum u z (hD f), map_sum] at hs
  simp only [map_smul] at hs
  apply hi
  rw [map_zero, LinearMap.sum_apply]
  exact hs

/-- If the configurations in degree d all have a kernel, a single nonzero
form attains the weighted lower bound after pullback by any polynomial
chart. The required interpolation test is only at the fixed points Q. -/
theorem collision [Infinite K] (Q : ι → Plane K) (m : ι → ℕ) (u : Plane ℕ) (φ : Fin 2 → Poly K)
    {L : ℕ} (hQ : ∀ g : Poly K, g ≠ 0 → (∀ i, Vanishes (Q i) (m i) g) →
      L ≤ weightedTotalDegree u g)
    (h : ∀ P : ι → Plane K, ¬ Function.Injective (jets P m d)) :
    ∃ f : Forms K d, f ≠ 0 ∧ ∀ α : Exp2, (aeval φ f.val).coeff α ≠ 0 →
      L ≤ Finsupp.weight u α := by
  obtain ⟨D, hD⟩ := degree_forms_bound u φ d
  let E := gradeMap Q m u φ d
  have hS : ∀ i j, j < i → LinearMap.range (E j) ≤ lowerRows Q m u i := by
    rintro i j hij _ ⟨f,rfl⟩
    exact component_mem hij (aeval φ f.val)
  have hF : {z : K | ¬ Function.Injective
      (∑ j ∈ Finset.range (D + 1), z ^ j • E j : Forms K d →ₗ[K] Rows m → K)}.Infinite :=
    Set.infinite_univ.mono (fun z _ => scaled_noninjective Q m u φ hD h z)
  obtain ⟨f, hf, hlim⟩ := filtered_limit_nonzero E (lowerRows Q m u) D hS hF
  refine ⟨f,hf,fun α hα => grade_bound hQ hα ?_⟩
  exact hlim _ ((le_weightedTotalDegree u (mem_support_iff.mpr hα)).trans (hD f))

end
end SHGH36.Weighted
