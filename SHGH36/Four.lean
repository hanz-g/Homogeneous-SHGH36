module

public import SHGH36.CollisionTop
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial

@[expose] public section

/-!
## Four equal fat points

The square with coordinates in `{0,1}` admits a triangular interpolation basis.
The two quadratics `x(x-1), y(y-1)` have independent linear parts at each vertex.
Their products times the four elementary Lagrange polynomials give all jets of
order less than `m` in degree at most `2*m`. The products of exactly `m` quadratics
have independent top parts and exhaust the kernel.
-/

namespace SHGH36
open MvPolynomial Module Matrix
noncomputable section

variable (K : Type*) [Field K]

/-- An ordered square of four affine points. -/
def fourGrid : Fin 4 → Plane K := ![![0,0], ![1,0], ![0,1], ![1,1]]

/-- The products of the two generators of the square's conic pencil. -/
def gridProduct (α : Exp2) : MvPolynomial (Fin 2) K :=
  (X 0 * (X 0 - 1)) ^ α 0 * (X 1 * (X 1 - 1)) ^ α 1

private theorem gridProduct_eq (α : Exp2) :
    gridProduct K α = taylor (-1) (monomial α 1) * monomial α 1 := by
  simp only [gridProduct, monomial_fin_two, map_one, one_mul, map_mul, map_pow, taylor_X,
    Pi.neg_apply, Pi.one_apply, map_neg, ← sub_eq_add_neg, mul_pow]
  ac_rfl

theorem totalDegree_gridProduct_le (α : Exp2) :
    (gridProduct K α).totalDegree ≤ 2 * α.degree := by
  have hd := (isHomogeneous_monomial (d := α) (1 : K) rfl).totalDegree_le
  rw [gridProduct_eq, two_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_taylor]
  exact Nat.add_le_add hd hd

private theorem taylor_grid_factor (i : Fin 4) (j : Fin 2) :
    ∃ r : MvPolynomial (Fin 2) K,
      taylor (fourGrid K i) (X j * (X j - 1)) = r * X j ∧ constantCoeff r ≠ 0 := by
  have h : fourGrid K i j = 0 ∨ fourGrid K i j = 1 := by
    fin_cases i <;> fin_cases j <;> simp [fourGrid]
  rcases h with h | h
  · exact ⟨X j - 1, by simp [h, mul_comm], by simp⟩
  · exact ⟨X j + 1, by simp [h], by simp⟩

private theorem taylor_gridProduct (i : Fin 4) (α : Exp2) :
    ∃ r : MvPolynomial (Fin 2) K,
      taylor (fourGrid K i) (gridProduct K α) = r * monomial α 1 ∧ constantCoeff r ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := taylor_grid_factor K i 0
  obtain ⟨s, hs, hs'⟩ := taylor_grid_factor K i 1
  refine ⟨r ^ α 0 * s ^ α 1, ?_, ?_⟩
  · rw [gridProduct, map_mul, map_pow, map_pow, hr, hs, mul_pow, mul_pow, monomial_fin_two,
      map_one C, one_mul, mul_mul_mul_comm]
  · rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hr') (pow_ne_zero _ hs')

theorem vanishes_gridProduct (i : Fin 4) (α : Exp2) :
    Vanishes (fourGrid K i) α.degree (gridProduct K α) := by
  intro β hβ
  obtain ⟨r, hr, _⟩ := taylor_gridProduct K i α
  rw [hr, coeff_mul_monomial', ite_eq_right (fun h => hβ.not_ge (Finsupp.degree_mono h))]

private def corner (j : Fin 4) : MvPolynomial (Fin 2) K :=
  (X 0 - C (1 - fourGrid K j 0)) * (X 1 - C (1 - fourGrid K j 1))

private theorem eval_corner (i j : Fin 4) :
    eval (fourGrid K i) (corner K j) ≠ 0 ↔ j = i := by
  fin_cases i <;> fin_cases j <;> simp [corner, fourGrid]

private theorem totalDegree_corner_le (j : Fin 4) : (corner K j).totalDegree ≤ 2 := by
  have h (x : Fin 2) (a : K) : (X x - C a).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ _) (h _ _))

/-- Up to the total order of this column only its own row is nonzero. -/
private theorem corner_triangular (i j : Fin 4) (α β : Exp2) (h : β.degree ≤ α.degree) :
    (taylor (fourGrid K i) (corner K j * gridProduct K α)).coeff β ≠ 0 ↔ j = i ∧ α = β := by
  obtain ⟨r, hr, hr'⟩ := taylor_gridProduct K i α
  rw [map_mul, hr, ← mul_assoc, coeff_mul_monomial']
  by_cases h' : α = β
  · subst β
    rw [ite_eq_left le_rfl, tsub_self, ← constantCoeff_eq, map_mul, constantCoeff_taylor]
    simp [hr', eval_corner]
  · rw [ite_eq_right (fun hle => h.not_gt (Finsupp.degree_strictMono (lt_of_le_of_ne hle h')))]
    simp [h']

private theorem independent_triangular {ι : Type*} (w : ι → ℕ) (v : ι → ι → K)
    (h : ∀ i j, w i ≤ w j → (v j i ≠ 0 ↔ j = i)) : LinearIndependent K v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s a ha k hk
  by_contra hne
  let t := s.filter fun i => a i ≠ 0
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image w ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
  obtain ⟨his, hai⟩ := Finset.mem_filter.mp hi
  have he := congrFun ha i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i his] at he
  · exact mul_ne_zero hai ((h i i le_rfl).mpr rfl) he
  · intro j hj hne'
    by_cases hz : a j = 0
    · rw [hz, zero_smul, Pi.zero_apply]
    have hv : v j i = 0 := by
      by_contra hv
      exact hne' ((h i j (hmin j (Finset.mem_filter.mpr ⟨hj, hz⟩))).mp hv)
    rw [Pi.smul_apply, hv, smul_zero]

private def gridColumn {m : ℕ} (a : Rows (fun _ : Fin 4 => m)) : Forms K (2*m) :=
  ⟨corner K a.1 * gridProduct K a.2.val, (mem_restrictTotalDegree _ _ _).mpr <| by
    refine (totalDegree_mul _ _).trans <|
      (Nat.add_le_add (totalDegree_corner_le K a.1) (totalDegree_gridProduct_le K a.2.val)).trans ?_
    have : a.2.val.degree < m := a.2.property
    omega⟩

/-- The four-point jet conditions are independent in degree `2*m`. -/
theorem fourGrid_surjective (m : ℕ) :
    Function.Surjective (eqJets (fourGrid K) (2*m) m) := by
  classical
  let _ := Fintype.ofFinite (Rows (fun _ : Fin 4 => m))
  let J := eqJets (fourGrid K) (2*m) m
  let v := fun a : Rows (fun _ : Fin 4 => m) => J (gridColumn K a)
  have hv : LinearIndependent K v := by
    apply independent_triangular K (fun a => a.2.val.degree)
    intro i j hij
    change jets _ _ _ _ _ ≠ 0 ↔ _
    rw [jets_apply, ← coeff_taylor, gridColumn, corner_triangular K i.1 j.1 j.2.val i.2.val hij]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact Sigma.ext h₁ (heq_of_eq (Subtype.ext h₂))
    · rintro rfl
      exact ⟨rfl,rfl⟩
  have hle : Submodule.span K (Set.range v) ≤ LinearMap.range J :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => ⟨gridColumn K i, rfl⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top, finrank_pi, ← finrank_span_eq_card hv]
  refine Nat.le_antisymm ?_ (Submodule.finrank_mono hle)
  rw [finrank_span_eq_card hv, ← finrank_pi K]
  exact Submodule.finrank_le _

private theorem sections_fourGrid (m : ℕ) : sections (2*m) = 4 * length m + (m+1) := by
  have h : 2 * sections (2*m) = 2 * (4 * length m + (m+1)) := by
    unfold sections length
    rw [Nat.two_mul_choose_two, show 2*m + 2 - 1 = 2*m + 1 by omega, Nat.mul_add 2 (4 * _) (m+1), Nat.mul_left_comm 2 4,
      Nat.two_mul_choose_two, Nat.add_sub_cancel]
    ring
  omega

theorem finrank_ker_fourGrid (m : ℕ) :
    finrank K (LinearMap.ker (eqJets (fourGrid K) (2*m) m)) = m+1 := by
  have h := (eqJets (fourGrid K) (2*m) m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fourGrid_surjective K m), finrank_top, dim_eqRows,
    dim_forms, sections_fourGrid] at h
  exact Nat.add_left_cancel h

variable {K}

/-- Translating a polynomial of degree at most `d` leaves its degree-`d` part unchanged. -/
theorem homogeneousComponent_taylor_eq (p : Plane K) {f : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : f.totalDegree ≤ d) :
    homogeneousComponent d (taylor p f) = homogeneousComponent d f := by
  ext α
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split
  · rename_i hα
    have hD : hasseDeriv α f = C (f.coeff α) := by
      ext β
      rw [hasseDeriv_coeff, coeff_C]
      by_cases hβ : β = 0
      · subst β
        simp [Finsupp.prod]
      · have hz : f.coeff (β + α) = 0 := by
          by_contra h
          have hd : (β + α).degree ≤ d :=
            ((mem_restrictTotalDegree _ _ _).mpr hf) (mem_support_iff.mpr h)
          rw [map_add, hα] at hd
          exact hβ ((Finsupp.degree_eq_zero_iff β).mp (by omega))
        rw [hz, mul_zero, ite_eq_right (Ne.symm hβ)]
    rw [coeff_taylor, hD, eval_C]
  · rfl

variable (K)

theorem homogeneousComponent_gridProduct (α : Exp2) :
    homogeneousComponent (2 * α.degree) (gridProduct K α) = monomial (α + α) 1 := by
  have h := isHomogeneous_monomial (d := α) (1 : K) rfl
  rw [gridProduct_eq, h.homogeneousComponent_mul_right, ite_eq_left (by omega),
    show 2 * α.degree - α.degree = α.degree by omega,
    homogeneousComponent_taylor_eq _ h.totalDegree_le, homogeneousComponent_eq_self h,
    monomial_mul_monomial, one_mul]

/-- The even monomials `x^(2i) y^(2m-2i)`. -/
def evenMonomial (m : ℕ) (i : Fin (m+1)) : Grade K (2*m) :=
  TauCeti.binaryFormMonomialBasis K (2*m) ⟨2*i.val, by omega⟩

theorem evenMonomial_independent (m : ℕ) : LinearIndependent K (evenMonomial K m) := by
  apply (TauCeti.binaryFormMonomialBasis K (2*m)).linearIndependent.comp
    (fun i : Fin (m+1) => ⟨2*i.val, by omega⟩)
  intro i j h
  have : 2*i.val = 2*j.val := congrArg Fin.val h
  omega

theorem evenMonomial_mem_topSystem_fourGrid (m : ℕ) (i : Fin (m+1)) :
    evenMonomial K m i ∈ topSystem (fourGrid K) (fun _ => m) (2*m) := by
  let α : Exp2 := Finsupp.single 0 i.val + Finsupp.single 1 (m - i.val)
  have hα : α.degree = m := by
    rw [show α = _ from rfl, map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega
  have hd := totalDegree_gridProduct_le K α
  rw [hα] at hd
  refine mem_topSystem.mpr ⟨⟨gridProduct K α, (mem_restrictTotalDegree _ _ _).mpr hd⟩,
    fun j => ?_, ?_⟩
  · simpa only [hα] using vanishes_gridProduct K j α
  · apply Subtype.ext
    have he := homogeneousComponent_gridProduct K α
    rw [hα] at he
    change homogeneousComponent _ (gridProduct K α) = _
    rw [he, evenMonomial, TauCeti.coe_binaryFormMonomialBasis, monomial_fin_two]
    simp [α, two_mul, show m + m - (i.val + i.val) = m - i.val + (m - i.val) by omega]

/-- The top parts of the four-point kernel are exactly the span of the even monomials. -/
theorem topSystem_fourGrid (m : ℕ) :
    topSystem (fourGrid K) (fun _ => m) (2*m) =
      Submodule.span K (Set.range (evenMonomial K m)) := by
  have hle : Submodule.span K (Set.range (evenMonomial K m)) ≤
      topSystem (fourGrid K) (fun _ => m) (2*m) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (evenMonomial_mem_topSystem_fourGrid K m))
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  refine Nat.le_antisymm (Submodule.finrank_mono hle) ?_
  rw [finrank_span_eq_card (evenMonomial_independent K m), Fintype.card_fin]
  exact (Submodule.finrank_map_le _ _).trans_eq (finrank_ker_fourGrid K m)

theorem finrank_topSystem_fourGrid (m : ℕ) :
    finrank K (topSystem (fourGrid K) (fun _ => m) (2*m)) = m + 1 := by
  rw [topSystem_fourGrid, finrank_span_eq_card (evenMonomial_independent K m), Fintype.card_fin]

private theorem eq_zero_of_finrank_map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) (A : Submodule K V)
    (hd : finrank K (A.map T) = finrank K A) {v : V} (hv : v ∈ A) (hz : T v = 0) : v = 0 := by
  have h := (T.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hd] at h
  have hinj : Function.Injective (T.domRestrict A) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel h))
  have heq : T.domRestrict A ⟨v,hv⟩ = T.domRestrict A 0 := hz.trans (map_zero _).symm
  exact congrArg Subtype.val (hinj heq)

/-- No nonzero form of smaller degree vanishes to order `m` at the four vertices. -/
theorem fourGrid_injective_le {m k : ℕ} (hk : k < 2*m) :
    Function.Injective (eqJets (fourGrid K) k m) := by
  let A := LinearMap.ker (eqJets (fourGrid K) (2*m) m)
  have hT : finrank K (A.map (topPart K (2*m))) = finrank K A :=
    (finrank_topSystem_fourGrid K m).trans (finrank_ker_fourGrid K m).symm
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hd := lt_of_le_of_lt ((mem_restrictTotalDegree _ _ _).mp f.property) hk
  let g : Forms K (2*m) := ⟨f.val, (mem_restrictTotalDegree _ _ _).mpr hd.le⟩
  have hg : g ∈ A := (mem_system (f := g)).mpr ((mem_system (f := f)).mp (LinearMap.mem_ker.mpr hf))
  have hz : topPart K (2*m) g = 0 := Subtype.ext (homogeneousComponent_eq_zero _ _ hd)
  have hgz := eq_zero_of_finrank_map K (topPart K (2*m)) A hT hg hz
  exact Subtype.ext (congrArg (fun a : Forms K (2*m) => a.val) hgz)

theorem fourGrid_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (eqJets (fourGrid K) (2*m-1) m) :=
  fourGrid_injective_le K (by omega)

variable {K} {ι : Type*}

/-- Linear changes of variables preserve the degree filtration. -/
def formsLinearSubst (t : Matrix (Fin 2) (Fin 2) K) (d : ℕ) : Forms K d →ₗ[K] Forms K d :=
  (linearSubst t).toLinearMap.restrict fun f hf =>
    (mem_restrictTotalDegree _ _ _).mpr <|
      (totalDegree_linearSubst_le t f).trans ((mem_restrictTotalDegree _ _ _).mp hf)

theorem Vanishes.linearSubst {p : Plane K} {m : ℕ} {f : MvPolynomial (Fin 2) K}
    (t : Matrix (Fin 2) (Fin 2) K) (h : Vanishes (t *ᵥ p) m f) :
    Vanishes p m (MvPolynomial.linearSubst t f) := by
  have h₁ : (m : ℕ∞) ≤ f.orderAt (t *ᵥ p) :=
    le_orderAt_iff.mpr fun α hα => h α (Nat.cast_lt.mp hα)
  have h₂ : f.orderAt (t *ᵥ p) ≤ (MvPolynomial.linearSubst t f).orderAt p := by
    have he : (fun i => eval p (∑ j, C (t i j) * X j)) = t *ᵥ p := by
      funext i
      rw [← linearSubst_X, eval_linearSubst, eval_X]
    rw [linearSubst_eq_aeval, ← he]
    exact orderAt_le_orderAt_aeval _ _ _
  exact fun α hα => le_orderAt_iff.mp (h₁.trans h₂) α (Nat.cast_lt.mpr hα)

/-- A coordinate change pulls the transformed jet kernel back to the original one. -/
private theorem finrank_ker_jets_mulVec_le (t : GL (Fin 2) K) (P : ι → Plane K)
    (w : ι → ℕ) (d : ℕ) :
    finrank K (LinearMap.ker (jets (fun i => t.val *ᵥ P i) w d)) ≤
    finrank K (LinearMap.ker (jets P w d)) := by
  let A := LinearMap.ker (jets (fun i => t.val *ᵥ P i) w d)
  let B := LinearMap.ker (jets P w d)
  have hle : ∀ f ∈ A, formsLinearSubst t.val d f ∈ B := by
    intro f hf
    exact mem_system.mpr fun i => (mem_system.mp hf i).linearSubst t.val
  let F : A →ₗ[K] B := (formsLinearSubst t.val d).restrict hle
  have hF : Function.Injective F := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    apply (linearSubstAlgEquiv t).injective
    rw [linearSubstAlgEquiv_apply, linearSubstAlgEquiv_apply]
    exact congrArg (fun h : B => h.val.val) he
  exact LinearMap.finrank_le_finrank_of_injective hF

theorem jets_injective_mulVec {P : ι → Plane K} {w : ι → ℕ} {d : ℕ}
    (t : GL (Fin 2) K) (h : Function.Injective (jets P w d)) :
    Function.Injective (jets (fun i => t.val *ᵥ P i) w d) := by
  have hle := finrank_ker_jets_mulVec_le t P w d
  rw [LinearMap.ker_eq_bot.mpr h, finrank_bot] at hle
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hle))

theorem jets_surjective_mulVec {P : ι → Plane K} {w : ι → ℕ} {d : ℕ}
    (t : GL (Fin 2) K) (h : Function.Surjective (jets P w d)) :
    Function.Surjective (jets (fun i => t.val *ᵥ P i) w d) := by
  let J := jets (fun i => t.val *ᵥ P i) w d
  have hle := finrank_ker_jets_mulVec_le t P w d
  have hd := (jets P w d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at hd
  have hr := J.finrank_range_add_finrank_ker
  let _ := FiniteDimensional.of_surjective (jets P w d) h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top]
  have hl := (LinearMap.range J).finrank_le
  change finrank K (LinearMap.ker J) ≤ _ at hle
  change finrank K (LinearMap.range J) = _
  omega

/-- On the top system a change of coordinates acts by inverse image under
the substitution on binary forms. -/
theorem topSystem_mulVec (t : GL (Fin 2) K) (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    topSystem (fun i => t.val *ᵥ P i) w d =
      (topSystem P w d).comap (linearSubstRep (Fin 2) K d (MulOpposite.op t.val)) := by
  ext g
  rw [Submodule.mem_comap, mem_topSystem, mem_topSystem]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨formsLinearSubst t.val d f, fun i => (hf i).linearSubst t.val, ?_⟩
    apply Subtype.ext
    rw [coe_linearSubstRep_apply]
    exact homogeneousComponent_linearSubst t.val d f.val
  · rintro ⟨f, hf, he⟩
    refine ⟨formsLinearSubst t⁻¹.val d f, fun i => ?_, ?_⟩
    · apply Vanishes.linearSubst t⁻¹.val
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hf i
    · have he' := congrArg (fun a : Grade K d => a.val) he
      simp only [topPart_apply, grade_val, coe_linearSubstRep_apply, MulOpposite.unop_op] at he'
      apply Subtype.ext
      change homogeneousComponent _ (linearSubst t⁻¹.val f.val) = g.val
      rw [homogeneousComponent_linearSubst, he', ← linearSubst_mul_apply, Units.mul_inv,
        linearSubst_one]
      rfl

/-- Moving the vertices of the square by an arbitrary invertible matrix. -/
def movedGrid (t : GL (Fin 2) K) (i : Fin 4) : Plane K := t.val *ᵥ fourGrid K i

theorem movedGrid_injective_le (t : GL (Fin 2) K) {m k : ℕ} (hk : k < 2*m) :
    Function.Injective (eqJets (movedGrid t) k m) :=
  jets_injective_mulVec t (fourGrid_injective_le K hk)

theorem movedGrid_injective (t : GL (Fin 2) K) {m : ℕ} (hm : 0 < m) :
    Function.Injective (eqJets (movedGrid t) (2*m-1) m) :=
  movedGrid_injective_le t (by omega)

theorem movedGrid_surjective (t : GL (Fin 2) K) (m : ℕ) :
    Function.Surjective (eqJets (movedGrid t) (2*m) m) :=
  jets_surjective_mulVec t (fourGrid_surjective K m)

theorem topSystem_movedGrid (t : GL (Fin 2) K) (m : ℕ) :
    topSystem (movedGrid t) (fun _ => m) (2*m) =
      (topSystem (fourGrid K) (fun _ => m) (2*m)).comap
        (linearSubstRep (Fin 2) K (2*m) (MulOpposite.op t.val)) :=
  topSystem_mulVec t _ _ _

end
end SHGH36
