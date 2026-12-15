module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Independent quotients of a symmetric family of coordinates

We work in the ambient vector space of sections. The submodule `U` can be
the kernel of the lower jets, and `h i` the top homogeneous part at point
`i`. A quotient in coordinate `i` is specified by its kernel `W i t`.
The parameter `t` is chosen independently for each coordinate.

The iteration below computes the final kernel dimension even without
symmetry. Symmetry makes the maximum in this formula occur at an endpoint.
-/

namespace SHGH36

open Module

noncomputable section

variable {K V B ι T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B]

/-- The common kernel of the coordinates indexed by `J`. -/
def coordKer (h : ι → V →ₗ[K] B) (J : Finset ι) : Submodule K V :=
  ⨅ i ∈ J, LinearMap.ker (h i)

@[simp] theorem mem_coordKer {h : ι → V →ₗ[K] B} {J : Finset ι} {v : V} :
    v ∈ coordKer h J ↔ ∀ i ∈ J, h i v = 0 := by
  simp [coordKer, Submodule.mem_iInf]

@[simp] theorem coordKer_empty (h : ι → V →ₗ[K] B) : coordKer h ∅ = ⊤ := by
  simp [coordKer]

theorem coordKer_insert [DecidableEq ι] (h : ι → V →ₗ[K] B) (i : ι) (J : Finset ι) :
    coordKer h (insert i J) = LinearMap.ker (h i) ⊓ coordKer h J :=
  Finset.iInf_insert _ _ _

theorem coordKer_union [DecidableEq ι] (h : ι → V →ₗ[K] B) (I J : Finset ι) :
    coordKer h (I ∪ J) = coordKer h I ⊓ coordKer h J :=
  Finset.iInf_union

theorem coordKer_antitone (h : ι → V →ₗ[K] B) : Antitone (coordKer h) :=
  fun _ _ hIJ => biInf_mono fun _ hi => hIJ hi

variable [FiniteDimensional K V]

/-- Rank-nullity on the subspace `X`, with both kernels in the ambient space. -/
theorem finrank_map_add_finrank_inf_ker (X : Submodule K V) (f : V →ₗ[K] B) :
    finrank K (X.map f) + finrank K ↥(X ⊓ f.ker) = finrank K X := by
  have hr := (f.comp X.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq X, Submodule.map_comap_subtype] at hr
  exact hr

/-- One transverse quotient cuts by `a` conditions unless the whole image of
`X` in the coordinate has dimension smaller than `a`. -/
theorem finrank_inf_comap_of_transverse (X : Submodule K V) (f : V →ₗ[K] B)
    (W : Submodule K B) (a : ℕ)
    (hw : finrank K ↥(X.map f ⊓ W) = finrank K (X.map f) - a) :
    finrank K ↥(X ⊓ W.comap f) =
      max (finrank K X - a) (finrank K ↥(X ⊓ f.ker)) := by
  have h₁ := finrank_map_add_finrank_inf_ker X f
  have h₂ := finrank_map_add_finrank_inf_ker (X ⊓ W.comap f) f
  rw [← Submodule.map_inf_eq_map_inf_comap, hw, inf_assoc,
    inf_eq_right.mpr (LinearMap.ker_le_comap f)] at h₂
  omega

/-- Submodularity of projection ranks, in the dual form of supermodularity
of the dimensions of the kernels. -/
theorem coordKer_supermodular [DecidableEq ι] (U : Submodule K V)
    (h : ι → V →ₗ[K] B) (I J : Finset ι) :
    finrank K ↥(U ⊓ coordKer h I) + finrank K ↥(U ⊓ coordKer h J) ≤
      finrank K ↥(U ⊓ coordKer h (I ∩ J)) + finrank K ↥(U ⊓ coordKer h (I ∪ J)) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, coordKer_union,
    inf_inf_distrib_left U (coordKer h I) (coordKer h J)]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le
    (inf_le_inf_left _ (coordKer_antitone h Finset.inter_subset_left))
    (inf_le_inf_left _ (coordKer_antitone h Finset.inter_subset_right)))) _

/-- A symmetric supermodular function on the Boolean lattice reaches its
maximum at the empty or the full set. Among maximizers choose a largest one.
If nonempty, permuting one element and taking the union forces it to be full. -/
theorem symmetric_supermodular_le [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℕ)
    (hsym : ∀ I J : Finset ι, I.card = J.card → f I = f J)
    (hmod : ∀ I J, f I + f J ≤ f (I ∩ J) + f (I ∪ J)) (S : Finset ι) :
    f S ≤ max (f ∅) (f Finset.univ) := by
  obtain ⟨I, _, hI⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  let M := Finset.univ.filter fun J => f J = f I
  have hM : ∀ J, J ∈ M ↔ f J = f I := by simp [M]
  obtain ⟨J, hJ, hmax⟩ := M.exists_max_image Finset.card ⟨I, (hM I).mpr rfl⟩
  have hj := (hM J).mp hJ
  have hb (A : Finset ι) : f A ≤ f J := (hI A (Finset.mem_univ _)).trans_eq hj.symm
  refine (hb S).trans ?_
  by_cases he : J = ∅
  · rw [he]
    exact le_max_left _ _
  have hu : J = Finset.univ := by
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp he
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    by_contra hj'
    let L := insert j (J.erase i)
    have hc : L.card = J.card :=
      (Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.erase_subset i J) hj')).trans
        (Finset.card_erase_add_one hi)
    have hmem : J ∪ L ∈ M := by
      apply (hM _).mpr
      have := hsym L J hc
      have := hmod J L
      have := hb (J ∩ L)
      have := hb (J ∪ L)
      omega
    have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hmem)
    exact hj' (heq.symm ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self j (J.erase i))))
  rw [hu]
  exact le_max_right _ _

/-- The two endpoint bounds suffice at every projection. Adding a multiple
of cardinality preserves supermodularity. -/
theorem coordKer_bound [Fintype ι] (U : Submodule K V) (h : ι → V →ₗ[K] B)
    (a : ℕ) (hzero : U ⊓ coordKer h Finset.univ = ⊥)
    (hsym : ∀ I J : Finset ι, I.card = J.card →
      finrank K ↥(U ⊓ coordKer h I) = finrank K ↥(U ⊓ coordKer h J)) (S : Finset ι) :
    finrank K ↥(U ⊓ coordKer h S) + S.card * a ≤ max (finrank K U) (Fintype.card ι * a) := by
  classical
  let f (J : Finset ι) := finrank K ↥(U ⊓ coordKer h J) + J.card * a
  have h₁ : ∀ I J : Finset ι, I.card = J.card → f I = f J := by
    intro I J hc
    unfold f
    rw [hsym I J hc, hc]
  have h₂ : ∀ I J, f I + f J ≤ f (I ∩ J) + f (I ∪ J) := by
    intro I J
    have hc := congrArg (· * a) (Finset.card_union_add_card_inter I J)
    simp only [Nat.add_mul] at hc
    have := coordKer_supermodular U h I J
    unfold f
    omega
  have hbound := symmetric_supermodular_le f h₁ h₂ S
  unfold f at hbound
  rw [coordKer_empty, inf_top_eq, hzero, finrank_bot] at hbound
  simpa using hbound

omit [FiniteDimensional K V] in
private theorem inf_update [DecidableEq ι] (h : ι → V →ₗ[K] B)
    (W : ι → T → Submodule K B) (t : ι → T) (i : ι) (u : T) (R : Finset ι) (hi : i ∉ R) :
    (⨅ j ∈ insert i R, (W j (Function.update t i u j)).comap (h j)) =
      (W i u).comap (h i) ⊓ ⨅ j ∈ R, (W j (t j)).comap (h j) := by
  rw [Finset.iInf_insert, Function.update_self]
  congr 1
  apply iInf_congr
  intro j
  apply iInf_congr
  intro hj
  rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

private theorem forall_subset_insert [DecidableEq ι] (i : ι) (R : Finset ι)
    (P : Finset ι → Prop) :
    (∀ J ⊆ insert i R, P J) ↔ ∀ J ⊆ R, P J ∧ P (insert i J) := by
  constructor
  · intro hp J hJ
    exact ⟨hp J (hJ.trans (Finset.subset_insert _ _)), hp _ (Finset.insert_subset_insert i hJ)⟩
  · intro hp J hJ
    by_cases hj : i ∈ J
    · simpa only [Finset.insert_erase hj] using (hp _ (Finset.subset_insert_iff.mp hJ)).2
    · exact (hp J ((Finset.subset_insert_iff_of_notMem hj).mp hJ)).1

/-- The exact formula for independent choices of the quotients on `R`, in
terms of all projections on subsets `J ⊆ R`. We express the dimension as
the least `m` satisfying the inequalities, avoiding truncated subtraction. -/
theorem exists_quotient_kernel_formula (U : Submodule K V) (h : ι → V →ₗ[K] B)
    (W : ι → T → Submodule K B) (a : ℕ)
    (hgen : ∀ i (S : Finset (Submodule K B)), ∃ t, ∀ A ∈ S,
      finrank K ↥(A ⊓ W i t) = finrank K A - a) (R : Finset ι) :
    ∃ t : ι → T, ∀ m : ℕ,
      finrank K ↥(U ⊓ ⨅ i ∈ R, (W i (t i)).comap (h i)) ≤ m ↔
        ∀ J ⊆ R, finrank K ↥(U ⊓ coordKer h J) + J.card * a ≤ m + R.card * a := by
  classical
  induction R using Finset.induction_on generalizing U with
  | empty =>
    let t (i : ι) := (hgen i ∅).choose
    refine ⟨t, fun m => ?_⟩
    have hbot : (⨅ i ∈ (∅ : Finset ι), (W i (t i)).comap (h i)) = ⊤ := by simp
    simp
    rw [hbot, coordKer_empty]
  | @insert i R hi ih =>
    -- Only finitely many subspaces are tested in the current coordinate.
    let X (J : Finset ι) := U ⊓ coordKer h J
    let A (J : Finset ι) := (X J).map (h i)
    obtain ⟨u, hu⟩ := hgen i (R.powerset.image A)
    let C := (W i u).comap (h i)
    obtain ⟨t, ht⟩ := ih (U ⊓ C)
    refine ⟨Function.update t i u, fun m => ?_⟩
    rw [inf_update h W t i u R hi, ← inf_assoc, ht, forall_subset_insert]
    apply forall_congr'
    intro J
    apply forall_congr'
    intro hJ
    have huJ := hu (A J) (Finset.mem_image.mpr ⟨J, Finset.mem_powerset.mpr hJ, rfl⟩)
    have heq := finrank_inf_comap_of_transverse (X J) (h i) (W i u) a huJ
    have hx : U ⊓ C ⊓ coordKer h J = X J ⊓ (W i u).comap (h i) :=
      inf_right_comm _ _ _
    have hy : U ⊓ coordKer h (insert i J) = X J ⊓ (h i).ker := by
      rw [coordKer_insert, ← inf_assoc, inf_right_comm]
    rw [hx, heq, hy, Finset.card_insert_of_notMem hi,
      Finset.card_insert_of_notMem (Finset.notMem_mono hJ hi), Nat.add_mul, Nat.add_mul]
    have := Nat.mul_le_mul_right a (Finset.card_le_card hJ)
    change _ ↔ finrank K (X J) + J.card * a ≤ _ ∧ _
    omega

/-- The symmetric projection lemma for independent quotient conditions.
The lower constraints have kernel `U`. The full coordinates separate its
points, and every family of projections of the same size has the same
kernel dimension. Then suitable independent quotient conditions of common
codimension `a` cut `U` to its expected dimension. -/
theorem submod_glue [Fintype ι] (U : Submodule K V) (h : ι → V →ₗ[K] B)
    (W : ι → T → Submodule K B) (a : ℕ)
    (hzero : U ⊓ coordKer h Finset.univ = ⊥)
    (hsym : ∀ I J : Finset ι, I.card = J.card →
      finrank K ↥(U ⊓ coordKer h I) = finrank K ↥(U ⊓ coordKer h J))
    (hgen : ∀ i (S : Finset (Submodule K B)), ∃ t, ∀ A ∈ S,
      finrank K ↥(A ⊓ W i t) = finrank K A - a) :
    ∃ t : ι → T, finrank K ↥(U ⊓ ⨅ i, (W i (t i)).comap (h i)) =
      finrank K U - Fintype.card ι * a := by
  obtain ⟨t, ht⟩ := exists_quotient_kernel_formula U h W a hgen Finset.univ
  refine ⟨t, eq_of_forall_ge_iff fun m => ?_⟩
  have hall : (⨅ i ∈ Finset.univ, (W i (t i)).comap (h i)) =
      ⨅ i, (W i (t i)).comap (h i) := by simp
  rw [← hall, ht, Finset.card_univ]
  constructor
  · intro H
    have := H ∅ (Finset.empty_subset _)
    rw [coordKer_empty, inf_top_eq, Finset.card_empty, Nat.zero_mul] at this
    omega
  · intro hm J _
    refine (coordKer_bound U h a hzero hsym J).trans ?_
    omega

end
end SHGH36
