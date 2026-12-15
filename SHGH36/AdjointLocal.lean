module

public import SHGH36.BezoutJets
public import SHGH36.Submod

@[expose] public section

/-!
A local bound for the product pairing on plane jets. Split the order `w`
at the smaller of the order of a radical polynomial and `⌊(w+1)/2⌋`.
The multiples of that polynomial contribute the entire length of order
`w-2a` on the larger side of the split.
-/

namespace SHGH36
open Module MvPolynomial
noncomputable section

private lemma adjoint_length_aux (a v : ℕ) (ha : a ≤ v+1) :
    length a + length v = length (v-a) + a*(v+1) := by
  have h : 2*(length a + length v) = 2*(length (v-a) + a*(v+1)) := by
    rw [Nat.mul_add, Nat.mul_add, two_length, two_length, two_length]
    by_cases h : a ≤ v
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
    · rw [show a = v+1 by omega, show v-(v+1) = 0 by omega]
      ring
  omega

private lemma adjoint_length (m a : ℕ) (ha : a ≤ (m+1)/2) :
    length a + length (m-a) = length (m-a-a) + a*(m+1-a) := by
  rw [show m+1-a = m-a+1 by omega]
  exact adjoint_length_aux a (m-a) (by omega)

variable {K ι : Type*} [Field K] [Fintype ι] {P : ι → Plane K}
    {f : MvPolynomial (Fin 2) K} {r D : ℕ}

private lemma codim_jets_le (P : ι → Plane K) (A : Submodule K (Forms K D)) (v : ι → ℕ) :
    sections D + finrank K (A.map (jets P v D)) ≤
    finrank K ↥(A ⊔ LinearMap.ker (jets P v D)) + ∑ i, length (v i) := by
  have h₁ := (jets P v D).finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_le (LinearMap.range (jets P v D))
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.ker (jets P v D))
  have h₄ := finrank_map_add_finrank_inf_ker A (jets P v D)
  rw [dim_forms] at h₁
  rw [dim_rows] at h₂
  omega

omit [Fintype ι] in
/-- Detection of the multiplier up to order `w-2a`. At a point with positive
remaining order the truncation did not alter the multiplicity of `f`. -/
private lemma adjoint_mul_ker (w c a : ι → ℕ)
    (hc : ∀ i, f.orderAt (P i) = (c i : ℕ∞))
    (ha : ∀ i, a i = min (c i) ((w i+1)/2)) (hd : f.totalDegree + r = D) :
    LinearMap.ker ((jets P (w-a) D).comp (Bezout.mulForms f hd)) ≤
      LinearMap.ker (jets P (w-a-a) r) := by
  intro g hg
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, mem_system] at hg
  rw [mem_system]
  intro i
  have h := vanishes_iff_orderAt.mp (hg i)
  rw [Bezout.mulForms_apply, orderAt_mul, hc, Pi.sub_apply] at h
  rw [vanishes_iff_orderAt, Pi.sub_apply, Pi.sub_apply]
  by_cases hz : w i - a i - a i = 0
  · simp [hz]
  have he : c i + (w i - a i - a i) = w i - a i := by
    have := ha i
    omega
  rw [← he, Nat.cast_add] at h
  exact (ENat.add_le_add_iff_left (by simp)).mp h

private lemma adjoint_rank_lower (hf : f ≠ 0) (w c a : ι → ℕ)
    (hc : ∀ i, f.orderAt (P i) = (c i : ℕ∞))
    (ha : ∀ i, a i = min (c i) ((w i+1)/2)) (hd : f.totalDegree + r = D)
    (hs : Function.Surjective (jets P (w-a-a) r))
    (A : Submodule K (Forms K D)) (hA : Bezout.multiples f D ≤ A) :
    ∑ i, length ((w-a-a) i) ≤ finrank K (A.map (jets P (w-a) D)) := by
  let L := (jets P (w-a) D).comp (Bezout.mulForms f hd)
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (jets P (w-a-a) r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, dim_rows] at h₂
  have h₃ : finrank K L.ker ≤ finrank K (LinearMap.ker (jets P (w-a-a) r)) :=
    Submodule.finrank_mono (adjoint_mul_ker w c a hc ha hd)
  have h₄ : L.range ≤ A.map (jets P (w-a) D) := by
    unfold L
    rw [LinearMap.range_comp, Bezout.range_mulForms hf]
    exact Submodule.map_mono hA
  exact le_trans (by omega : _ ≤ finrank K L.range) (Submodule.finrank_mono h₄)

/-- The sum of the codimensions on the two sides of the split is bounded
by the sum of `aᵢ(wᵢ+1-aᵢ)`, including multiplicities truncated at half. -/
theorem adjoint_local (hf : f ≠ 0) (w c a : ι → ℕ)
    (hc : ∀ i, f.orderAt (P i) = (c i : ℕ∞))
    (ha : ∀ i, a i = min (c i) ((w i+1)/2))
    (hd : f.totalDegree + r = D) (hs : Function.Surjective (jets P (w-a-a) r))
    (A : Submodule K (Forms K D)) (hA : Bezout.multiples f D ≤ A) :
    2 * sections D ≤ finrank K ↥(A ⊔ LinearMap.ker (jets P a D)) +
      finrank K ↥(A ⊔ LinearMap.ker (jets P (w-a) D)) +
      (∑ i, a i * (w i + 1 - a i)) := by
  have he : (∑ i, length (a i)) + (∑ i, length ((w-a) i)) =
      (∑ i, length ((w-a-a) i)) + ∑ i, a i * (w i + 1 - a i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact adjoint_length (w i) (a i) ((ha i).le.trans (min_le_right _ _))
  have h₁ := codim_jets_le P A a
  have h₂ := codim_jets_le P A (w-a)
  have h₃ := adjoint_rank_lower hf w c a hc ha hd hs A hA
  omega

end
end SHGH36
