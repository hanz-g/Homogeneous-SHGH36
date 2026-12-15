module

public import SHGH36.RoeLargeCluster
public import SHGH36.TransferRank

@[expose] public section

/-! Assemble nine clusters. The transition orders of all the clusters lie
in two consecutive grades. Each branch of the single-cluster inequality
is then paid for by the same linear estimate on the nine-centre system. -/

namespace SHGH36.Roe
open Module
noncomputable section

variable {n a m k u : ℕ}

/-- A cluster whose transition in the Hilbert function occurs at `u`.
All nine transition orders lie in the consecutive pair `k, k+1`. -/
structure Cluster (k m a u : ℕ) : Prop where
  regular : Regular a m
  lower : k ≤ u
  upper : u ≤ k + 1
  left : length u ≤ a * length m
  right : a * length m < length (u + 1)

theorem Cluster.lower_length (h : Cluster k m a u) :
    length u + length k = (k + 1) * u := by
  have he := two_length k
  rw [Nat.mul_comm k] at he
  have hl := h.lower
  have hu := h.upper
  rcases (show u = k ∨ u = k + 1 by omega) with rfl | rfl
  · omega
  · rw [length_succ, Nat.mul_succ (k + 1) k]
    omega

theorem Cluster.upper_length (h : Cluster k m a u) :
    a * length m + length k ≤ (k + 1) * (u + 1) := by
  have hr := h.right
  rw [length_succ] at hr
  rw [Nat.mul_succ, ← h.lower_length]
  have := h.upper
  omega

private theorem sum_fill {w : Fin 9 → ℕ} {i : Fin 9} (hw : w i = 0) (v : ℕ) :
    ∑ j, Function.update w i v j = (∑ j, w j) + v := by
  have h (j : Fin 9) : Function.update w i v j = w j + (if i = j then v else 0) := by
    by_cases hij : i = j
    · subst j
      simp [hw]
    · simp [Function.update_of_ne (Ne.symm hij), hij]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

/-- The vacant slots `I` have order zero. The remaining homogeneous points
are exactly the ones assigned to those slots. Processing a slot uses two
instances of the induction hypothesis with different orders at that slot. -/
theorem assemble (k m d : ℕ) (a u : Fin 9 → ℕ)
    (h : ∀ i, Cluster k m (a i) (u i))
    (I : Finset (Fin 9)) (w : Fin 9 → ℕ)
    (hv : ∀ i ∈ I, w i = 0) (hf : ∀ i ∉ I, k ≤ w i)
    (s : ℕ) (hs : s = ∑ i ∈ I, a i)
    (P : Fin 9 ⊕ Fin s → Plane ℂ) (hP : VeryGeneral P) :
    nullity P (mixed s w m) d ≤ sections d + 9 * length k -
      ((k + 1) * (∑ i, w i) + ∑ i ∈ I, (a i * length m + length k)) := by
  induction I using Finset.induction_on generalizing w s with
  | empty =>
    rw [Finset.sum_empty] at hs
    subst s
    rw [Finset.sum_empty, Nat.add_zero]
    have h₀ : LinearMap.ker (jets P (mixed 0 w m) d) ≤
        LinearMap.ker (jets (P ∘ Sum.inl) w d) :=
      fun _ hx => mem_system.mpr fun i => mem_system.mp hx (.inl i)
    exact (Submodule.finrank_mono h₀).trans
      (nine_total _ (hP.reindex Sum.inl Sum.inl_injective) k d w (fun i => hf i (by simp)))
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at hs ⊢
    subst s
    obtain ⟨T, hT⟩ := exists_veryGeneral (Fin 9 ⊕ Fin (∑ j ∈ I, a j))
    have h0 := hv i (Finset.mem_insert_self ..)
    have next (v : ℕ) (hkv : k ≤ v) :
        nullity T (mixed _ (Function.update w i v) m) d ≤ sections d + 9 * length k -
          ((k + 1) * ((∑ j, w j) + v) + ∑ j ∈ I, (a j * length m + length k)) := by
      rw [← sum_fill h0 v]
      refine ih _ ?_ ?_ _ rfl T hT
      · intro j hj
        have hji : j ≠ i := fun he => hi (he ▸ hj)
        rw [Function.update_of_ne hji]
        exact hv j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst j
          rwa [Function.update_self]
        rw [Function.update_of_ne hji]
        exact hf j (by simp [hji, hj])
    have hc := h i
    refine (cluster hP T w i h0 hc.regular hc.left hc.right d).trans (max_le ?_ ?_)
    · have lo := next (u i) hc.lower
      rw [Nat.mul_add (k + 1), ← hc.lower_length] at lo
      have := hc.left
      omega
    · have up := next (u i + 1) (Nat.le_succ_of_le hc.lower)
      rw [Nat.mul_add (k + 1)] at up
      have := hc.upper_length
      omega

/-- Nine clusters of nearly equal transition orders give interpolation
in all degrees for the combined tuple. -/
theorem nine_groups {n : ℕ} (k m : ℕ) (a u : Fin 9 → ℕ)
    (h : ∀ i, Cluster k m (a i) (u i)) (ha : n = ∑ i, a i)
    (P : Fin n → Plane ℂ) (hP : VeryGeneral P) (d : ℕ) : Expected P d m := by
  obtain ⟨T, hT⟩ := exists_veryGeneral (Fin 9 ⊕ Fin n)
  have h₀ : LinearMap.ker (eqJets (T ∘ Sum.inr) d m) ≤
      LinearMap.ker (jets T (mixed n (fun _ => 0) m) d) := by
    intro f hf
    apply mem_system.mpr
    rintro (i | i)
    · exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    · exact mem_system.mp hf i
  have hb := assemble k m d a u h Finset.univ (fun _ => 0) (by simp) (by simp) n ha T hT
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, Nat.mul_zero, zero_add,
    ← Finset.sum_mul, ← ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hb
  apply expected_of_hilbert_le
  refine (hP.hilbert_le (T ∘ Sum.inr) d m).trans ((Submodule.finrank_mono h₀).trans ?_)
  exact hb.trans (by omega)

end
end SHGH36.Roe
