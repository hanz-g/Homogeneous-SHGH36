module

public import SHGH36.Order

@[expose] public section

/-! An elementary unisolvence test at the torus point (1,1).
The operator Xᵢ∂ᵢ − a kills one line of monomials and lowers the
vanishing order by at most one. We use it for axis-parallel lines
in a diagram of lattice exponents. -/

namespace SHGH36.Diagram
open MvPolynomial
noncomputable section

abbrev Poly := MvPolynomial (Fin 2) ℂ

def eraseLine (i : Fin 2) (a : ℕ) (f : Poly) : Poly :=
  X i * pderiv i f - C (a : ℂ) * f

theorem coeff_eraseLine (i : Fin 2) (a : ℕ) (f : Poly) (α : Exp2) :
    (eraseLine i a f).coeff α = ((α i : ℂ) - a) * f.coeff α := by
  rw [eraseLine, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul,
    coeff_X_mul', sub_mul]
  by_cases h : 1 ≤ α i
  · have h' := Finsupp.single_le_iff.mpr h
    rw [ite_eq_left (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt h)), coeff_pderiv, tsub_add_cancel_of_le h',
      Finsupp.tsub_apply, Finsupp.single_eq_same, mul_comm (f.coeff α)]
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Nat.sub_add_cancel h]
  · have hz : α i = 0 := by omega
    simp [hz]

theorem mem_eraseLine {i : Fin 2} {a : ℕ} {f : Poly} {α : Exp2} :
    α ∈ (eraseLine i a f).support ↔ α i ≠ a ∧ α ∈ f.support := by
  simp [mem_support_iff, coeff_eraseLine, sub_ne_zero]

theorem vanish_eraseLine {m : ℕ} {f : Poly} (h : Vanishes 1 (m+1) f)
    (i : Fin 2) (a : ℕ) : Vanishes 1 m (eraseLine i a f) := by
  have hd : Vanishes 1 m (pderiv i f) := by
    rw [vanishes_iff_orderAt, Nat.cast_add, Nat.cast_one, succ_le_orderAt_iff] at h
    exact vanishes_iff_orderAt.mpr (h.2 i)
  rw [eraseLine, vanishes_iff_mem_pow]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (vanishes_iff_mem_pow.mp hd))
    (Ideal.mul_mem_left _ _ (vanishes_iff_mem_pow.mp (h.mono (Nat.le_succ _))))

/-- No coefficient in the support can be separated from all the others
by fewer lines than the prescribed order. -/
theorem no_separator {m : ℕ} {f : Poly} {α : Exp2} (h : Vanishes 1 m f)
    (hα : α ∈ f.support) (L : List (Fin 2 × ℕ)) (hlen : L.length < m)
    (hoff : ∀ p ∈ L, α p.1 ≠ p.2)
    (hcover : ∀ β ∈ f.support, β ≠ α → ∃ p ∈ L, β p.1 = p.2) : False := by
  induction L generalizing m f with
  | nil =>
    have hzero : eval 1 f = 0 := by
      have hx := h 0 (by simpa using hlen)
      rwa [← constantCoeff_eq, constantCoeff_taylor] at hx
    rw [f.as_sum, map_sum, Finset.sum_eq_single_of_mem α hα] at hzero
    · exact (mem_support_iff.mp hα) (by simpa [eval_monomial] using hzero)
    · intro β hβ hn
      obtain ⟨p,hp,_⟩ := hcover β hβ hn
      exact (List.not_mem_nil hp).elim
  | cons p L ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hα' : α ∈ (eraseLine p.1 p.2 f).support :=
        mem_eraseLine.mpr ⟨hoff p List.mem_cons_self, hα⟩
      refine ih (vanish_eraseLine h _ _) hα' (by simpa using hlen)
        (fun q hq => hoff q (List.mem_cons_of_mem _ hq)) ?_
      intro β hβ hn
      obtain ⟨hne, hm⟩ := mem_eraseLine.mp hβ
      obtain ⟨q, hq, he⟩ := hcover β hm hn
      exact ⟨q,(List.mem_cons.mp hq).resolve_left (fun eq => hne (eq ▸ he)),he⟩

theorem no_grid_separator {m : ℕ} {f : Poly} {α : Exp2} (h : Vanishes 1 m f)
    (hα : α ∈ f.support) (i j : Fin 2) (s t : Finset ℕ)
    (hc : s.card + t.card < m) (hi : α i ∉ s) (hj : α j ∉ t)
    (hcover : ∀ β ∈ f.support, β ≠ α → β i ∈ s ∨ β j ∈ t) : False := by
  apply no_separator h hα (s.toList.map (Prod.mk i) ++ t.toList.map (Prod.mk j)) (by simpa)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact fun he => hi (he ▸ (Finset.mem_toList.mp ha))
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact fun he => hj (he ▸ (Finset.mem_toList.mp ha))
  · intro β hβ hne
    rcases hcover β hβ hne with h | h
    · exact ⟨(i, β i), List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨_, Finset.mem_toList.mpr h, rfl⟩)), rfl⟩
    · exact ⟨(j, β j), List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_, Finset.mem_toList.mpr h, rfl⟩)), rfl⟩

end
end SHGH36.Diagram
