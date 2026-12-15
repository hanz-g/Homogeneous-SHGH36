module

public import SHGH36.RoeLargeAssembly

@[expose] public section

/-! Reduction in the large-point range. Divide the points into nine groups
as evenly as possible. If `length m ≤ 2 * (n / 9)`, adding the last point
to a larger group increases its transition degree by at most one. -/

namespace SHGH36
noncomputable section

namespace Roe
variable {n m k : ℕ}

/-- It suffices that all nine inner lengths fall between two triangular
numbers whose indices differ by two. -/
theorem of_transitions (a : Fin 9 → ℕ) (ha : n = ∑ i, a i)
    (h : ∀ i, Regular (a i) m)
    (hl : ∀ i, length k ≤ a i * length m)
    (hu : ∀ i, a i * length m < length (k + 2))
    (P : Fin n → Plane ℂ) (hP : VeryGeneral P) (d : ℕ) : Expected P d m := by
  have hex (i : Fin 9) : ∃ u, Cluster k m (a i) u := by
    rcases lt_or_ge (a i * length m) (length (k + 1)) with ht | ht
    · exact ⟨k, h i, le_rfl, Nat.le_succ _, hl i, ht⟩
    · exact ⟨k + 1, h i, Nat.le_succ _, le_rfl, ht, hu i⟩
  choose u hcl using hex
  exact nine_groups k m a u hcl ha P hP d

theorem exists_transition (T : ℕ) : ∃ k, length k ≤ T ∧ T < length (k + 1) := by
  have h : ∃ k, T < length (k + 1) := ⟨T, by rw [length_succ]; omega⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  by_cases hz : Nat.find h = 0
  · rw [hz]
    exact Nat.zero_le _
  have hm := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  rwa [Nat.sub_add_cancel (by omega), not_lt] at hm

theorem transition_width {a : ℕ} (hm : length m ≤ 2 * a)
    (hk : a * length m < length (k + 1)) :
    (a + 1) * length m < length (k + 2) := by
  have hu : length m ≤ k + 1 := by
    by_contra! ht
    have h := Nat.mul_le_mul ht.le (show k + 2 ≤ 2 * a by omega)
    rw [← two_length, Nat.mul_comm (length m), Nat.mul_assoc] at h
    omega
  rw [Nat.succ_mul, length_succ (k + 1)]
  omega

/-- The group sizes differ by at most one. Only the two smaller
interpolation problems with the same order of jets are needed. -/
theorem of_adjacent (hm : length m ≤ 2 * (n / 9))
    (hsmall : Regular (n / 9) m) (hlarge : Regular (n / 9 + 1) m)
    (P : Fin n → Plane ℂ) (hP : VeryGeneral P) (d : ℕ) : Expected P d m := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show n % 9 ≤ (Finset.univ : Finset (Fin 9)).card by simp; omega)
  let a (i : Fin 9) := n / 9 + if i ∈ S then 1 else 0
  have ha : n = ∑ i, a i := by
    simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hS, mul_one]
    omega
  have hb (i : Fin 9) : a i = n / 9 ∨ a i = n / 9 + 1 := by
    by_cases hi : i ∈ S <;> simp [a, hi]
  obtain ⟨k, hk, hk'⟩ := exists_transition (n / 9 * length m)
  apply of_transitions (k := k) a ha _ _ _ P hP d
  · intro i
    rcases hb i with hi | hi <;> rw [hi] <;> assumption
  · intro i
    exact hk.trans (Nat.mul_le_mul_right _ (by have := hb i; omega))
  · intro i
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by have := hb i; omega))
      (transition_width hm hk')

theorem width_of_roe (hn : 36 ≤ n) (hm : 4 * m ^ 2 ≤ n) :
    length m ≤ 2 * (n / 9) := by
  have h9 : 4 * m ^ 2 ≤ 9 * (n / 9) + 8 := by omega
  have ht := two_length m
  by_cases h : m ≤ 2
  · have h' := Nat.mul_le_mul h (show m + 1 ≤ 3 by omega)
    omega
  have h' : 3 ≤ m := by omega
  have hsq := Nat.mul_le_mul_left m h'
  nlinarith only [hsq, h', h9, ht]

end Roe

/-- The large-point range of Roé's theorem reduces to smaller point counts
by nine clusters with the same multiplicity. This is the strong-induction
step for homogeneous interpolation at `n ≥ 324`, `4m² ≤ n`. -/
theorem roe_large {n m : ℕ} (hn : 324 ≤ n) (hm : 4 * m ^ 2 ≤ n)
    (ih : ∀ a : ℕ, 36 ≤ a → a < n →
      ∀ P : Fin a → Plane ℂ, VeryGeneral P → ∀ d, Expected P d m)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d : ℕ) : Expected P d m := by
  have h (a : ℕ) (ha : 36 ≤ a) (han : a < n) : Roe.Regular a m := by
    obtain ⟨Q, hQ⟩ := exists_veryGeneral (Fin a)
    exact ⟨Q, ih a ha han Q hQ⟩
  exact Roe.of_adjacent (Roe.width_of_roe (by omega) hm) (h _ (by omega) (by omega))
    (h _ (by omega) (by omega)) P hp d

end
end SHGH36
