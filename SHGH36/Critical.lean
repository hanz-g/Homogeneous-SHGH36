module

public import SHGH36.Jets
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Reduction to the two critical degrees by inclusion of the actual sources.
The lower critical degree includes equality of the two matrix dimensions. -/

namespace SHGH36
open MvPolynomial Module
noncomputable section

def Critical (n m r : ℕ) : Prop :=
  sections r ≤ n * length m ∧ n * length m < sections (r+1)

theorem length_succ (m : ℕ) : length (m+1) = length m + (m+1) := by
  simpa [length, Nat.add_comm] using Nat.choose_succ_succ (m+1) 1

theorem two_length (m : ℕ) : 2 * length m = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [length_succ, Nat.mul_add, ih]
    ring

theorem two_sections (d : ℕ) : 2 * sections d = (d+1)*(d+2) := two_length (d+1)

theorem sections_succ (d : ℕ) : sections (d+1) = sections d + (d+2) := length_succ (d+1)

theorem four_length (m : ℕ) : length (2*m) + m = 4 * length m := by
  have h : 2 * length (2*m) + 2*m = 4 * (2 * length m) := by
    rw [two_length, two_length]
    ring
  omega

variable {n m r d : ℕ}

theorem exists_critical (hn : 0 < n) (hm : 0 < m) : ∃ r, Critical n m r := by
  have hm' : 0 < length m := by
    have : 0 < m*(m+1) := Nat.mul_pos hm (by omega)
    rw [← two_length] at this
    omega
  have h0 : sections 0 ≤ n * length m :=
    show 1 ≤ _ from Nat.mul_pos hn hm'
  have hg (k : ℕ) : k < sections k := by
    have := two_sections k
    nlinarith
  let h : ∃ s, n * length m < sections s := ⟨_,hg _⟩
  have hs := Nat.find_spec h
  have hp : 0 < Nat.find h := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht] at hs
    omega
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hp]

theorem Critical.bounds (hc : Critical n m r) :
    (r+1)*(r+2) ≤ n*m*(m+1) ∧ n*m*(m+1) < (r+2)*(r+3) := by
  have h := hc.1
  have t := hc.2
  have h1 := two_sections r
  have h2 : 2 * sections (r+1) = (r+2)*(r+3) := two_sections (r+1)
  have e : n*m*(m+1) = 2*(n*length m) := by
    rw [Nat.mul_assoc, ← two_length]
    ring
  omega

theorem Critical.window (hc : Critical n m r) (hd : d = r ∨ d = r+1) :
    (d:ℝ)*(d+1) ≤ (n:ℝ)*m*(m+1) ∧ (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3) := by
  obtain ⟨hl,hu⟩ := hc.bounds
  have h : d*(d+1) ≤ n*m*(m+1) ∧ n*m*(m+1) < (d+2)*(d+3) := by
    constructor
    · exact (Nat.mul_le_mul (by omega : d ≤ r+1) (by omega : d+1 ≤ r+2)).trans hl
    · exact hu.trans_le (Nat.mul_le_mul (by omega) (by omega))
  exact_mod_cast h

variable {K : Type*} [Field K] {ι : Type*} {P : ι → Plane K} {w : ι → ℕ}

theorem forms_mono (K : Type*) [Field K] (hd : d ≤ r) :
    restrictTotalDegree (Fin 2) K d ≤ restrictTotalDegree (Fin 2) K r := by
  intro p hp
  exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans hd)

theorem injective_down (h : Function.Injective (jets P w r)) (hd : d ≤ r) :
    Function.Injective (jets P w d) := by
  intro f g he
  apply Submodule.inclusion_injective (forms_mono K hd)
  apply h
  funext i
  simpa only [jets_apply, Submodule.coe_inclusion] using congrFun he i

theorem surjective_up (h : Function.Surjective (jets P w r)) (hd : r ≤ d) :
    Function.Surjective (jets P w d) := by
  intro y
  obtain ⟨f, hf⟩ := h y
  refine ⟨Submodule.inclusion (forms_mono K hd) f, ?_⟩
  funext i
  simpa only [jets_apply, Submodule.coe_inclusion] using congrFun hf i

theorem Expected.injective {P : Fin n → Plane K} (h : Expected P d m)
    (hle : sections d ≤ n * length m) : Function.Injective (eqJets P d m) :=
  LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (h.trans (Nat.sub_eq_zero_of_le hle)))

theorem Expected.surjective {P : Fin n → Plane K} (h : Expected P d m)
    (hle : n * length m ≤ sections d) : Function.Surjective (eqJets P d m) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [(expected_iff_rank P d m).mp h, min_eq_right hle, dim_eqRows]

theorem of_critical {P : Fin n → Plane K} (hc : Critical n m r)
    (hl : Expected P r m) (hu : Expected P (r+1) m) (d : ℕ) : Expected P d m := by
  rcases Nat.lt_or_ge r d with hd | hd
  · exact expected_of_surjective (surjective_up (hu.surjective hc.2.le) hd)
  · exact expected_of_injective (injective_down (hl.injective hc.1) hd)

end
end SHGH36
