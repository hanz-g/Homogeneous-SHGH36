module

public import SHGH36.Critical
public import SHGH36.Order

@[expose] public section

/-! A nonzero form of degree at most d yields a copy of every space of
multipliers of degree at most k in the system of degree at most d+k.
For k=1 this replaces the large witness matrices in the 45-point case. -/

namespace SHGH36
open Module MvPolynomial
noncomputable section

variable {ι K : Type*} [Field K] {P : ι → Plane K} {w : ι → ℕ} {d k m n : ℕ}

theorem not_inj_iff {P : ι → Plane K} {w : ι → ℕ} {d : ℕ} :
    ¬ Function.Injective (jets P w d) ↔
      ∃ f : Forms K d, f ≠ 0 ∧ ∀ i, Vanishes (P i) (w i) f.val := by
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff]
  simp only [mem_system, and_comm]

theorem system_growth (h : ¬ Function.Injective (jets P w d)) (k : ℕ) :
    sections k ≤ finrank K (LinearMap.ker (jets P w (d+k))) := by
  obtain ⟨f,hf,hf0⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp h)
  have hfn : f.val ≠ 0 := fun he => hf0 (Subtype.ext he)
  let m : Forms K k →ₗ[K] Forms K (d+k) :=
    ((LinearMap.mulRight K f.val).comp (restrictTotalDegree _ K k).subtype).codRestrict _
      (fun g => (mem_restrictTotalDegree _ _ _).mpr <| by
        change (g.val * f.val).totalDegree ≤ d+k
        rw [mul_comm]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add
          ((mem_restrictTotalDegree _ _ _).mp f.property)
          ((mem_restrictTotalDegree _ _ _).mp g.property)))
  let t := m.codRestrict (LinearMap.ker (jets P w (d+k))) fun g =>
    mem_system_iff_ideal.mpr ((fatIdeal P w).mul_mem_left g.val (mem_system_iff_ideal.mp hf))
  have ht : Function.Injective t := by
    intro f₁ f₂ he
    exact Subtype.ext (mul_right_cancel₀ hfn (congrArg
      (fun x : LinearMap.ker (jets P w (d+k)) => x.val.val) he))
  rw [← dim_forms K k]
  exact LinearMap.finrank_le_finrank_of_injective ht

theorem lower_of_small_upper {P : Fin n → Plane K}
    (hu : Expected P (d+1) m) (h : sections (d+1) ≤ n * length m + 2) :
    Function.Injective (eqJets P d m) := by
  by_contra hn
  have hg : 3 ≤ Hilbert P (d+1) m := system_growth hn 1
  rw [show Hilbert P (d+1) m = _ from hu] at hg
  omega

end
end SHGH36
