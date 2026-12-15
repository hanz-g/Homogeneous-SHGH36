module

public import SHGH36.ValuationInput
public import SHGH36.ValuationCluster
public import SHGH36.ValuationCollision
public import SHGH36.Reindex

@[expose] public section

/-! The equal-residual-order case of the weighted inequality in §2.

The sole valuative input is the monomial Nagata bound. We use a single
weighted collision of all b+e points in a polynomial chart. The explicit
test configuration in ValuationCluster also works for e greater than 5. -/

namespace SHGH36

/-- Apply weighted collision to the explicit separated configuration
and test the resulting form against the strict valuative bound. -/
theorem weighted_equal_of_ne_one {b e d μ : ℕ} (he : e ≠ 1)
    (hv : ValuativeNagata (4 * b + e)) (hd : 0 < d)
    (P : Fin b ⊕ Fin e → Plane ℂ) (hp : VeryGeneral P) (a : Fin b → ℕ)
    (hn : ¬ Function.Injective (jets P (Sum.elim a (fun _ => μ)) d)) :
    2 * (total a : ℝ) + (e : ℝ) * μ < (d : ℝ) * Real.sqrt (4 * b + e : ℕ) := by
  obtain ⟨φ, hφ⟩ := hv d hd
  obtain ⟨Q, hQ⟩ := Weighted.exists_cluster (K := ℂ) he a μ
  obtain ⟨f, hf, hf'⟩ := Weighted.collision Q (Sum.elim a (fun _ => μ))
    (Weighted.weights (4 * b + e)) φ hQ (d := d) (fun _ h => hn (hp.injective h))
  obtain ⟨α, hα, hlt⟩ := hφ f hf
  have hle := hf' α hα
  rw [Weighted.weight_eq] at hle
  have hbound := (Nat.cast_le (α := ℝ) |>.mpr hle).trans_lt hlt
  push_cast at hbound ⊢
  linarith only [hbound]

/-- The three nonempty residual configurations in the weighted nef
proposition. Unrestricted multiplicities at the first b points are allowed. -/
theorem weighted_equal {b e d μ : ℕ} (he : e = 2 ∨ e = 3 ∨ e = 5)
    (hv : ValuativeNagata (4 * b + e)) (hd : 0 < d)
    (P : Fin b ⊕ Fin e → Plane ℂ) (hp : VeryGeneral P) (a : Fin b → ℕ)
    (hn : ¬ Function.Injective (jets P (Sum.elim a (fun _ => μ)) d)) :
    2 * (total a : ℝ) + (e : ℝ) * μ < (d : ℝ) * Real.sqrt (4 * b + e : ℕ) :=
  weighted_equal_of_ne_one (by omega) hv hd P hp a hn

/-- Without residual points the same chart gives the ordinary Nagata
inequality for arbitrary orders at the b points. -/
theorem weighted_zero {b d : ℕ} (hv : ValuativeNagata (4 * b)) (hd : 0 < d)
    (P : Fin b → Plane ℂ) (hp : VeryGeneral P) (a : Fin b → ℕ)
    (hn : ¬ Function.Injective (jets P a d)) :
    2 * (total a : ℝ) < (d : ℝ) * Real.sqrt (4 * b : ℕ) := by
  let σ := Equiv.sumEmpty (Fin b) (Fin 0)
  have ha : Sum.elim a (fun _ : Fin 0 => 0) = a ∘ σ := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have hn' : ¬ Function.Injective (jets (P ∘ σ) (Sum.elim a (fun _ => 0)) d) := by
    rw [ha, ← LinearMap.ker_eq_bot, ker_reindex, LinearMap.ker_eq_bot]
    exact hn
  simpa using weighted_equal_of_ne_one (e := 0) (by decide) hv hd (P ∘ σ)
    (hp.reindex σ σ.injective) a hn'

end SHGH36
