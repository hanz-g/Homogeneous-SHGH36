module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Multiplicity sums and the Cauchy–Schwarz lower bound on their squares. -/

namespace SHGH36
open Finset
noncomputable section

def squares {r : ℕ} (a : Fin r → ℕ) : ℝ := ∑ i, (a i : ℝ)^2

def total {r : ℕ} (a : Fin r → ℕ) : ℕ := ∑ i, a i

lemma cauchy {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) :
    (total a:ℝ)^2 / r ≤ squares a := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => (a i : ℝ)) (fun _ => (1:ℝ))
  rw [div_le_iff₀ (by positivity : 0 < (r:ℝ))]
  simpa [total, squares] using h

end
end SHGH36
