module

public import SHGH36.Jets
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace SHGH36
open MvPolynomial

/-- The plane valuative Nagata bound in the only form needed here.
For each degree it suffices to take polynomial representatives of the
finite jets of the local parametrization. The coefficient witness is the
strict bound on the monomial valuation with weights (4,n). -/
def ValuativeNagata (n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ Φ : Fin 2 → MvPolynomial (Fin 2) ℂ,
    ∀ f : Forms ℂ d, f ≠ 0 → ∃ α : Exp2, (aeval Φ f.val).coeff α ≠ 0 ∧
      ((4 * α 0 + n * α 1 : ℕ) : ℝ) < 2 * (d : ℝ) * Real.sqrt n

end SHGH36
