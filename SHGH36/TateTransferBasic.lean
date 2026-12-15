module

public import SHGH36.ValuationInput

@[expose] public section

namespace SHGH36.Tate
open MvPolynomial

/-- A polynomial chart whose coefficients of weight below `K` detect all
nonzero affine forms of degree at most `3*h`. Variable 0 is the first
parameter (weight 4), and variable 1 the second (weight `n`). -/
def Chart (L : Type*) [Field L] (n h K : ℕ) : Prop :=
  ∃ Φ : Fin 2 → MvPolynomial (Fin 2) L,
    ∀ f : Forms L (3*h), f ≠ 0 → ∃ α : Exp2, (aeval Φ f.val).coeff α ≠ 0 ∧
      4 * α 0 + n * α 1 < K

end SHGH36.Tate
