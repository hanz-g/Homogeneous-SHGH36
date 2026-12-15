module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-!
# Formal coefficients of theta series

The deformation variable belongs to a formal power series ring. Its
coefficients are Laurent polynomials in the Fourier variable, so both
positive and negative Fourier frequencies are allowed.
-/

noncomputable section

namespace SHGH36.Tate

/-- Scalars of the formal deformation. -/
abbrev Base := PowerSeries ℂ

/-- Fourier expansions with coefficients formal in the deformation variable. -/
abbrev Fourier := PowerSeries (LaurentPolynomial ℂ)

/-- Include scalar series as series of constant Laurent polynomials. -/
def lift : Base →+* Fourier := PowerSeries.map LaurentPolynomial.C

theorem coeff_lift (x : Base) (n : ℕ) :
    PowerSeries.coeff n (lift x) = LaurentPolynomial.C (PowerSeries.coeff n x) :=
  PowerSeries.coeff_map _ _ _

@[simp] theorem constantCoeff_lift (x : Base) :
    PowerSeries.constantCoeff (lift x) = LaurentPolynomial.C (PowerSeries.constantCoeff x) := by
  simpa using coeff_lift x 0

end SHGH36.Tate
