module

public import SHGH36.TateThetaDef
public import SHGH36.Triangle
public import TauCeti.RingTheory.PowerSeries.Swap
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! Formal Fourier expansions in the chart z = 1+w. First the deformation
parameter is outside the Laurent polynomial. Swapping the two power series
puts the coefficients in the deformation ring, before passage to its field
of fractions. Thus specialization of each w-jet is a ring computation. -/

namespace SHGH36.Tate
open PowerSeries
noncomputable section

abbrev Scal := FractionRing Base
abbrev Series := PowerSeries Scal

theorem base_charZero : CharZero Base := by
  constructor
  intro m n h
  have he := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
  rwa [map_natCast,map_natCast,Nat.cast_inj] at he

theorem scal_charZero : CharZero Scal := by
  have := base_charZero
  constructor
  intro m n h
  apply Nat.cast_injective (R := Base)
  apply IsFractionRing.injective Base Scal
  simpa only [map_natCast] using h

def inc : Base →+* Scal := algebraMap Base Scal

theorem inc_injective : Function.Injective inc := IsFractionRing.injective _ _

def unitZ : (PowerSeries ℂ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1+X : PowerSeries ℂ))
    from by simp)).unit

@[simp] lemma coe_unitZ : (unitZ : PowerSeries ℂ) = 1+X :=
  IsUnit.unit_spec _

def atZ : LaurentPolynomial ℂ →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ C unitZ

def family : Fourier →+* PowerSeries Base :=
  swap.comp (PowerSeries.map atZ)

def germ : Fourier →+* Series := (PowerSeries.map inc).comp family

@[simp] theorem family_lift (a : Base) : family (lift a) = C a := by
  have eq : atZ.comp LaurentPolynomial.C = C := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,atZ,LaurentPolynomial.eval₂_C]
  have e : (PowerSeries.map atZ).comp (PowerSeries.map LaurentPolynomial.C) =
      PowerSeries.map C := by rw [← PowerSeries.map_comp, eq]
  rw [family, RingHom.comp_apply, lift]
  change swap (((PowerSeries.map atZ).comp (PowerSeries.map LaurentPolynomial.C)) a) = _
  rw [e,swap_map_C]

@[simp] theorem germ_lift (a : Base) : germ (lift a) = C (inc a) := by
  rw [germ, RingHom.comp_apply, family_lift, map_C]

theorem special_fiber (a : Fourier) (b : ℕ) :
    constantCoeff (coeff b (family a)) = coeff b (atZ (constantCoeff a)) := by
  rw [family, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_swap,
    coeff_map, coeff_zero_eq_constantCoeff_apply]

lemma special_monomial {a : Fourier} {k : ℕ}
    (ha : constantCoeff a = LaurentPolynomial.T (k:ℤ)) (b : ℕ) :
    constantCoeff (coeff b (family a)) = (k.choose b : ℂ) := by
  rw [special_fiber, ha, atZ, LaurentPolynomial.eval₂_T_n, coe_unitZ,
    show (1 + X : PowerSeries ℂ)^k =
      ((1 + Polynomial.X : Polynomial ℂ)^k : Polynomial ℂ) by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem spec_unit (a : Fourier) (k : ℕ) (ha : constantCoeff a = LaurentPolynomial.T (k:ℤ)) :
    constantCoeff (constantCoeff (family a)) = 1 := by
  simpa using special_monomial ha 0

theorem germ_isUnit (a : Fourier) (h : constantCoeff (constantCoeff (family a)) ≠ 0) :
    IsUnit (germ a) := by
  have hn : constantCoeff (family a) ≠ 0 := fun he => h (by rw [he,map_zero])
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, germ, RingHom.comp_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  exact fun he => hn (inc_injective (he.trans (map_zero _).symm))

variable {D R r i : ℕ}

theorem theta_unit (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r) :
    IsUnit (germ (theta D R r i)) := by
  apply germ_isUnit
  have ht := constantCoeff_theta hg hi
  rw [← Nat.cast_add] at ht
  rw [spec_unit _ _ ht]
  exact one_ne_zero

end
end SHGH36.Tate
