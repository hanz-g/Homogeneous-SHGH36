module

public import SHGH36.TateThetaDef
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Comparing two bases of formal Fourier series

When the two families agree on the special fibre and specialize to
distinct Laurent monomials, the change-of-basis matrix is the identity
modulo the deformation parameter. Its determinant is therefore a unit
over the formal power series ring.
-/

namespace SHGH36.Tate.Cubic
open Finset Matrix PowerSeries
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A combination over the formal scalar ring. -/
def combine (Q : ι → Fourier) (v : ι → Base) : Fourier := ∑ i, lift (v i) * Q i

/-- Read one coordinate on the special fibre directly from a Laurent coefficient. -/
theorem read_coord (Q : ι → Fourier) (k : ι → ℤ) (hk : Function.Injective k)
    (hQ : ∀ i, constantCoeff (Q i) = LaurentPolynomial.T (k i)) (v : ι → Base) (i : ι) :
    (constantCoeff (combine Q v)).coeff (k i) = constantCoeff (v i) := by
  simp only [combine, map_sum, map_mul, constantCoeff_lift, hQ,
    ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply, LaurentPolynomial.T_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hk.ne hj]

/-- Matrix multiplication gives composition of combinations. -/
theorem combine_mulVec (Q : ι → Fourier) (M : Matrix ι ι Base) (x : ι → Base) :
    combine Q (M *ᵥ x) = combine (fun i => combine Q (fun j => M j i)) x := by
  change (∑ j, lift (∑ i, M j i * x i) * Q j) = _
  simp only [combine, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (lift (M j i)), mul_assoc]

/-- Solve over `Base`, keeping track of the constant terms of the answer. -/
theorem solve [DecidableEq ι] (M : Matrix ι ι Base)
    (hM : M.map constantCoeff = 1) (v : ι → Base) :
    ∃ x : ι → Base, M *ᵥ x = v ∧ ∀ i, constantCoeff (x i) = constantCoeff (v i) := by
  have hu : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
      hM, det_one]
    exact isUnit_one
  let x := M⁻¹ *ᵥ v
  have he : M *ᵥ x = v := by rw [show x = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨x,he,fun i => ?_⟩
  conv_rhs => rw [← he, RingHom.map_mulVec, hM, one_mulVec]
  rfl

/-- A family with prescribed Laurent leading terms spans every combination
of a second family with the same leading terms, provided that it belongs
to the span of the second family. -/
theorem reexpand [DecidableEq ι] (Q F : ι → Fourier) (k : ι → ℤ) (hk : Function.Injective k)
    (hQ : ∀ i, constantCoeff (Q i) = LaurentPolynomial.T (k i))
    (hF : ∀ i, constantCoeff (F i) = LaurentPolynomial.T (k i))
    (hspan : ∀ i, ∃ v, F i = combine Q v)
    {P : Fourier} (i₀ : ι) (hP : constantCoeff P = LaurentPolynomial.T (k i₀))
    (hP' : ∃ v, P = combine Q v) :
    ∃ x : ι → Base, P = combine F x ∧
      ∀ i, constantCoeff (x i) = if i₀ = i then 1 else 0 := by
  choose cols hcols using hspan
  let M : Matrix ι ι Base := Matrix.of fun i j => cols j i
  have hM : M.map constantCoeff = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    change constantCoeff (cols j i) = _
    rw [← read_coord Q k hk hQ, ← hcols, hF, LaurentPolynomial.T_apply]
    simp [hk.eq_iff, eq_comm]
  obtain ⟨v,hv⟩ := hP'
  obtain ⟨x,hx,hx₀⟩ := solve M hM v
  refine ⟨x,?_,fun i => ?_⟩
  · rw [hv, ← hx, combine_mulVec]
    exact congrArg (fun G => combine G x) (funext fun i => (hcols i).symm)
  · rw [hx₀, ← read_coord Q k hk hQ, ← hv, hP, LaurentPolynomial.T_apply]
    simp only [hk.eq_iff]

end
end SHGH36.Tate.Cubic
