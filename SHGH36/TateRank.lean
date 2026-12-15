module

public import SHGH36.TateChart
public import TauCeti.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Full rank of the formal weighted jets

The jets of the normalized Fourier columns lie in the deformation ring.
After specialization they are the binomial moments on the half-open
triangle. A nonzero maximal minor remains nonzero over the fraction field.
-/

namespace SHGH36.Tate

open PowerSeries

variable {p q h K : ℕ}

/-- A jet of positive weights has only finitely many test rows. -/
theorem finite_rows (hp : 0 < p) (hq : 0 < q) (K : ℕ) : Finite (Triangle.Row p q K) := by
  have hb (r : Triangle.Row p q K) : r.val.1 < K ∧ r.val.2 < K := by
    have h := r.property
    have h₁ := Nat.mul_le_mul_right r.val.1 hq
    have h₂ := Nat.mul_le_mul_right r.val.2 hp
    omega
  exact Finite.of_injective (fun r : Triangle.Row p q K =>
      ((⟨r.val.1, (hb r).1⟩, ⟨r.val.2, (hb r).2⟩) : Fin K × Fin K))
    fun _ _ e => Subtype.ext (Prod.ext (congrArg Fin.val (Prod.mk.inj e).1)
      (congrArg Fin.val (Prod.mk.inj e).2))

/-- Full column rank on the special fibre implies full column rank
over the fraction field. -/
theorem injective_of_specialization {ι κ : Type*} [Finite ι] [Fintype κ]
    (M : Matrix ι κ Base) (hM : Function.Injective (M.map constantCoeff).mulVec) :
    Function.Injective (M.map inc).mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective] at hM ⊢
  apply le_antisymm (Matrix.rank_le_card_width _)
  rw [← hM]
  apply Matrix.rank_map_le_rank_map_of_ker_le
  rw [(RingHom.injective_iff_ker_eq_bot inc).mp inc_injective]
  exact bot_le

/-- Detect every linear combination of normalized Fourier columns by the
weighted jets of their germs times the corresponding powers of `1+y`. -/
theorem germ_rank (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2)
    (Q : Triangle.Col h → Fourier)
    (hQ : ∀ x, constantCoeff (Q x) = LaurentPolynomial.T (Triangle.k p K x:ℤ)) :
    Function.Injective (Matrix.of (fun (r : Triangle.Row p q K) (i : Triangle.Col h) =>
      coeff r.val.2 (germ (Q i)) * ((Triangle.j i).choose r.val.1 : Scal))).mulVec := by
  let _ := finite_rows hp (show 0 < q by omega) K
  let M := Matrix.of fun (r : Triangle.Row p q K) (i : Triangle.Col h) =>
    coeff r.val.2 (family (Q i)) * ((Triangle.j i).choose r.val.1 : Base)
  have hspec : M.map constantCoeff = Triangle.matrix ℂ p q h K := by
    ext r i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Triangle.matrix, map_mul,
      map_natCast, special_monomial (hQ i)]
  have hinc : M.map inc = Matrix.of (fun (r : Triangle.Row p q K) (i : Triangle.Col h) =>
      coeff r.val.2 (germ (Q i)) * ((Triangle.j i).choose r.val.1 : Scal)) := by
    ext r i
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_mul, map_natCast,
      germ, RingHom.comp_apply, coeff_map]
  rw [← hinc]
  apply injective_of_specialization
  rw [hspec]
  exact Triangle.matrix_injective ℂ hp hh hq hK

end SHGH36.Tate
