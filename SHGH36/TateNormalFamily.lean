module

public import SHGH36.TateNormalTrunc
public import SHGH36.CollisionRank

@[expose] public section

/-!
# The family of normal displacements

Restrict polynomials to the vertical line over a formal point of a smooth
cubic. Dividing out its linear factor gives the normal displacement
family. Its normalized columns vary polynomially, including at zero.
-/

namespace SHGH36.Tate.Normal
open MvPolynomial Filter Module
noncomputable section

variable {L : Type*} [Field L]

/-- The vertical line based at a formal point. -/
def line (x : Fin 2 → PowerSeries L) : Fin 2 → Vertical L :=
  ![Polynomial.C (x 0), Polynomial.C (x 1) + Polynomial.X]

theorem eval_line (x : Fin 2 → PowerSeries L) (f : MvPolynomial (Fin 2) L) :
    (aeval (line x) f).eval 0 = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C, aeval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X, aeval_X]
    fin_cases i <;> simp [line]

theorem derivative_line (x : Fin 2 → PowerSeries L) (f : MvPolynomial (Fin 2) L) :
    Polynomial.derivative (aeval (line x) f) = aeval (line x) (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C, pderiv_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.derivative_mul, hf, pderiv_mul, map_add, map_mul,
      map_mul, aeval_X]
    fin_cases i <;> simp [line, pderiv_X]

/-- Factor the cubic along the vertical line and choose the normalization
of its linear term. -/
theorem exists_factor (x : Fin 2 → PowerSeries L) (H : PowerSeries L)
    (c : MvPolynomial (Fin 2) L) (hc : aeval x c = 0)
    (hu : IsUnit (aeval x (pderiv 1 c))) :
    ∃ (q : Vertical L) (V : PowerSeries L), aeval (line x) c = Polynomial.X * q ∧
      H = q.eval 0 * V := by
  have hd : Polynomial.X ∣ aeval (line x) c := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_line, hc]
  obtain ⟨q, hq⟩ := hd
  have he := derivative_line x c
  rw [hq, Polynomial.derivative_mul] at he
  have h := congrArg (Polynomial.eval 0) he
  simp [eval_line] at h
  rw [← h] at hu
  obtain ⟨V, hV⟩ := (hu.dvd : q.eval 0 ∣ H)
  exact ⟨q, V, hq, hV⟩

/-- Substitute a scaled displacement into the vertical line. -/
def moved (x : Fin 2 → PowerSeries L) (A : Vertical L) (s : L) : Fin 2 → Vertical L :=
  fun i => (line x i).comp (s • A)

theorem moved_aeval (x : Fin 2 → PowerSeries L) (A : Vertical L) (s : L)
    (f : MvPolynomial (Fin 2) L) :
    aeval (moved x A s) f = (aeval (line x) f).comp (s • A) := by
  let φ : Vertical L →ₐ[L] Vertical L :=
    (Polynomial.aeval (R := PowerSeries L) (s • A)).restrictScalars L
  have hc := MvPolynomial.comp_aeval_apply (line x) φ f
  simp only [φ, AlgHom.restrictScalars_apply, ← Polynomial.comp_eq_aeval] at hc
  exact hc.symm

/-- Displacement in the second variable. -/
def direction (V : PowerSeries L) : Vertical L := Polynomial.C V * (Polynomial.X + 1)

/-- The column after cancelling the power of the displacement parameter. -/
def family (A p : Vertical L) (j : ℕ) (s : L) : Vertical L := A ^ j * p.comp (s • A)

theorem family_spec (x : Fin 2 → PowerSeries L) (A : Vertical L)
    (F c : MvPolynomial (Fin 2) L) {q : Vertical L} (hq : aeval (line x) c = Polynomial.X * q)
    (j : ℕ) (s : L) :
    aeval (moved x A s) (F * c ^ j) =
      s ^ j • family A (aeval (line x) F * q ^ j) j s := by
  rw [moved_aeval, map_mul, map_pow, hq, family, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp, mul_pow,
    smul_pow, smul_mul_assoc, mul_smul_comm, Polynomial.mul_comp, Polynomial.pow_comp]
  congr 1
  ac_rfl

theorem family_zero (x : Fin 2 → PowerSeries L) (F : MvPolynomial (Fin 2) L)
    {q : Vertical L} {V H : PowerSeries L} (hV : H = q.eval 0 * V) (j : ℕ) :
    family (direction V) (aeval (line x) F * q ^ j) j 0 =
      Polynomial.C (aeval x F * H ^ j) * (Polynomial.X + 1) ^ j := by
  rw [family, zero_smul, Polynomial.comp_zero, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_line, hV, direction]
  simp only [map_mul, map_pow, mul_pow]
  ring

theorem rows_constant {n K : ℕ} (G E : PowerSeries L) (j : ℕ) (r : Triangle.Row 4 n K) :
    rows n K G (Polynomial.C E * (Polynomial.X + 1) ^ j) r =
      PowerSeries.coeff r.val.2 (G * E) * (j.choose r.val.1 : L) := by
  rw [rows_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow,
    ← mul_assoc, ← map_natCast (PowerSeries.C (R := L)), PowerSeries.coeff_mul_C]

theorem family_polynomial (A p : Vertical L) (j : ℕ) (l : Vertical L →ₗ[L] L) :
    ∃ g : Polynomial L, ∀ s : L, l (family A p j s) = g.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨f, hf⟩ := hq
    refine ⟨g + f, fun s => ?_⟩
    rw [family, Polynomial.add_comp, mul_add, map_add, Polynomial.eval_add]
    exact congrArg₂ (· + ·) (hg s) (hf s)
  | monomial k a =>
    refine ⟨Polynomial.X ^ k * Polynomial.C (l (A ^ j * (Polynomial.C a * A ^ k))), fun s => ?_⟩
    rw [family, Polynomial.monomial_comp, smul_pow, mul_smul_comm, mul_smul_comm,
      map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]

/-- Independence after a fixed linear test survives some nonzero displacement.
No finiteness of the target space is needed. -/
theorem exists_family_independent {I W : Type*} [Fintype I] [AddCommGroup W]
    [Module L W] [Infinite L] (R : Vertical L →ₗ[L] W) (A : Vertical L)
    (p : I → Vertical L) (j : I → ℕ)
    (h0 : LinearIndependent L (fun i => R (family A (p i) (j i) 0))) :
    ∃ s : L, s ≠ 0 ∧ LinearIndependent L (fun i => R (family A (p i) (j i) s)) := by
  let v (s : L) (i : I) := R (family A (p i) (j i) s)
  let M (s : L) := Fintype.linearCombination L (v s)
  have hp (x : I → L) (l : W →ₗ[L] L) :
      ∃ g : Polynomial L, ∀ s : L, l (M s x) = g.eval s := by
    choose g hg using fun i => family_polynomial A (p i) (j i) (l.comp R)
    refine ⟨∑ i, Polynomial.C (x i) * g i, fun s => ?_⟩
    simp only [M, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hg i s)
  obtain ⟨s, hs, h⟩ := ((eventually_cofinite_ne (0 : L)).and (polynomial_limit M hp)).exists
  have hker : LinearMap.ker (M 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr h0.fintypeLinearCombination_injective
  rw [hker, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at h
  exact ⟨s, hs, linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (LinearMap.ker_eq_bot.mp h)⟩

end
end SHGH36.Tate.Normal
