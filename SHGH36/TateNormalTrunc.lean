module

public import SHGH36.Triangle
public import SHGH36.TateTransferBasic
public import TauCeti.Algebra.MvPolynomial.Eval
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial

@[expose] public section

/-!
# Polynomial representatives of a formal chart

The normal direction `y` is polynomial and the parameter `w` along the
cubic is a power series variable. For weighted coefficients below `K`,
the latter only needs to be known modulo `w^K`. Multiplication by an
arbitrary fixed series cannot create a nonzero coefficient below the
bound when all the original coefficients there were zero.
-/

namespace SHGH36.Tate.Normal
open MvPolynomial
noncomputable section

abbrev Vertical (L : Type*) [Field L] := Polynomial (PowerSeries L)

variable {L : Type*} [Field L] {n h K : ℕ}

/-- Embed an ordinary plane polynomial as a polynomial in `y` with
power series coefficients in `w`. -/
def embed : MvPolynomial (Fin 2) L →ₐ[L] Vertical L :=
  aeval ![Polynomial.C PowerSeries.X, Polynomial.X]

@[simp] theorem embed_X_zero :
    embed (X 0 : MvPolynomial (Fin 2) L) = Polynomial.C PowerSeries.X := by
  rw [embed, aeval_X]
  rfl

@[simp] theorem embed_X_one :
    embed (X 1 : MvPolynomial (Fin 2) L) = Polynomial.X := by
  rw [embed, aeval_X]
  rfl

theorem embed_C (c : L) : embed (C c) = Polynomial.C (PowerSeries.C c) := by
  rw [embed, aeval_C, Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply]

def exp (a b : ℕ) : Exp2 := Finsupp.equivFunOnFinite.symm ![b, a]

@[simp] theorem exp_zero (a b : ℕ) : exp a b 0 = b := rfl
@[simp] theorem exp_one (a b : ℕ) : exp a b 1 = a := rfl

theorem coeff_embed (f : MvPolynomial (Fin 2) L) (a b : ℕ) :
    PowerSeries.coeff b ((embed f).coeff a) = f.coeff (exp a b) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, Polynomial.coeff_add, map_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  | monomial α c =>
    have he : α = exp a b ↔ b = α 0 ∧ a = α 1 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [coeff_monomial, monomial_fin_two, map_mul, map_mul, map_pow, map_pow,
      embed_C, embed_X_zero, embed_X_one, ← map_pow, ← map_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp only [he]
    split
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [*]
    · simp [*]

private theorem embed_univariate (p : Polynomial L) :
    embed (Polynomial.aeval (X 0) p) = Polynomial.C (p : PowerSeries L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, map_mul, map_pow, embed_X_zero, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow]
    exact congrArg (· * Polynomial.C PowerSeries.X ^ n) (embed_C a)

/-- A polynomial representative modulo the power series variable to
any prescribed precision. -/
theorem exists_embed (p : Vertical L) (K : ℕ) :
    ∃ f : MvPolynomial (Fin 2) L, Polynomial.C (PowerSeries.X ^ K) ∣ p - embed f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f+g, by rw [map_add, add_sub_add_comm]; exact dvd_add hf hg⟩
  | monomial n a =>
    let t := PowerSeries.trunc K a
    have ht : PowerSeries.X ^ K ∣ a - (t : PowerSeries L) := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
    refine ⟨Polynomial.aeval (X 0) t * X 1 ^ n, ?_⟩
    rw [map_mul embed, map_pow embed, embed_X_one, embed_univariate,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (map_dvd Polynomial.C ht) _

theorem exists_polynomial_chart (Φ : Fin 2 → Vertical L) (K : ℕ) :
    ∃ Ψ : Fin 2 → MvPolynomial (Fin 2) L, ∀ (f : MvPolynomial (Fin 2) L) (a b : ℕ), b < K →
      PowerSeries.coeff b ((aeval Φ f).coeff a) = (aeval Ψ f).coeff (exp a b) := by
  choose Ψ hΨ using fun i => exists_embed (Φ i) K
  refine ⟨Ψ, fun f a b hb => ?_⟩
  have hd : Polynomial.C (PowerSeries.X ^ K) ∣ aeval Φ f - embed (aeval Ψ f) := by
    rw [comp_aeval_apply, aeval_def, aeval_def, ← eval_map, ← eval_map]
    exact dvd_eval_sub_eval _ hΨ
  obtain ⟨p, hp⟩ := hd
  have he : PowerSeries.X ^ K ∣ (aeval Φ f).coeff a - (embed (aeval Ψ f)).coeff a := by
    rw [← Polynomial.coeff_sub, hp, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have := PowerSeries.X_pow_dvd_iff.mp he b hb
  rwa [map_sub, sub_eq_zero, coeff_embed] at this

/-- Read the weighted Taylor coefficients after multiplication by `G`. -/
def rows (n K : ℕ) (G : PowerSeries L) : Vertical L →ₗ[L] Triangle.Row 4 n K → L :=
  LinearMap.pi fun r => (PowerSeries.coeff r.val.2).comp
    ((LinearMap.mulLeft L G).comp ((Polynomial.lcoeff _ r.val.1).restrictScalars L))

@[simp] theorem rows_apply (G : PowerSeries L) (p : Vertical L) (r : Triangle.Row 4 n K) :
    rows n K G p r = PowerSeries.coeff r.val.2 (G * p.coeff r.val.1) := rfl

/-- Test the formal chart on all forms of degree at most `3*h`. -/
def test (n h K : ℕ) (G : PowerSeries L) (Φ : Fin 2 → Vertical L) :
    Forms L (3*h) →ₗ[L] Triangle.Row 4 n K → L :=
  (rows n K G).comp ((aeval Φ).toLinearMap.comp (restrictTotalDegree _ _ _).subtype)

@[simp] theorem test_apply (n h K : ℕ) (G : PowerSeries L) (Φ : Fin 2 → Vertical L)
    (f : Forms L (3*h)) : test n h K G Φ f = rows n K G (aeval Φ f.val) := rfl

/-- Injectivity of the weighted tests in the formal chart suffices for an
ordinary polynomial chart over the very same field. -/
theorem chart_of_test (G : PowerSeries L) (Φ : Fin 2 → Vertical L)
    (hi : Function.Injective (test n h K G Φ)) : Chart L n h K := by
  obtain ⟨Ψ, hΨ⟩ := exists_polynomial_chart Φ K
  refine ⟨Ψ, fun f hf => ?_⟩
  by_contra hn
  apply hf
  apply hi
  rw [map_zero]
  funext r
  have hr := r.property
  have hd : PowerSeries.X ^ (r.val.2+1) ∣ (aeval Φ f.val).coeff r.val.1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro b hb
    rw [hΨ _ _ _ (by omega)]
    by_contra hc
    exact hn ⟨exp r.val.1 b, hc, by rw [exp_zero, exp_one]; omega⟩
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd G) _ (Nat.lt_succ_self _)

end
end SHGH36.Tate.Normal
