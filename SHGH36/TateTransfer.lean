module

public import SHGH36.TateTransferBasic
public import SHGH36.Existence
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Specializing a chart to the complex plane

The matrix of the weighted coefficient map is polynomial in the chart
coefficients. A specialization to algebraically independent complex
coefficients has at least the rank of any specialization in characteristic
zero. Applying the resulting chart to cubes supplies the strict valuation
bound for every degree.
-/

namespace SHGH36.Tate
open MvPolynomial Module
noncomputable section

namespace Chart

/-- Exponents below the indicated weight. -/
abbrev Low (n K : ℕ) := {α : Exp2 // 4 * α 0 + n * α 1 < K}

theorem finite_low {n : ℕ} (hn : 0 < n) (K : ℕ) : Finite (Low n K) := by
  have hd (α : Low n K) : α.val.degree < K := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have h := α.property
    have h' := Nat.mul_le_mul_right (α.val 1) hn
    omega
  exact Finite.of_injective (fun α => (⟨α.val,hd α⟩ : Part K))
    (fun _ _ h => Subtype.ext (congrArg (fun a : Part K => a.val) h))

variable {L : Type*} [Field L] {n h K d : ℕ}

def coeffMap (n d K : ℕ) (Φ : Fin 2 → MvPolynomial (Fin 2) L) :
    Forms L d →ₗ[L] Low n K → L where
  toFun f α := (aeval Φ f.val).coeff α.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem injective_iff (Φ : Fin 2 → MvPolynomial (Fin 2) L) :
    Function.Injective (coeffMap n d K Φ) ↔
    ∀ f : Forms L d, f ≠ 0 → ∃ α : Exp2, (aeval Φ f.val).coeff α ≠ 0 ∧
      4 * α 0 + n * α 1 < K := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h f hf
    by_contra! hc
    exact hf <| h f <| funext fun α => by
      by_contra hn
      exact α.property.not_ge (hc α.val hn)
  · intro h f he
    by_contra hn
    obtain ⟨α,hα,hα'⟩ := h f hn
    exact hα (congrFun he ⟨α,hα'⟩)

/-- Monomial columns, defined over a general coefficient ring. -/
def coeffMatrix {R : Type*} [CommRing R] (n d K : ℕ) (Φ : Fin 2 → MvPolynomial (Fin 2) R) :
    Matrix (Low n K) (Mon d) R :=
  Matrix.of fun α β => (Φ 0 ^ β.val 0 * Φ 1 ^ β.val 1).coeff α.val

theorem coeffMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (Φ : Fin 2 → MvPolynomial (Fin 2) R) (ρ : R →+* S) :
    (coeffMatrix n d K Φ).map ρ = coeffMatrix n d K (fun i => MvPolynomial.map ρ (Φ i)) := by
  ext i j
  simp only [Matrix.map_apply, coeffMatrix, Matrix.of_apply, ← coeff_map, map_mul, map_pow]

theorem rank_coeffMatrix [Finite (Low n K)] (Φ : Fin 2 → MvPolynomial (Fin 2) L) :
    (coeffMatrix n d K Φ).rank = finrank L (LinearMap.range (coeffMap n d K Φ)) := by
  classical
  let _ := Fintype.ofFinite (Mon d)
  let m : Basis (Mon d) L (Forms L d) := basisRestrictSupport L {α : Exp2 | α.degree ≤ d}
  have he : LinearMap.toMatrix m (Pi.basisFun L (Low n K)) (coeffMap n d K Φ) =
      coeffMatrix n d K Φ := by
    ext α β
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    have hm : (m β).val = monomial β.val 1 := by
      exact congrArg (fun f : Forms L d => f.val) (basisRestrictSupport_apply
        (R := L) (s := {α : Exp2 | α.degree ≤ d}) β)
    change (aeval Φ (m β).val).coeff α.val = _
    rw [hm]
    simp [coeffMatrix, monomial_fin_two]
  rw [← he, LinearMap.rank_toMatrix]

private abbrev Parameters := MvPolynomial (Fin 2 × Exp2) ℚ

private def universal (S : Fin 2 → Finset Exp2) (i : Fin 2) :
    MvPolynomial (Fin 2) Parameters := ∑ α ∈ S i, monomial α (X (i,α))

private theorem specialize [CharZero L] (Φ : Fin 2 → MvPolynomial (Fin 2) L) :
    ∃ ρ : Parameters →+* L, (fun i =>
      MvPolynomial.map ρ (universal (fun j => (Φ j).support) i)) = Φ := by
  refine ⟨(aeval (fun i : Fin 2 × Exp2 => (Φ i.1).coeff i.2)).toRingHom, ?_⟩
  funext i
  simp only [universal, map_sum, map_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    aeval_X]
  exact (Φ i).as_sum.symm

/-- Use algebraically independent complex parameters to preserve every
nonzero minor of the original coefficient matrix. -/
theorem to_complex [CharZero L] (hn : 0 < n) (hΦ : Chart L n h K) : Chart ℂ n h K := by
  obtain ⟨Φ,hΦ⟩ := hΦ
  obtain ⟨ρ,hρ⟩ := specialize Φ
  have hinj : Function.Injective (fun α : Exp2 => (α 0,α 1)) := by
    intro α β h
    ext i
    exact (Fin.forall_fin_two.mpr (Prod.mk.inj h) : ∀ j, α j = β j) i
  let _ : Countable Exp2 := hinj.countable
  obtain ⟨x,hx⟩ := independent_complex (Fin 2 × Exp2)
  let σ : Parameters →+* ℂ := (aeval x).toRingHom
  let U := universal (fun j => (Φ j).support)
  let Ψ := fun i => MvPolynomial.map σ (U i)
  let _ := finite_low hn K
  have hr := Matrix.rank_map_le_rank_map_of_ker_le (coeffMatrix n (3*h) K U) ρ σ (by
    rw [(RingHom.injective_iff_ker_eq_bot σ).mp hx]
    exact bot_le)
  change (fun i => MvPolynomial.map ρ (U i)) = Φ at hρ
  rw [coeffMatrix_map, coeffMatrix_map, hρ, rank_coeffMatrix, rank_coeffMatrix,
    LinearMap.finrank_range_of_inj ((injective_iff Φ).mpr hΦ), dim_forms] at hr
  refine ⟨Ψ,(injective_iff Ψ).mp ?_⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hs := (coeffMap n (3*h) K Ψ).finrank_range_add_finrank_ker
  rw [dim_forms] at hs
  change sections (3*h) ≤ finrank ℂ (LinearMap.range (coeffMap n (3*h) K Ψ)) at hr
  omega

end Chart

/-- A term of sufficiently low weight in a cube comes from three terms
whose combined weight is its weight. At least one has weight below the
corresponding threshold for the original polynomial. -/
private theorem cube_support {n : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    {α : Exp2} {x : ℝ} (ha : (p^3).coeff α ≠ 0)
    (hlt : ((4 * α 0 + n * α 1 : ℕ) : ℝ) < 3*x) :
    ∃ β : Exp2, p.coeff β ≠ 0 ∧ ((4 * β 0 + n * β 1 : ℕ) : ℝ) < x := by
  classical
  rw [show p^3 = p*p*p by ring] at ha
  obtain ⟨bc,hbc,e,he,rfl⟩ := Finset.mem_add.mp
    (support_mul _ _ (mem_support_iff.mpr ha))
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hbc)
  by_contra! h
  have h₁ := h b (mem_support_iff.mp hb)
  have h₂ := h c (mem_support_iff.mp hc)
  have h₃ := h e (mem_support_iff.mp he)
  simp only [Finsupp.add_apply, Nat.mul_add, Nat.cast_add] at hlt h₁ h₂ h₃
  linarith only [hlt,h₁,h₂,h₃]

/-- A chart for degree `3*d` at the rounded threshold detects every
nonzero form of degree at most `d` strictly below the valuation bound. -/
theorem valuation_of_chart {n : ℕ} (hn : 36 < n) {L : Type*} [Field L] [CharZero L]
    (h : ∀ h K : ℕ, 0 < h → 9*h^2*4*n ≤ K^2 → Chart L n h K) :
    ValuativeNagata n := by
  intro d hd
  let x := 2 * (d : ℝ) * Real.sqrt n
  let K := ⌈3*x⌉₊
  have hk : 9*d^2*4*n ≤ K^2 := by
    have he : 9*(d:ℝ)^2*4*n = (3*x)^2 := by
      unfold x
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hle : 9*(d:ℝ)^2*4*n ≤ (K:ℝ)^2 := by
      rw [he]
      exact (sq_le_sq₀ (by unfold x; positivity) (by positivity)).mpr (Nat.le_ceil _)
    exact_mod_cast hle
  obtain ⟨Φ,hΦ⟩ := (h d K hd hk).to_complex (by omega)
  refine ⟨Φ, fun f hf => ?_⟩
  have hf' : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have hdeg : (f.val^3).totalDegree ≤ 3*d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mem_restrictTotalDegree _ _ _).mp f.property))
  let g : Forms ℂ (3*d) := ⟨f.val^3,(mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have hg : g ≠ 0 := fun h => pow_ne_zero 3 hf' (congrArg Subtype.val h)
  obtain ⟨α,hα,hα'⟩ := hΦ g hg
  change (aeval Φ (f.val^3)).coeff α ≠ 0 at hα
  rw [map_pow] at hα
  exact cube_support (n := n) hα (Nat.lt_ceil.mp hα')

end
end SHGH36.Tate
