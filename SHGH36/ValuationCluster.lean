module

public import SHGH36.ValuationParabola
public import SHGH36.Weights
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-! Interpolation with one weighted degree cut.

Write R(u) = ∏ (u - cᵢ). Take the first b points at (cᵢ,0) and
the remaining e at (tⱼ²,R(tⱼ²)tⱼ). The substitution v = R(u)w
replaces weights (4,4b+e) by (4,e) and sends the entire lines
u = cᵢ to the first b points. Their prescribed multiplicities give
a factor of weight 4∑aᵢ. After division the remaining conditions
are precisely those handled by the parabola bound. This realizes
all the points in one chart with no infinitely near centres. -/

namespace SHGH36.Weighted
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {b e μ : ℕ}

def axis (c : Fin b → K) : Poly K := lines 0 c (fun _ => 1)

def chart (c : Fin b → K) : Fin 2 → Poly K := ![X 0, axis c * X 1]

def cluster (c : Fin b → K) (t : Fin e → K) : Fin b ⊕ Fin e → Plane K :=
  Sum.elim (fun i => ![c i,0]) (fun j k => eval (graph (t j)) (chart c k))

theorem chart_degree (c : Fin b → K) (e : ℕ) (f : Poly K) :
    weightedTotalDegree (weights e) (aeval (chart c) f) ≤
      weightedTotalDegree (weights (4 * b + e)) f := by
  apply degree_aeval_le
  rw [Fin.forall_fin_two]
  constructor
  · simp [chart, degree_X, weights]
  · refine (weightedTotalDegree_mul_le _ (axis c) (X 1)).trans ?_
    simp [axis, degree_lines, degree_X, weights]

/-- Away from R = 0 the substitution (u,w) ↦ (u,R(u)w) is invertible.
Multiplication by R extends the vanishing conclusion to the whole plane. -/
theorem chart_ne_zero [Infinite K] (c : Fin b → K) {f : Poly K} (hf : f ≠ 0) :
    aeval (chart c) f ≠ 0 := by
  intro h
  have hz : axis c * f = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [map_zero, map_mul]
    by_cases hp : eval p (axis c) = 0
    · rw [hp, zero_mul]
    let q : Plane K := ![p 0,p 1 / eval p (axis c)]
    have hq : eval q (axis c) = eval p (axis c) := by
      simp [axis, eval_lines, q]
    have hqp : (fun i => aeval q (chart c i)) = p := by
      apply _root_.funext
      rw [Fin.forall_fin_two]
      simp [chart, hq]
      exact ⟨rfl, mul_div_cancel₀ (p 1) hp⟩
    have h0 : aeval q (aeval (chart c) f) = 0 := by rw [h, map_zero]
    rw [← AlgHom.comp_apply, comp_aeval, hqp] at h0
    exact mul_eq_zero_of_right _ h0
  exact mul_ne_zero (lines_ne_zero 0 c (fun _ => 1)) hf hz

theorem chart_lines {c : Fin b → K} (hc : Function.Injective c) (a : Fin b → ℕ)
    {f : Poly K} (h : ∀ j, Vanishes ![c j,0] (a j) f) :
    lines 0 c a ∣ aeval (chart c) f := by
  apply lines_dvd _ hc
  intro j
  have hd : X 0 - C (c j) ∣ axis c := by
    simp only [axis, lines, pow_one]
    exact Finset.dvd_prod_of_mem (fun i => X 0 - C (c i)) (Finset.mem_univ j)
  apply pow_dvd_aeval _ (h j)
  rw [Fin.forall_fin_two]
  simp only [chart, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero]
  exact ⟨dvd_refl _, dvd_mul_of_dvd_left hd _⟩

theorem residual_order {t : K} {c : Fin b → K} (a : Fin b → ℕ)
    (ht : ∀ i, t ^ 2 ≠ c i) {f g : Poly K} (hg : aeval (chart c) f = lines 0 c a * g)
    (h : Vanishes (fun k => eval (graph t) (chart c k)) μ f) :
    Vanishes (graph t) μ g := by
  have h0 : eval (graph t) (lines 0 c a) ≠ 0 := by
    rw [eval_lines]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (ht i))
  have h' := vanishes_aeval (chart c) h
  rw [hg, vanishes_iff_orderAt, orderAt_mul, orderAt_eq_zero_iff.mpr h0, zero_add] at h'
  exact vanishes_iff_orderAt.mpr h'

theorem cluster_bound [Infinite K] (he : e ≠ 1) {c : Fin b → K} {t : Fin e → K}
    (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, t j ^ 2 ≠ c i)
    (a : Fin b → ℕ) {f : Poly K} (hf : f ≠ 0)
    (h : ∀ i, Vanishes (cluster c t i) (Sum.elim a (fun _ => μ) i) f) :
    4 * total a + 2 * e * μ ≤ weightedTotalDegree (weights (4 * b + e)) f := by
  obtain ⟨g, hg⟩ := chart_lines hc a (f := f) (fun j => h (.inl j))
  have hgn : g ≠ 0 := fun h0 => chart_ne_zero c hf (by rw [hg, h0, mul_zero])
  refine le_trans ?_ (chart_degree c e f)
  rw [hg, degree_mul _ (lines_ne_zero 0 c a) hgn, degree_lines]
  apply Nat.add_le_add_left
  by_cases he0 : e = 0
  · simp [he0]
  · exact parabola_bound (by omega) ht hgn fun j =>
      residual_order a (fun i => hct i j) hg (h (.inr j))

/-- The low weight monomials are separated by jets at a single
explicit configuration. The parameters and centres are ordinary
integers embedded in the coefficient field. -/
theorem exists_cluster [CharZero K] (he : e ≠ 1) (a : Fin b → ℕ) (μ : ℕ) :
    ∃ P : Fin b ⊕ Fin e → Plane K, ∀ f : Poly K, f ≠ 0 →
      (∀ i, Vanishes (P i) (Sum.elim a (fun _ => μ) i) f) →
      4 * total a + 2 * e * μ ≤ weightedTotalDegree (weights (4 * b + e)) f := by
  let c : Fin b → K := fun i => ((e ^ 2 + i.val : ℕ) : K)
  let t : Fin e → K := fun j => (j.val : K)
  have hc : Function.Injective c := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective (R := K) h))
  have ht : Function.Injective t := fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  have hct : ∀ i j, t j ^ 2 ≠ c i := by
    intro i j
    have h : j.val ^ 2 < e ^ 2 + i.val :=
      (Nat.pow_lt_pow_left j.isLt (by decide : 2 ≠ 0)).trans_le (Nat.le_add_right _ _)
    unfold t c
    exact_mod_cast h.ne
  exact ⟨cluster c t, fun _ hf h => cluster_bound he hc ht hct a hf h⟩

end
end SHGH36.Weighted
