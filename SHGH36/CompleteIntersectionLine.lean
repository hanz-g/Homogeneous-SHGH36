module

public import SHGH36.Jets
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import SHGH36.ValuationParabola

@[expose] public section

/-!
Restrict to the affine line `x = u y + t`. For a suitable slope the degree
of the first equation is unchanged for *every* intercept. Once the two
restrictions are coprime, univariate division expresses a polynomial of
degree at least the sum of their degrees minus one as a multiple of the
line, modulo the equations, with control on the degree of the multiplier.
-/

namespace SHGH36.CompleteIntersection
open MvPolynomial
noncomputable section

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

/-- The linear coordinate whose fibres are the parallel lines. -/
def axis (u : K) : Poly K := X 0 - C u * X 1

def line (u t : K) : Poly K := axis u - C t

def restrictLine (u t : K) : Poly K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C t + Polynomial.C u * Polynomial.X, Polynomial.X]

theorem axis_degree (u : K) : (axis u).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ?_)
  exact (totalDegree_mul _ _).trans (by simp)

theorem line_pos (u t : K) : 0 < (line u t).totalDegree := by
  have hm : Finsupp.single 0 1 ∈ (line u t).support := by
    rw [mem_support_iff]
    have hs : (0 : Exp2) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    simp [line, axis, coeff_single_X, coeff_C_mul, hs]
  have hd : (Finsupp.single (0 : Fin 2) 1).degree ≤ (line u t).totalDegree := le_totalDegree hm
  rwa [Finsupp.degree_single] at hd

@[simp] theorem restrictLine_axis (u t : K) :
    restrictLine u t (axis u) = Polynomial.C t := by
  simp [restrictLine, axis, Polynomial.algebraMap_eq]

theorem restrictLine_lift (u t : K) (p : Polynomial K) :
    restrictLine u t (Polynomial.toMvPolynomial 1 p) = p := by
  rw [restrictLine, aeval_toMvPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.aeval_X_left_apply]

theorem degree_lift (p : Polynomial K) :
    (Polynomial.toMvPolynomial (1 : Fin 2) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  apply (mem_restrictTotalDegree _ _ _).mp
  apply Submodule.sum_mem
  intro i hi
  rw [map_mul, map_pow, Polynomial.toMvPolynomial_X, Polynomial.toMvPolynomial_C,
    mem_restrictTotalDegree]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X, mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem line_dvd {u t : K} {p : Poly K} (h : restrictLine u t p = 0) :
    line u t ∣ p := by
  let φ : Fin 2 → Poly K := ![C t + C u * X 1, X 1]
  have he : (Polynomial.toMvPolynomial 1).comp (restrictLine u t) = aeval φ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [φ, restrictLine]
  have hz : aeval φ p = 0 := by rw [← he, AlgHom.comp_apply, h, map_zero]
  have hd : ∀ i, line u t ∣ X i - φ i := by
    rw [Fin.forall_fin_two]
    constructor
    · change line u t ∣ X 0 - (C t + C u * X 1)
      rw [add_comm, ← sub_sub]
      exact dvd_refl _
    · simp [φ]
  simpa [hz] using Weighted.dvd_sub_aeval _ _ hd p

private theorem restrictLine_repr (u t : K) :
    restrictLine u t = aeval (fun i : Fin 2 =>
      Polynomial.C (![t,0] i) + Polynomial.C (![u,1] i) * Polynomial.X) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [restrictLine]

theorem restrictLine_degree_le (p : Poly K) (u t : K) :
    (restrictLine u t p).natDegree ≤ p.totalDegree := by
  rw [restrictLine_repr]
  simpa [aeval_def, Polynomial.algebraMap_eq] using
    p.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id K) ![t,0] ![u,1]

theorem exists_slope [Infinite K] {f : Poly K} (hf : f ≠ 0) :
    ∃ u : K, ∀ t, (restrictLine u t f).natDegree = f.totalDegree := by
  let F := homogeneousComponent f.totalDegree f
  have hF : F ≠ 0 := homogeneousComponent_totalDegree_ne_zero f hf
  obtain ⟨v,hv⟩ : ∃ v : Plane K, eval v (F * X 1) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hF (X_ne_zero 1) (MvPolynomial.funext fun v => by rw [h, map_zero])
  rw [map_mul, eval_X] at hv
  have hv₁ := right_ne_zero_of_mul hv
  let u := (v 1)⁻¹ * v 0
  have he : ![u,1] = (v 1)⁻¹ • v := by
    funext i
    fin_cases i <;> simp [u, hv₁]
  have hn : eval ![u,1] F ≠ 0 := by
    have hF' : F.IsHomogeneous f.totalDegree := homogeneousComponent_isHomogeneous _ _
    rw [he, hF'.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv₁)) (left_ne_zero_of_mul hv)
  refine ⟨u, fun t => Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (restrictLine_degree_le f u t) ?_⟩
  have hc : (restrictLine u t f).coeff f.totalDegree = eval ![u,1] F := by
    rw [restrictLine_repr]
    simpa [aeval_def, Polynomial.algebraMap_eq, F, eval₂_id] using
      f.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id K) ![t,0] ![u,1] le_rfl
  exact hc ▸ hn

/-- A bounded-degree form of the univariate Bézout identity. Reduce the
coefficient of `g` modulo `f`; the other degree bound follows by subtraction. -/
theorem univariate_division {f g h : Polynomial K} (hfg : IsCoprime f g)
    {s d : ℕ} (hf : 0 < f.natDegree) (hs : 0 < s) (hg : g.natDegree ≤ s)
    (hd : f.natDegree + s ≤ d + 1) (hh : h.natDegree ≤ d) :
    ∃ a b : Polynomial K, a*f + b*g = h ∧
      a.natDegree + f.natDegree ≤ d ∧ b.natDegree + s ≤ d := by
  obtain ⟨u,v,he⟩ := hfg
  let b := h*v % f
  let a := h*u + g * (h*v / f)
  have he' : a*f + b*g = h := by
    calc
      _ = h * (u*f + v*g) := by
        dsimp [a,b]
        linear_combination g * EuclideanDomain.mod_add_div (h*v) f
      _ = h := by rw [he, mul_one]
  have hb : b.natDegree < f.natDegree := Polynomial.natDegree_mod_lt _ hf.ne'
  refine ⟨a,b,he',?_,by omega⟩
  by_cases ha : a = 0
  · rw [ha, Polynomial.natDegree_zero]
    omega
  have hf' : f ≠ 0 := fun h => by simp [h] at hf
  rw [← Polynomial.natDegree_mul ha hf', eq_sub_of_add_eq he']
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le hh (Polynomial.natDegree_mul_le.trans (by omega)))

/-- Every form of degree at most `d+1` agrees modulo the two equations with
the line times a form of degree at most `d`, for `d ≥ deg f + deg g - 2`. -/
theorem reduce_on_line {u t : K} {f g : Poly K}
    (hr : (restrictLine u t f).natDegree = f.totalDegree)
    (hcp : IsCoprime (restrictLine u t f) (restrictLine u t g))
    (hf : 0 < f.totalDegree) (hg : 0 < g.totalDegree)
    {d : ℕ} (hd : f.totalDegree + g.totalDegree ≤ d + 2)
    (p : Poly K) (hp : p.totalDegree ≤ d+1) :
    ∃ q : Poly K, q.totalDegree ≤ d ∧ p - line u t * q ∈ Ideal.span {f,g} := by
  obtain ⟨a,b,he,ha,hb⟩ := univariate_division hcp (hr.symm ▸ hf)
    hg (restrictLine_degree_le g u t) (d := d+1) (by omega)
    ((restrictLine_degree_le p u t).trans hp)
  let A := Polynomial.toMvPolynomial (1 : Fin 2) a
  let B := Polynomial.toMvPolynomial (1 : Fin 2) b
  have hzero : restrictLine u t (p - (A*f + B*g)) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, restrictLine_lift, restrictLine_lift, he, sub_self]
  obtain ⟨q,hq⟩ := line_dvd hzero
  refine ⟨q, ?_, Ideal.mem_span_pair.mpr ⟨A,B,?_⟩⟩
  · by_cases hq0 : q = 0
    · simp [hq0]
    have hm : (line u t * q).totalDegree ≤ d+1 := by
      rw [← hq]
      refine (totalDegree_sub _ _).trans (max_le hp ((totalDegree_add _ _).trans (max_le ?_ ?_)))
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (degree_lift a) _).trans (by omega))
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (degree_lift b) _).trans hb)
    have hl := line_pos u t
    rw [totalDegree_mul_of_isDomain (fun h => by simp [h] at hl) hq0] at hm
    omega
  · rw [← hq, sub_sub_cancel]

end
end SHGH36.CompleteIntersection
