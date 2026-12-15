module

public import SHGH36.Generic
public import SHGH36.ValuationParabola
import TauCeti.Algebra.MvPolynomial.Degrees

@[expose] public section

/-! Weak Nagata bound at a square number of points, including nine.
Specialize to distinct points `(t^s,t)` of a graph of degree `s`. A nonzero
restriction has degree at most `s*d` and carries all the prescribed roots.
If the restriction vanishes identically, divide by the graph equation,
losing at most one order per point and exactly `s` degrees. -/

namespace SHGH36
open MvPolynomial
noncomputable section

namespace PowerGraph
open Weighted

variable {K ι : Type*} [Field K] [Fintype ι] {s d : ℕ}

def point (s : ℕ) (t : K) : Plane K := ![t ^ s, t]

def subst (K : Type*) [Field K] (s : ℕ) : Fin 2 → Poly K := ![X 1 ^ s, X 1]

def equation (K : Type*) [Field K] (s : ℕ) : Poly K := X 0 - X 1 ^ s

theorem equation_dvd {f : Poly K} (h : aeval (subst K s) f = 0) : equation K s ∣ f := by
  have hd : ∀ i, equation K s ∣ X i - subst K s i := by
    rw [Fin.forall_fin_two]
    simp [subst, equation]
  simpa [h] using dvd_sub_aeval _ _ hd f

theorem degree_equation (K : Type*) [Field K] (s : ℕ) : s ≤ (equation K s).totalDegree := by
  have hm : Finsupp.single 1 s ∈ (equation K s).support := by
    rw [mem_support_iff, equation, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_single_X, coeff_X_pow]
    simp
  simpa [← Finsupp.degree_apply] using le_totalDegree hm

theorem order_equation (s : ℕ) (t : K) : (equation K s).orderAt (point s t) = 1 := by
  exact orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0)
    (by simp [equation, point]) (by simp [equation])

theorem divide_equation {m : ℕ} {t : K} {g : Poly K}
    (h : Vanishes (point s t) m (equation K s * g)) : Vanishes (point s t) (m - 1) g := by
  cases m with
  | zero => exact fun _ ha => (Nat.not_lt_zero _ ha).elim
  | succ m =>
    rw [vanishes_iff_orderAt, orderAt_mul, order_equation, Nat.cast_add, Nat.cast_one,
      add_comm (m : ℕ∞)] at h
    exact vanishes_iff_orderAt.mpr ((ENat.add_le_add_iff_left (by simp)).mp h)

theorem degree_restriction (hs : 1 ≤ s) (f : Poly K) :
    (aeval (subst K s) f).totalDegree ≤ s * f.totalDegree := by
  rw [mul_comm]
  apply totalDegree_aeval_le
  intro i _
  exact (Fin.forall_fin_two.mpr (by simp [subst, hs]) :
    ∀ i, (subst K s i).totalDegree ≤ s) i

theorem restriction_bound {t : ι → K} (ht : Function.Injective t)
    {w : ι → ℕ} {f : Poly K} (h : ∀ i, Vanishes (point s (t i)) (w i) f)
    (hf : aeval (subst K s) f ≠ 0) :
    ∑ i, w i ≤ (aeval (subst K s) f).totalDegree := by
  let L (i : ι) := (X (1 : Fin 2) - C (t i)) ^ w i
  have hL (i : ι) : L i ≠ 0 := pow_ne_zero _ (line_ne_zero _ _)
  have hd : ∏ i, L i ∣ aeval (subst K s) f := by
    refine Fintype.prod_dvd_of_coprime (fun _ _ hij =>
      (coprime_lines 1 (ht.ne hij)).pow) ?_
    intro i
    apply pow_dvd_aeval _ (h i)
    rw [Fin.forall_fin_two]
    simp only [subst, point, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [map_pow]; exact sub_dvd_pow_sub_pow _ _ _, dvd_refl _⟩
  obtain ⟨g, hg⟩ := hd
  have hgn : g ≠ 0 := fun hg0 => hf (by rw [hg, hg0, mul_zero])
  rw [hg, ← weightedTotalDegree_one,
    degree_mul _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hL i)) hgn, degree_prod _ _ _ hL]
  apply le_add_right
  simp [L, degree_pow, degree_line]

/-- The graph gives the required intersection bound whenever there are at
most `s²` points. Zero multiplicities are allowed at every induction step. -/
theorem bound (hs : 1 ≤ s) (hι : Fintype.card ι ≤ s ^ 2)
    {t : ι → K} (ht : Function.Injective t) {w : ι → ℕ} {f : Poly K} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ d) (h : ∀ i, Vanishes (point s (t i)) (w i) f) :
    ∑ i, w i ≤ s * d := by
  induction d using Nat.strong_induction_on generalizing f w with
  | ind d ih =>
    by_cases hz : aeval (subst K s) f = 0
    · obtain ⟨g, hg⟩ := equation_dvd hz
      have hn : g ≠ 0 := fun h0 => hf (by rw [hg, h0, mul_zero])
      have hq : equation K s ≠ 0 := fun h0 => hf (by rw [hg, h0, zero_mul])
      rw [hg, ← weightedTotalDegree_one, degree_mul _ hq hn,
        weightedTotalDegree_one, weightedTotalDegree_one] at hd
      have hdeg : s + g.totalDegree ≤ d :=
        le_trans (Nat.add_le_add_right (degree_equation K s) _) hd
      have hres (i : ι) : Vanishes (point s (t i)) (w i - 1) g :=
        divide_equation (hg ▸ h i)
      have hi := ih g.totalDegree (by omega) hn le_rfl hres
      calc
        ∑ i, w i ≤ ∑ i, (1 + (w i - 1)) := Finset.sum_le_sum fun i _ => by omega
        _ = Fintype.card ι + ∑ i, (w i - 1) := by simp [Finset.sum_add_distrib]
        _ ≤ s ^ 2 + s * g.totalDegree := Nat.add_le_add hι hi
        _ = s * (s + g.totalDegree) := by rw [pow_two, Nat.mul_add]
        _ ≤ s * d := Nat.mul_le_mul_left s hdeg
    · exact (restriction_bound ht h hz).trans
        ((degree_restriction hs f).trans (Nat.mul_le_mul_left _ hd))

end PowerGraph

variable {ι : Type*} [Fintype ι]

/-- Weak Nagata for arbitrary orders at up to `s²` very general points. -/
theorem nagata_le_square (s : ℕ) (hι : Fintype.card ι ≤ s ^ 2)
    (P : ι → Plane ℂ) (hP : VeryGeneral P) {w : ι → ℕ} {d : ℕ}
    (hn : ¬ Function.Injective (jets P w d)) : ∑ i, w i ≤ s * d := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h : Fintype.card ι = 0 := by simpa using hι
    let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  let t (i : ι) := ((Fintype.equivFin ι i).val : ℂ)
  have ht : Function.Injective t :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  let Q := PowerGraph.point s ∘ t
  have hq : LinearMap.ker (jets Q w d) ≠ ⊥ :=
    fun h => hn (hP.injective (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hq
  exact PowerGraph.bound hs hι ht (show f.val ≠ 0 from fun h => hf0 (Subtype.ext h))
    ((mem_restrictTotalDegree _ _ _).1 f.property) (mem_system.mp hf)

/-- The square case of weak Nagata, allowing unequal multiplicities. -/
theorem nagata_square (s : ℕ) (hι : Fintype.card ι = s ^ 2)
    (P : ι → Plane ℂ) (hP : VeryGeneral P) {w : ι → ℕ} {d : ℕ}
    (hn : ¬ Function.Injective (jets P w d)) : ∑ i, w i ≤ s * d :=
  nagata_le_square s hι.le P hP hn

theorem nine (hι : Fintype.card ι = 9) (P : ι → Plane ℂ) (hP : VeryGeneral P)
    {w : ι → ℕ} {d : ℕ} (hn : ¬ Function.Injective (jets P w d)) : ∑ i, w i ≤ 3 * d :=
  nagata_square 3 hι P hP hn

theorem nine_uniform (hι : Fintype.card ι = 9) (P : ι → Plane ℂ) (hP : VeryGeneral P)
    {m d : ℕ} (hn : ¬ Function.Injective (eqJets P d m)) : 3 * m ≤ d := by
  have h := nine hι P hP hn
  simp [hι] at h
  omega

end
end SHGH36
