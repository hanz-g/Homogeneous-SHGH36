module

public import SHGH36.TriangleCol
public import TauCeti.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Weighted interpolation on the triangle

This is the arithmetic interpolation statement in Tevelev, Proposition 2.4,
written in the binomial basis. Suppose some nonzero coefficients satisfy
all the moment equations. Let the shortest occupied row of their support
have length `a+1`, and let `b+1` be the number of occupied rows. The slice
estimates below give `q*a+p*b < K`, including when the support contains the
vertex of height zero. The available rectangle of moments first separates
the rows, then separates the points of the shortest row. This contradicts
the choice of the support.
-/

namespace SHGH36.Triangle

open Finset

variable {p q h K a b : ℕ}

theorem spread {S : Finset ℕ} {t : ℕ} (ht : t < S.card) :
    ∃ l ∈ S, ∃ u ∈ S, l + t ≤ u := by
  have hs := card_pos.mp (Nat.zero_le t |>.trans_lt ht)
  refine ⟨S.min' hs, S.min'_mem hs, S.max' hs, S.max'_mem hs, ?_⟩
  have hi : S ⊆ Icc (S.min' hs) (S.max' hs) :=
    fun x hx => mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hcard := card_le_card hi
  rw [Nat.card_Icc] at hcard
  omega

/-- The columns in a horizontal slice of a subset of the triangle. -/
def row (p K : ℕ) {h : ℕ} (S : Finset (Col h)) (v : ℕ) : Finset (Col h) :=
  S.filter fun x => k p K x = v

theorem row_injOn (p K : ℕ) (S : Finset (Col h)) (v : ℕ) :
    Set.InjOn (j (h := h)) (row p K S v) := by
  intro x hx y hy hj
  exact ext (p := p) (K := K) hj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- A slice containing more than `a` points has two distances from the
right vertex differing by at least `a`. -/
theorem row_spread (S : Finset (Col h)) (v : ℕ) (ha : a < (row p K S v).card) :
    ∃ x ∈ row p K S v, ∃ y ∈ row p K S v, x.1.val + a ≤ y.1.val := by
  let X := row p K S v
  let E : Col h → ℕ := fun x => x.1.val
  have he : Set.InjOn E X := by
    intro x hx y hy hxy
    apply row_injOn p K S v hx hy
    exact congrArg (h - ·) hxy
  have hcard : a < (X.image E).card := by
    rw [card_image_of_injOn he]
    exact ha
  obtain ⟨l,hl,u,hu,hlu⟩ := spread hcard
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact ⟨x,hx,y,hy,hlu⟩

/-- Integral form of the two sloping bounds on occupied heights.
Only the upper bound must be strict. -/
theorem row_bounds (hp : 0 < p) (hh : 0 < h) (hK : 9*p*h < K)
    (S : Finset (Col h)) (v : ℕ) (ha : a < (row p K S v).card) :
    (K - 9*p*h)*K*a ≤ 9*(p*h)^2*v ∧ p*h*v + K*a < K*h := by
  obtain ⟨x,hx,y,hy,hxy⟩ := row_spread S v ha
  have hxv : k p K x = v := (mem_filter.mp hx).2
  have hyv : k p K y = v := (mem_filter.mp hy).2
  have hl := k_lower hp hh K y
  rw [hyv] at hl
  by_cases he : x.1.val = 0
  · have hv := hxv.symm.trans (k_vertex p K x he)
    rw [hv, mul_zero] at hl
    have hy0 : y.1.val = 0 := by
      by_contra hpos
      exact (Nat.mul_pos (Nat.sub_pos_of_lt hK) (Nat.pos_of_ne_zero hpos)).not_ge hl
    have ha0 : a = 0 := by omega
    rw [hv, ha0, mul_zero, mul_zero, mul_zero, mul_zero, zero_add]
    exact ⟨le_rfl, Nat.mul_pos (by omega) hh⟩
  have hu := k_upper hp hh hK.le x he
  rw [hxv] at hu
  constructor
  · have h₁ := Nat.mul_le_mul_left (K - 9*p*h) hu.le
    have h₂ := Nat.mul_le_mul_left K hl
    have h₃ := Nat.mul_le_mul_left ((K - 9*p*h)*K) hxy
    have h₄ := congrArg (· * (p*h*v)) (Nat.sub_add_cancel hK.le)
    linarith only [h₁,h₂,h₃,h₄]
  · have h₁ := Nat.mul_le_mul_left K (hxy.trans y.1.is_le)
    linarith only [hu,h₁]

/-- If more than `b` different heights each carry more than `a` points,
then the weighted diagram includes the moment `(a,b)`. -/
theorem budget (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2)
    (S : Finset (Col h)) (T : Finset ℕ) (hb : b < T.card)
    (ha : ∀ v ∈ T, a < (row p K S v).card) :
    q*a + p*b < K := by
  have hk := slope_pos hp hh hq hK
  obtain ⟨l,hl,u,hu,hlu⟩ := spread hb
  have hL := (row_bounds hp hh hk S l (ha l hl)).1
  have hU := (row_bounds hp hh hk S u (ha u hu)).2
  apply Nat.lt_of_mul_lt_mul_left (a := 9*h^2*p)
  have h₁ := Nat.mul_le_mul_right a hK
  have h₂ := Nat.mul_le_mul_left (9*(p*h)^2) hlu
  have h₃ := Nat.mul_lt_mul_of_pos_left hU (show 0 < 9*p*h by positivity)
  have h₄ := congrArg (· * (K*a)) (Nat.sub_add_cancel hk.le)
  linarith only [hL,h₁,h₂,h₃,h₄]

variable {L : Type*} [Field L] [CharZero L]

/-- Binomial moments at distinct natural numbers detect every coefficient.
Multiplying the rows by their factorials gives the falling-factorial
Vandermonde matrix. -/
theorem choose_vanish {X : Type*} (S : Finset X) (z : X → ℕ)
    (hz : Set.InjOn z S) (c : X → L)
    (hc : ∀ i, i < S.card → ∑ x ∈ S, ((z x).choose i : L) * c x = 0) :
    ∀ x ∈ S, c x = 0 := by
  let E := (Fintype.equivFin ↥S).symm
  let n := Fintype.card ↥S
  let u : Fin n → ℕ := fun i => z (E i)
  let v : Fin n → L := fun i => c (E i)
  have hu : Function.Injective u :=
    fun i j hij => E.injective (Subtype.ext (hz (E i).property (E j).property hij))
  let M := Matrix.of fun i j : Fin n => (descPochhammer L i).eval (u j : L)
  have hdet : M.det ≠ 0 :=
    TauCeti.det_descPochhammer_eval_ne_zero (Nat.cast_injective.comp hu)
  have hv : M.mulVec v = 0 := by
    funext i
    have hs : ∑ j, ((u j).choose i : L) * v j = 0 := by
      have hi : i.val < S.card := i.isLt.trans_eq (Fintype.card_coe S)
      exact (E.sum_comp (fun x : ↥S => ((z x).choose i : L) * c x)).trans
        ((sum_coe_sort S (fun x => ((z x).choose i : L) * c x)).trans (hc i hi))
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, ← mul_sum, hs,
      mul_zero, Pi.zero_apply]
  have hv0 : v = 0 := by
    by_contra hn
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hn,hv⟩)
  intro x hx
  obtain ⟨i,hi⟩ := E.surjective ⟨x,hx⟩
  simpa only [v, hi, Pi.zero_apply] using congrFun hv0 i

/-- Separate all occupied rows with a single univariate interpolation in
the second coordinate. -/
theorem row_moments (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2)
    (S : Finset (Col h)) (c : Col h → L)
    (hc : ∀ a b : ℕ, q*a+p*b < K →
      ∑ x ∈ S, c x * ((k p K x).choose b : L) * ((j x).choose a : L) = 0)
    (ha : ∀ v ∈ S.image (k p K), a < (row p K S v).card) :
    ∀ v ∈ S.image (k p K), ∑ x ∈ row p K S v, ((j x).choose a : L) * c x = 0 := by
  let T := S.image (k p K)
  apply choose_vanish T id (Set.injOn_id _)
  intro b hb
  have hbudget := budget hp hh hq hK S T hb ha
  have ht (x : Col h) (hx : x ∈ S) : k p K x ∈ T := mem_image_of_mem _ hx
  rw [← hc a b hbudget, ← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : k p K x = v := (mem_filter.mp hx).2
  rw [he, id_eq]
  ring

/-- **Weighted interpolation on the half-open triangle.** The coefficients
of `(1+w)^k (1+y)^j` with `p*b+q*a < K` detect every linear combination of
the Fourier columns. -/
theorem moments (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2)
    (c : Col h → L)
    (hc : ∀ a b : ℕ, q*a+p*b < K →
      ∑ x, c x * ((k p K x).choose b : L) * ((j x).choose a : L) = 0) :
    c = 0 := by
  classical
  by_contra hn
  let S := univ.filter fun x => c x ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hcS (a b : ℕ) (hab : q*a+p*b < K) :
      ∑ x ∈ S, c x * ((k p K x).choose b : L) * ((j x).choose a : L) = 0 := by
    refine (sum_subset (subset_univ S) ?_).trans (hc a b hab)
    intro x hx hxS
    have hzero : c x = 0 := by
      by_contra h
      exact hxS (mem_filter.mpr ⟨hx,h⟩)
    rw [hzero, zero_mul, zero_mul]
  obtain ⟨v,hv,hmin⟩ := (S.image (k p K)).exists_min_image (fun v => (row p K S v).card)
    (hs.image _)
  have hr (a : ℕ) (ha : a < (row p K S v).card) :
      ∑ x ∈ row p K S v, ((j x).choose a : L) * c x = 0 :=
    row_moments hp hh hq hK S c hcS (fun u hu => ha.trans_le (hmin u hu)) v hv
  obtain ⟨x,hx,hxv⟩ := mem_image.mp hv
  exact (mem_filter.mp hx).2
    (choose_vanish (row p K S v) j (row_injOn p K S v) c hr x (mem_filter.mpr ⟨hx,hxv⟩))

/-- The rows of the normalized weighted jet matrix, with indices `(a,b)`
for the monomials `y^a w^b`. -/
abbrev Row (p q K : ℕ) := {r : ℕ × ℕ // q*r.1+p*r.2 < K}

/-- The matrix of the binomial moments. -/
def matrix (L : Type*) [Field L] (p q h K : ℕ) : Matrix (Row p q K) (Col h) L :=
  Matrix.of fun r x => ((k p K x).choose r.val.2 : L) * ((j x).choose r.val.1 : L)

theorem matrix_injective (L : Type*) [Field L] [CharZero L] (hp : 0 < p) (hh : 0 < h)
    (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2) :
    Function.Injective (matrix L p q h K).mulVec := by
  change Function.Injective (matrix L p q h K).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro c hc
  apply moments hp hh hq hK
  intro a b hab
  have he := congrFun hc (⟨(a,b),hab⟩ : Row p q K)
  rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at he
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  simp only [matrix, Matrix.of_apply]
  ring

theorem matrix_rank (L : Type*) [Field L] [CharZero L] (hp : 0 < p) (hh : 0 < h)
    (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2) :
    (matrix L p q h K).rank = sections (3*h) := by
  rw [← Matrix.finrank_span_range_col, finrank_span_eq_card
    (Matrix.mulVec_injective_iff.mp (matrix_injective L hp hh hq hK)), card_col]

end SHGH36.Triangle
