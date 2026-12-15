module

public import SHGH36.Critical

@[expose] public section

/-!
# The half-open triangle of Fourier indices

The vertical line of abscissa `h-e` has `9e` lattice points when `e > 0`.
At `e = 0` the triangle has the single vertex `(h,0)`. Integer inequalities
for the two sloping edges keep the open endpoint explicit.
-/

namespace SHGH36.Triangle

open Finset

/-- A column of the jet matrix is a point of the triangle. Its two indices
are the distance `e` from the right vertex and the offset on the vertical line. -/
abbrev Col (h : ℕ) := Σ e : Fin (h+1), Fin (if e.val = 0 then 1 else 9*e.val)

/-- The smallest integral height at distance `e`, rounding up from
`(K/(p*h)-9)*e`. -/
def first (p K h e : ℕ) := ((K - 9*p*h)*e + p*h - 1) / (p*h)

/-- The first coordinate of a lattice point. -/
def j {h : ℕ} (x : Col h) := h - x.1.val

/-- The second coordinate of a lattice point. -/
def k (p K : ℕ) {h : ℕ} (x : Col h) := first p K h x.1.val + x.2.val

theorem card_col (h : ℕ) : Fintype.card (Col h) = sections (3*h) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun e : ℕ => if e = 0 then 1 else 9*e)]
  have he (e : ℕ) : (if e = 0 then 1 else 9*e) =
      9*e + if e = 0 then 1 else 0 := by split <;> omega
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.succ_pos _))]
  have hc := sum_range_id_mul_two (h+1)
  rw [Nat.add_sub_cancel] at hc
  linarith only [hc, two_sections (3*h)]

variable {p q h K e : ℕ}

theorem slope_pos (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q) (hK : 9*h^2*p*q ≤ K^2) :
    9*p*h < K := by
  apply Nat.mul_self_lt_mul_self_iff.mp
  calc
    9*p*h * (9*p*h) = 9*h^2*p*(9*p) := by ring
    _ < 9*h^2*p*q := Nat.mul_lt_mul_of_pos_left hq (by positivity)
    _ ≤ K*K := by rwa [← sq]

@[simp] theorem first_zero (p K h : ℕ) : first p K h 0 = 0 := by
  simp only [first, mul_zero, zero_add]
  by_cases ht : p*h = 0
  · simp [ht]
  · exact Nat.div_eq_of_lt (by omega)

theorem first_lower (hp : 0 < p) (hh : 0 < h) (K e : ℕ) :
    (K - 9*p*h)*e ≤ p*h * first p K h e := by
  have ht := Nat.mul_pos hp hh
  have h₁ := Nat.lt_div_mul_add (a := (K - 9*p*h)*e + p*h - 1) ht
  rw [Nat.mul_comm _ (p*h)] at h₁
  unfold first
  omega

theorem first_upper (hp : 0 < p) (hh : 0 < h) (K e : ℕ) :
    p*h * first p K h e < (K - 9*p*h)*e + p*h := by
  have ht := Nat.mul_pos hp hh
  have h₁ := Nat.mul_div_le ((K - 9*p*h)*e + p*h - 1) (p*h)
  unfold first
  omega

theorem k_vertex (p K : ℕ) (x : Col h) (hx : x.1.val = 0) : k p K x = 0 := by
  have he : x.2.val < 1 := x.2.isLt.trans_eq (ite_eq_left hx)
  simp only [k, hx, first_zero, Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp he).le, zero_add]

theorem k_lower (hp : 0 < p) (hh : 0 < h) (K : ℕ) (x : Col h) :
    (K - 9*p*h)*x.1.val ≤ p*h * k p K x :=
  (first_lower hp hh K _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem k_upper (hp : 0 < p) (hh : 0 < h) (hK : 9*p*h ≤ K)
    (x : Col h) (hx : x.1.val ≠ 0) : p*h * k p K x < K*x.1.val := by
  have ht : x.2.val < 9*x.1.val := x.2.isLt.trans_eq (ite_eq_right hx)
  have h₁ := first_upper hp hh K x.1.val
  have h₂ := Nat.mul_le_mul_left (p*h) ht
  have h₃ := congrArg (· * x.1.val) (Nat.sub_add_cancel hK)
  rw [k, Nat.mul_add]
  linarith only [h₁, h₂, h₃]

/-- The offset parametrization never repeats a point. -/
theorem ext {x y : Col h} (hj : j x = j y) (hk : k p K x = k p K y) : x = y := by
  obtain ⟨e,r⟩ := x
  obtain ⟨e',r'⟩ := y
  change h - e.val = h - e'.val at hj
  have he : e = e' := Fin.ext (by omega)
  subst e'
  change first p K h e.val + r.val = first p K h e.val + r'.val at hk
  rw [show r = r' from Fin.ext (Nat.add_left_cancel hk)]

end SHGH36.Triangle
