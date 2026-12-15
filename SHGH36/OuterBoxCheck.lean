module

public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
The finite part of the supplement's bounded-order reduction. Only the lower
degree needs a finite check. If there are at most two sections at the upper
degree, three independent multiples exclude a section at the lower degree.
The remaining entries below record the heavy point count, order, and adjoint
degree, in that order.
-/

namespace SHGH36.Outer

def Ten (b m k : ℕ) : Prop :=
  b = 8 ∧ m = 5 ∧ k = 34 ∨
  b = 8 ∧ m = 6 ∧ k = 40 ∨
  b = 8 ∧ m = 17 ∧ k = 107 ∨
  b = 8 ∧ m = 29 ∧ k = 180 ∨
  b = 9 ∧ m = 23 ∧ k = 151 ∨
  b = 9 ∧ m = 28 ∧ k = 183 ∨
  b = 9 ∧ m = 33 ∧ k = 215 ∨
  b = 10 ∧ m = 20 ∧ k = 138 ∨
  b = 12 ∧ m = 21 ∧ k = 157 ∨
  b = 14 ∧ m = 7 ∧ k = 59

instance (b m k : ℕ) : Decidable (Ten b m k) := by
  unfold Ten
  infer_instance

namespace Box

def adjoint (n m : ℕ) : ℕ := (Nat.sqrt (4*(n*m*(m+1))+1)+3) / 2

/-- A sufficient test for `m√n + √q ≤ k`, free of radicals. -/
def fits (n q m k : ℕ) : Bool :=
  let t := n*m*m + q
  decide (t ≤ k*k) && decide (4*n*m*m*q ≤ (k*k-t)*(k*k-t))

def ok (b e m : ℕ) : Bool :=
  let n := 4*b+e
  let k := adjoint n m
  decide (n < 36) || decide (225 ≤ n) || decide (4*m*m ≤ n) ||
    fits n (b+e) m k || decide ((k-1)*k ≤ n*m*(m+1)+4) ||
    (decide (e = 5) && decide (Ten b m k))

def block (e : ℕ) : Bool :=
  (List.range 56).all fun b => (List.range 42).all fun i => ok b e (i+1)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem block2 : block 2 = true := by decide +kernel

theorem block3 : block 3 = true := by decide +kernel

theorem block5 : block 5 = true := by decide +kernel

theorem checked {b e m : ℕ} (hb : b < 56) (he : e = 2 ∨ e = 3 ∨ e = 5)
    (hm : 0 < m) (hm' : m ≤ 42) : ok b e m = true := by
  have h : block e = true := by
    rcases he with rfl | rfl | rfl
    · exact block2
    · exact block3
    · exact block5
  have h₁ := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  have h₂ := List.all_eq_true.mp h₁ (m-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hm] using h₂

end Box
end SHGH36.Outer
