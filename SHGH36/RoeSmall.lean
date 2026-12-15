module

public import SHGH36.RoeSmallReduction
public import SHGH36.Diagram

@[expose] public section

/-! The verified diagram bounds supply the small-order base case of
the induction on the number of points. -/

namespace SHGH36

theorem small_base : SmallBase := small_base_of_diagram Diagram.base

theorem roe_small {n m : ℕ} (hn : 36 ≤ n) (hn' : n < 324) (hm : 4*m^2 ≤ n)
    (hm' : 2 ≤ m) (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d : ℕ) :
    Expected P d m := by
  have hu : m ≤ 8 := by
    by_contra! h
    have h₀ : 9*9 ≤ m*m := Nat.mul_le_mul h h
    rw [sq] at hm
    omega
  exact small_base n m hn hn' hm' hu hm P hp d

end SHGH36
