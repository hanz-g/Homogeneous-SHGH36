module

public import SHGH36.Reduction
public import SHGH36.RoeLarge

@[expose] public section

/-! The small-order step for nine nearly equal clusters. It descends in
the number of points without assuming the theorem at any smaller order. -/

namespace SHGH36

def SmallBase : Prop :=
  ∀ n m : ℕ, 36 ≤ n → n < 324 → 2 ≤ m → m ≤ 8 → 4*m^2 ≤ n →
    ∀ P : Fin n → Plane ℂ, VeryGeneral P → ∀ d, Expected P d m

theorem shgh_of_base (hv : PlaneValuations) (hs : SmallBase)
    (n : ℕ) (hn : 36 ≤ n) : HomogeneousSHGH n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply reduction hv hn
    intro m hm hmn P hp d
    rcases lt_or_ge n 324 with h | h
    · have hm' : m ≤ 8 := by
        have h₀ : m*m < 9*9 := by rw [sq] at hmn; omega
        by_contra! hb
        exact h₀.not_ge (Nat.mul_le_mul hb hb)
      exact hs n m hn h hm hm' hmn P hp d
    · exact roe_large h hmn (fun a ha hlt Q hQ d' => ih a hlt ha Q hQ d' m) P hp d

end SHGH36
