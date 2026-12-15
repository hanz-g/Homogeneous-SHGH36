module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact integer obstruction, without numerical square roots or an external oracle. -/

namespace SHGH36.Check

def sumCap (b l : Nat) := Nat.sqrt ((4*b+5)*l*l - 1)

def lower (b l s : Nat) :=
  (Nat.sqrt (1740*1740*(4*b+5)*l*l) + 19*l - 1740*s) / 20 + 1

/-- If s is the unique integer strictly below √n·l with gap at most 1, the
    subtraction by one in sumCap handles squares without a separate case. -/
theorem sumCap_eq {b l s : ℕ} (lo : s*s < (4*b+5)*l*l)
    (hi : (4*b+5)*l*l ≤ (s+1)*(s+1)) : sumCap b l = s := by
  unfold sumCap
  exact (Nat.eq_sqrt.mpr (by constructor <;> omega)).symm

/-- The lower bound on B after clearing the two denominators in (obB). -/
theorem lower_le {b l s B : ℕ} (hs : s*s < (4*b+5)*l*l)
    (h : Nat.sqrt (1740*1740*(4*b+5)*l*l) + 19*l < 20*B + 1740*s) :
    lower b l s ≤ B := by
  have hh : 1740*s ≤ Nat.sqrt (1740*1740*(4*b+5)*l*l) := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 1740*1740*(s*s) := by ring
      _ ≤ 1740*1740*((4*b+5)*l*l) := Nat.mul_le_mul_left _ hs.le
      _ = _ := by ring
  unfold lower
  omega

end SHGH36.Check
