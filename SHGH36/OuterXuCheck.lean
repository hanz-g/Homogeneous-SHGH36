module

public import SHGH36.Discrete

@[expose] public section

/-! The light-point Xu bound gives a quadratic in the light total. Its
derivative and value at the integer lower endpoint suffice, even without
rounding up to the parity of the weighted total. -/

namespace SHGH36.Outer.XuCheck

def test (b l : ℕ) : Bool :=
  let n := 4*b+5
  let s := Check.sumCap b l
  let t := Check.lower b l s
  decide (5*s+2*b ≤ n*t) &&
    decide ((10*s+4*b)*t + 20*b*l*l < n*t*t + 5*s*s)

def table : Bool :=
  (List.range 5).all fun i => (List.range 60).all fun j => test (i+8) (j+1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem table_ok : table = true := by decide +kernel

/-- Multiplying `spread b l A B > B/5` by `20*b` and replacing `2*A` by
`s-B` gives this inequality. -/
theorem exclude {b l s B : ℕ} (hb : 8 ≤ b) (hb' : b ≤ 12) (hl : 0 < l)
    (hl' : l < 61) (hs : Check.sumCap b l = s) (hB : Check.lower b l s ≤ B) :
    (10*s+4*b)*B + 20*b*l*l < (4*b+5)*B*B + 5*s*s := by
  have h₁ := List.all_eq_true.mp table_ok (b-8) (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ (l-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb, Nat.sub_add_cancel hl, test, hs, Bool.and_eq_true,
    decide_eq_true_eq] at h₂
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hB
  linarith only [h₂.2, Nat.mul_le_mul_right u h₂.1, Nat.zero_le ((4*b+5)*u*u)]

end SHGH36.Outer.XuCheck
