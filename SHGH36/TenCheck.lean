module

public import SHGH36.OuterBoxCheck
public import SHGH36.Discrete

@[expose] public section

/-! Ten residual adjoints in the supplement.
The proof uses only one candidate (A₀,B₀) per degree. At the vertex the
weighted sum is rounded down and the negative intersection is exactly −1.
The last three strict/weak tests give the value and the two directional
derivatives of 5b(P−B/5). -/

namespace SHGH36.TenCheck

def vertex (b m k l : ℕ) : Bool :=
  let s := Check.sumCap b l
  let α := 2*m+1
  let β := m+1
  let u := k*l+1
  let A := β*s-u
  let B := 2*u-α*s
  decide (β*s < u) ||
    (decide (α*s ≤ 2*u) &&
     decide (5*b*l*l+b*B < 5*A*A+b*B*B) &&
     decide (10*A+2*b ≤ 4*b*B) &&
     decide (10*β*A+α*b ≤ 2*α*b*B))

def block (b m k : ℕ) := (List.range 159).all fun i => vertex b m k (i+1)

/-- Starting at degree 160 the shifted Cauchy bound fails, with
positive leading coefficient and positive first derivative. -/
def tail (b m k : ℕ) : Prop :=
  let T := b*(2*m+1)^2 + 5*(m+1)^2
  let V := 2*k*160+2-(m+1)
  T < k*k ∧ m+1 ≤ 2*k*160+2 ∧
    T*(20*160*160+1) < 5*V*V ∧ 2*160*T ≤ k*V

instance (b m k : ℕ) : Decidable (tail b m k) := by
  unfold tail
  infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem checked {b m k : ℕ} (ht : Outer.Ten b m k) :
    0 < b ∧ tail b m k ∧ block b m k = true := by
  rcases ht with h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem at_degree {b m k l : ℕ} (ht : Outer.Ten b m k) (hl : 0 < l) (hu : l < 160) :
    vertex b m k l = true := by
  have h := (checked ht).2.2
  have hi : l-1 ∈ List.range 159 := List.mem_range.mpr (by omega)
  simpa only [Nat.sub_add_cancel hl] using List.all_eq_true.mp h (l-1) hi

end SHGH36.TenCheck
