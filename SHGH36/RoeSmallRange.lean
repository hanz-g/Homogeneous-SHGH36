module

public import SHGH36.Jets

@[expose] public section

/-!
The finite list of diagram checks. The second argument is the number of
rows of the full triangle, one more than the polynomial degree.
-/

namespace SHGH36.Diagram

def InRange (m D : ℕ) : Prop :=
  (m = 2 ∧ 6 ≤ D ∧ D ≤ 22) ∨
  (m = 3 ∧ 9 ≤ D ∧ D ≤ 31) ∨
  (m = 4 ∧ ((12 ≤ D ∧ D ≤ 27) ∨ (35 ≤ D ∧ D ≤ 40))) ∨
  (m = 5 ∧ 17 ≤ D ∧ D ≤ 33) ∨
  (m = 6 ∧ 25 ≤ D ∧ D ≤ 39) ∨
  (m = 7 ∧ 33 ≤ D ∧ D ≤ 45) ∨
  (m = 8 ∧ 44 ≤ D ∧ D ≤ 51)

instance (m D : ℕ) : Decidable (InRange m D) := by
  unfold InRange
  infer_instance

def Base : Prop :=
  ∀ {m d n : ℕ} {P : Fin n → Plane ℂ}, VeryGeneral P → InRange m (d+1) → Expected P d m

end SHGH36.Diagram
