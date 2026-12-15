module

public import SHGH36.DiagramVerify

@[expose] public section

/-! Finite certificates for the required degree interval. The two numbers
in each plan entry are a count of forward sweeps and a zero-based index
in the tail table. Each row in a tail gives x, lower y, length and budget.
The three flags choose swapped axes and reversed x and y order. -/

namespace SHGH36.Diagram

private def tails2 : List Tail := [
  ⟨[], []⟩,
  ⟨[1], [
    ⟨⟨false,false,true⟩,
      [⟨0,0,1,2⟩]⟩
  ]⟩
]

private def plan2 : List (ℕ × ℕ) := [
  (7,0),(9,1),(12,0),(15,0),(18,1),(22,0),(26,0),(30,1),(35,0),(40,0),
  (45,1),(51,0),(57,0),(63,1),(70,0),(77,0),(84,1)
]

private theorem tails2_ok : tails2.all (Tail.check 2) = true := by decide +kernel

private theorem plan2_ok : tickets 2 6 22 tails2 plan2 = true := by decide +kernel

theorem checked2 {D : ℕ} (hl : 6 ≤ D) (hu : D ≤ 22) : Plain 2 (stairs D) :=
  tickets_sound tails2_ok plan2_ok hl hu

end SHGH36.Diagram
