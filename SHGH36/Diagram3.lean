module

public import SHGH36.DiagramVerify

@[expose] public section

/-! Finite certificates for the required degree interval. The two numbers
in each plan entry are a count of forward sweeps and a zero-based index
in the tail table. Each row in a tail gives x, lower y, length and budget.
The three flags choose swapped axes and reversed x and y order. -/

namespace SHGH36.Diagram

private def tails3 : List Tail := [
  ⟨[1,1,1], [
    ⟨⟨false,false,true⟩,
      [⟨0,0,1,3⟩,⟨1,0,1,2⟩,⟨2,0,1,1⟩]⟩
  ]⟩,
  ⟨[3,7,6,5,4,3,2,1], [
    ⟨⟨true,false,true⟩,
      [⟨0,0,8,3⟩,⟨1,0,7,2⟩,⟨2,0,6,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩,⟨6,1,1,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨0,0,5,3⟩,⟨1,0,5,2⟩,⟨2,0,5,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩,⟨6,1,1,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨0,0,2,2⟩,⟨1,0,3,3⟩,⟨2,0,4,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩,⟨6,1,1,0⟩]⟩,
    ⟨⟨false,false,true⟩,
      [⟨0,2,1,1⟩,⟨1,2,5,3⟩,⟨2,2,4,2⟩,⟨3,3,2,0⟩,⟨4,3,1,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨2,1,2,2⟩,⟨3,1,4,3⟩,⟨4,3,1,1⟩]⟩,
    ⟨⟨false,false,true⟩,
      [⟨1,3,1,3⟩]⟩
  ]⟩,
  ⟨[3,6,6,5,4,3,2,1], [
    ⟨⟨true,false,true⟩,
      [⟨0,0,8,3⟩,⟨1,0,7,2⟩,⟨2,0,6,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨0,0,5,3⟩,⟨1,0,5,2⟩,⟨2,0,5,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨0,0,2,2⟩,⟨1,0,3,3⟩,⟨2,0,4,1⟩,⟨3,1,4,0⟩,⟨4,1,3,0⟩,⟨5,1,2,0⟩]⟩,
    ⟨⟨false,false,true⟩,
      [⟨0,2,1,1⟩,⟨1,2,4,3⟩,⟨2,2,4,2⟩,⟨3,3,2,0⟩,⟨4,3,1,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨2,1,2,2⟩,⟨3,2,3,3⟩,⟨4,3,1,1⟩]⟩
  ]⟩,
  ⟨[1,3,5,4,3,2,1], [
    ⟨⟨true,false,true⟩,
      [⟨0,0,7,3⟩,⟨1,1,5,2⟩,⟨2,1,4,1⟩,⟨3,2,2,0⟩,⟨4,2,1,0⟩]⟩,
    ⟨⟨true,false,true⟩,
      [⟨0,0,4,3⟩,⟨1,1,3,2⟩,⟨2,1,3,1⟩,⟨3,2,2,0⟩,⟨4,2,1,0⟩]⟩,
    ⟨⟨false,false,true⟩,
      [⟨0,0,1,1⟩,⟨1,1,2,2⟩,⟨2,2,3,3⟩,⟨3,3,1,0⟩]⟩,
    ⟨⟨false,false,true⟩,
      [⟨3,3,1,3⟩]⟩
  ]⟩,
  ⟨[1,2,1], [
    ⟨⟨false,false,true⟩,
      [⟨0,0,1,2⟩,⟨1,0,2,3⟩,⟨2,0,1,1⟩]⟩
  ]⟩
]

private def plan3 : List (ℕ × ℕ) := [
  (7,0),(4,1),(6,2),(8,2),(12,3),(17,0),(15,2),(22,4),(25,0),(28,0),
  (31,4),(30,2),(38,0),(39,3),(41,2),(45,2),(51,3),(58,0),(58,2),(67,4),
  (72,0),(77,0),(82,4)
]

private theorem tails3_ok : tails3.all (Tail.check 3) = true := by decide +kernel

private theorem plan3_ok : tickets 3 9 31 tails3 plan3 = true := by decide +kernel

theorem checked3 {D : ℕ} (hl : 9 ≤ D) (hu : D ≤ 31) : Plain 3 (stairs D) :=
  tickets_sound tails3_ok plan3_ok hl hu

end SHGH36.Diagram
