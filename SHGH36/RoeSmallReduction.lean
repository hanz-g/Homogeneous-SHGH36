module

public import SHGH36.Induction
public import SHGH36.RoeSmallRange

@[expose] public section

/-!
# Reduction to the finite diagrams

For fewer than 81 points use the full triangle. Otherwise split into
nine nearly equal clusters. Each cluster has between 9 and 36 points,
and its interpolation problem needs only two consecutive degrees.
-/

namespace SHGH36

variable {n m r D : ℕ}

private theorem diagram_range (hn : 9 ≤ n) (hu : n ≤ 80)
    (hw : 4*m^2 ≤ 9*n+8) (hs : n ≤ 36 ∨ 4*m^2 ≤ n)
    (hm : 2 ≤ m) (hm' : m ≤ 8) (hc : Critical n m r) (hl : r+1 ≤ D) (hh : D ≤ r+2) :
    Diagram.InRange m D := by
  have window (a b : ℕ) (ha : a*(a+1) ≤ n*m*(m+1)) (hb : n*m*(m+1) < b*(b+1)) :
      a ≤ D ∧ D ≤ b := by
    obtain ⟨hl', hh'⟩ := hc.bounds
    constructor
    · by_contra! h
      exact (ha.trans_lt hh').not_ge (Nat.mul_le_mul (by omega) (by omega))
    · by_contra! h
      exact (hl'.trans_lt hb).not_ge (Nat.mul_le_mul (by omega) (by omega))
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [Diagram.InRange] using window 6 22 (by omega) (by omega)
  · simpa [Diagram.InRange] using window 9 31 (by omega) (by omega)
  · -- At order four a cluster has at most 36 points, while an
    -- unclustered problem has at least 64.
    simp only [Diagram.InRange, Nat.reduceEqDiff, false_and, false_or, true_and, or_false]
    rcases hs with h | h
    · exact Or.inl (window 12 27 (by omega) (by omega))
    · exact Or.inr (window 35 40 (by omega) (by omega))
  · simpa [Diagram.InRange] using window 17 33 (by omega) (by omega)
  · simpa [Diagram.InRange] using window 25 39 (by omega) (by omega)
  · simpa [Diagram.InRange] using window 33 45 (by omega) (by omega)
  · simpa [Diagram.InRange] using window 44 51 (by omega) (by omega)

private theorem diagram_expected (hb : Diagram.Base) (hn : 9 ≤ n) (hu : n ≤ 80)
    (hw : 4*m^2 ≤ 9*n+8) (hs : n ≤ 36 ∨ 4*m^2 ≤ n)
    (hm : 2 ≤ m) (hm' : m ≤ 8) (P : Fin n → Plane ℂ) (hP : VeryGeneral P) (d : ℕ) :
    Expected P d m := by
  obtain ⟨r, hc⟩ := exists_critical (n := n) (m := m) (by omega) (by omega)
  exact of_critical hc
    (hb hP (diagram_range hn hu hw hs hm hm' hc le_rfl (by omega)))
    (hb hP (diagram_range hn hu hw hs hm hm' hc (by omega) le_rfl)) d

/-- Every small-order case below 324 points follows from the listed
finite diagrams. -/
theorem small_base_of_diagram (hb : Diagram.Base) : SmallBase := by
  intro n m hn hn' hm hm' hw P hp d
  rcases lt_or_ge n 81 with h | h
  · exact diagram_expected hb (by omega) (by omega) (by omega) (.inr hw) hm hm' P hp d
  have hreg (a : ℕ) (ha : n / 9 ≤ a) (ha' : a ≤ n / 9 + 1) : Roe.Regular a m := by
    obtain ⟨Q, hQ⟩ := exists_veryGeneral (Fin a)
    exact ⟨Q, diagram_expected hb (by omega) (by omega) (by omega) (.inl (by omega)) hm hm' Q hQ⟩
  exact Roe.of_adjacent (Roe.width_of_roe hn hw) (hreg _ le_rfl (by omega))
    (hreg _ (by omega) le_rfl) P hp d

end SHGH36
