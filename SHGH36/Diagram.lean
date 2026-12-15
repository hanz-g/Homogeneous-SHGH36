module

public import SHGH36.Diagram2
public import SHGH36.Diagram3
public import SHGH36.Diagram4
public import SHGH36.Diagram5
public import SHGH36.Diagram6
public import SHGH36.Diagram7
public import SHGH36.Diagram8
public import SHGH36.RoeSmallRange

@[expose] public section

/-!
# Interpolation by successive cuts of exponent diagrams

The seven tables certify the finite starting ranges for the nine-cluster
induction. Each certificate proves maximal rank simultaneously for every
number of points. See `docs/DIAGRAM.md` for the proof and certificate format.
-/

namespace SHGH36.Diagram

theorem plain_of_range {m D : ℕ} (h : InRange m D) : Plain m (stairs D) := by
  rcases h with ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, h4⟩ | ⟨rfl, hl, hu⟩ |
    ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩
  · exact checked2 hl hu
  · exact checked3 hl hu
  · exact checked4 h4
  · exact checked5 hl hu
  · exact checked6 hl hu
  · exact checked7 hl hu
  · exact checked8 hl hu

theorem base : Base := by
  intro m d n P hp h
  exact (plain_of_range h).expected hp

end SHGH36.Diagram
