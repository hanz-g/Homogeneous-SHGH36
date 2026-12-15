module

public import SHGH36.Explicit
public import SHGH36.GlobalSections
public import SHGH36.GenericOpen

@[expose] public section

/-!
# Homogeneous SHGH for at least 36 points

The point ideals live in the ternary polynomial ring. Global sections
are the intersection of the degree-d parts of the three standard
localizations in its fraction field. For the homogeneous polynomial
formulation see `homogeneous_SHGH_projPlane_simultaneous`.
-/

namespace SHGH36

/-- The global sections formula on the projective plane. -/
theorem homogeneous_SHGH_h0_projPlane {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → ProjPlane) (hp : ProjPlane.VeryGeneral P) (d m : ℕ) :
    Sections.h0 (⨅ i, ProjPlane.ideal (P i) ^ m) d =
      (d+2).choose 2 - n * (m+1).choose 2 :=
  homogeneous_SHGH_h0 hn (fun i => (P i).rep) hp d m

/-- **Homogeneous SHGH, simultaneous global sections version.**

For each n ≥ 36, outside one countable union of proper projective equation
loci, every tuple consists of distinct points and gives the predicted h⁰
for every degree and common multiplicity. The complement is nonempty.
Subtraction in ℕ takes the positive part of the dimension prediction. -/
theorem homogeneous_SHGH_global (n : ℕ) (hn : 36 ≤ n) :
    ∃ E : Set (Set (Fin n → ProjPlane)), E.Countable ∧
      (∀ Z ∈ E, Z ≠ Set.univ ∧ ∃ p : projectiveExceptions (Fin n), Z = ProjPlane.zeroSet p) ∧
      (∃ P, P ∉ ⋃₀ E) ∧
      ∀ P, P ∉ ⋃₀ E → Function.Injective P ∧
        ∀ d m : ℕ, Sections.h0 (⨅ i, ProjPlane.ideal (P i) ^ m) d =
          (d+2).choose 2 - n * (m+1).choose 2 := by
  refine ⟨ProjPlane.exceptional (Fin n), ProjPlane.exceptional_countable _, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨p, rfl⟩ := hZ
    exact ⟨ProjPlane.exceptional_proper ⟨p, rfl⟩, p, rfl⟩
  · obtain ⟨P, hp⟩ := ProjPlane.exists_veryGeneral (Fin n)
    exact ⟨P, (ProjPlane.veryGeneral_iff P).mp hp⟩
  · intro P hP
    have hp := (ProjPlane.veryGeneral_iff P).mpr hP
    exact ⟨hp.distinct, homogeneous_SHGH_h0_projPlane hn P hp⟩

end SHGH36
