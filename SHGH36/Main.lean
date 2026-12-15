module

public import SHGH36.Consequences
public import SHGH36.RoeSmall
public import SHGH36.Exceptional

@[expose] public section

/-!
# Homogeneous plane interpolation at thirty-six or more very general points

The same tuple works simultaneously in every degree and at every common
multiplicity. All dimensions are vector-space dimensions. Subtraction
of natural numbers truncates at zero.
-/

namespace SHGH36

/-- Theorem 1.1 in the simultaneous affine formulation. -/
theorem homogeneous_SHGH (n : ℕ) (hn : 36 ≤ n) : HomogeneousSHGH n :=
  shgh_of_base plane_valuations small_base n hn

/-- Maximal rank of the equal-order Taylor evaluation map. -/
theorem homogeneous_SHGH_rank {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d m : ℕ) :
    Module.finrank ℂ (LinearMap.range (eqJets P d m)) =
      min ((d+2).choose 2) (n * (m+1).choose 2) :=
  (expected_iff_rank P d m).mp (homogeneous_SHGH n hn P hp d m)

/-- The degree-d piece of the intersection of the m-th powers of the
point ideals of the projective points [1 : P i 0 : P i 1]. -/
theorem homogeneous_SHGH_projective {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d m : ℕ) :
    Module.finrank ℂ ↥(projectiveSystem P (fun _ => m) d) =
      (d+2).choose 2 - n * (m+1).choose 2 :=
  (homogeneous_SHGH n hn P hp d m).projective

/-- In particular there exists a *single* tuple of distinct complex points
satisfying the formula for all (d,m). -/
theorem exists_homogeneous_SHGH (n : ℕ) (hn : 36 ≤ n) :
    ∃ P : Fin n → Plane ℂ, VeryGeneral P ∧ Function.Injective P ∧ ∀ d m : ℕ,
      Module.finrank ℂ ↥(projectiveSystem P (fun _ => m) d) =
        (d+2).choose 2 - n * (m+1).choose 2 := by
  obtain ⟨P, hp⟩ := exists_veryGeneral (Fin n)
  exact ⟨P, hp, hp.distinct, homogeneous_SHGH_projective hn P hp⟩

end SHGH36
