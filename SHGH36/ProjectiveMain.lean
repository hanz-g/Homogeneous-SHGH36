module

public import SHGH36.Main
public import SHGH36.HomogeneousSystem

@[expose] public section

/-!
# Simultaneous homogeneous SHGH on arbitrary projective lifts

The exceptional equations can be fixed once for all degrees and orders.
Their separate homogeneity makes both the exceptional locus and the
calculated system independent of the choices of coordinate lifts.
-/

namespace SHGH36

/-- Dimension of the degree-d polynomials in all the point-ideal powers. -/
theorem homogeneous_SHGH_lifts {n : ℕ} (hn : 36 ≤ n)
    (x : Fin n → Fin 3 → ℂ) (hx : ProjectiveVeryGeneral x) (d m : ℕ) :
    Module.finrank ℂ ↥(homogeneousSystem x (fun _ => m) d) =
      (d+2).choose 2 - n * (m+1).choose 2 := by
  rw [hx.system_eq]
  exact homogeneous_SHGH_projective hn _ ((projectiveVeryGeneral_iff x).mp hx).2 d m

/-- A countable family of proper rational multihomogeneous zero sets,
a tuple in their complement, and the simultaneous formula for *every*
tuple in the complement. No genericity assumption occurs in the hypotheses. -/
theorem homogeneous_SHGH_very_general (n : ℕ) (hn : 36 ≤ n) :
    ∃ S : Set (ProjCoord (Fin n)), S.Countable ∧
      (∀ p ∈ S, p ≠ 0 ∧ Multihomogeneous p ∧
        ∃ x, (∀ i, x i ≠ 0) ∧ x ∉ projectiveZeroSet p) ∧
      (∃ x, x ∉ ⋃ p ∈ S, projectiveZeroSet p) ∧
      ∀ x, x ∉ ⋃ p ∈ S, projectiveZeroSet p →
        (∀ i, x i 0 ≠ 0) ∧ Function.Injective (affineTuple x) ∧
        ∀ d m : ℕ, Module.finrank ℂ ↥(homogeneousSystem x (fun _ => m) d) =
          (d+2).choose 2 - n * (m+1).choose 2 := by
  refine ⟨projectiveExceptions (Fin n), projectiveExceptions_countable _,
    fun _ hp => ⟨hp.1, hp.2, projectiveZeroSet_proper hp⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_projectiveVeryGeneral (Fin n)
    exact ⟨x, (projectiveVeryGeneral_iff_notMem_iUnion x).mp hx⟩
  · intro x h
    have hx := (projectiveVeryGeneral_iff_notMem_iUnion x).mpr h
    exact ⟨fun i => hx.ne_zero i 0, hx.distinct, homogeneous_SHGH_lifts hn x hx⟩

end SHGH36
