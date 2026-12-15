module

public import SHGH36.Generic
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

/-! A countable exceptional family and an actual simultaneous choice over ℂ. -/

namespace SHGH36
open Cardinal
noncomputable section

theorem countable_polynomials (ι : Type) [Countable ι] : Countable (MvPolynomial ι ℚ) := by
  apply mk_le_aleph0_iff.mp
  exact MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)

theorem independent_complex (ι : Type*) [Countable ι] :
    ∃ x : ι → ℂ, AlgebraicIndependent ℚ x := by
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hκ : Infinite κ := by
    refine ⟨fun hfin => ?_⟩
    let R := Algebra.adjoin ℚ (Set.range x)
    have hR : Countable R := by
      have := countable_polynomials κ
      exact Countable.of_equiv _ hx.1.aevalEquiv.toEquiv
    have halg : Algebra.IsAlgebraic R ℂ := hx.isAlgebraic
    have h : #ℂ ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max R ℂ).trans
      (max_le mk_le_aleph0 le_rfl)
    rw [mk_complex] at h
    exact (not_le_of_gt aleph0_lt_continuum) h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  exact ⟨_,hx.1.comp ((Infinite.natEmbedding κ) ∘ f) ((Infinite.natEmbedding κ).injective.comp hf)⟩

theorem exists_veryGeneral (ι : Type*) [Countable ι] :
    ∃ P : ι → Plane ℂ, VeryGeneral P := by
  obtain ⟨x,hx⟩ := independent_complex (ι × Fin 2)
  exact ⟨fun i j => x (i,j), hx⟩

theorem veryGeneral_iff {ι : Type*} (P : ι → Plane ℂ) :
    VeryGeneral P ↔ ∀ p : Coord ι, p ≠ 0 → specialize P p ≠ 0 := by
  rw [VeryGeneral, algebraicIndependent_iff]
  exact ⟨fun h p hp he => hp (h p he),fun h p he => by_contra fun hp => h p hp he⟩

theorem exceptional_countable (ι : Type) [Countable ι] :
    Countable {p : Coord ι // p ≠ 0} := by
  have := countable_polynomials (ι × Fin 2)
  infer_instance

end
end SHGH36
