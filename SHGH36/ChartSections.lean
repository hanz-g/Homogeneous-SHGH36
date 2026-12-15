module

public import SHGH36.Projective

@[expose] public section

/-!
# Degree-`d` sections on the standard projective charts

Represent the homogeneous localizations of the ternary coordinate ring
inside their common fraction field. For a homogeneous ideal `I`, the
sections of the associated ideal sheaf twisted by `d` on `D₊(Xᵢ)` are
the fractions `F / Xᵢ^k` with `F ∈ I` homogeneous of degree `d+k`.
The restriction maps to overlaps preserve these fractions, so compatible
sections are represented by a single element of all three submodules.

The unrestricted gluing argument below uses only two distinct coordinates.
It shows that a common fraction has a polynomial representative of degree
`d`. Membership in the original ideal is a separate saturation question.
-/

namespace SHGH36.Sections

open MvPolynomial
noncomputable section

/-- Common fraction field in which we compare homogeneous fractions on
different standard opens of the projective plane. -/
abbrev Rat (K : Type*) [Field K] := FractionRing (Ternary K)

variable {K : Type*} [Field K]

/-- The degree-`d` part of the localization of a homogeneous ideal at `Xᵢ`,
embedded in the fraction field. The formula defines a submodule for every
ideal, as it uses only homogeneous numerators. -/
def chart (I : Ideal (Ternary K)) (d : ℕ) (i : Fin 3) : Submodule K (Rat K) where
  carrier := {s | ∃ k : ℕ, ∃ F : Ternary K, F ∈ I ∧ F.IsHomogeneous (d+k) ∧
    s * (algebraMap (Ternary K) (Rat K) (X i))^k = algebraMap (Ternary K) (Rat K) F}
  zero_mem' := ⟨0, 0, I.zero_mem, isHomogeneous_zero _ _ _, by rw [zero_mul, map_zero]⟩
  add_mem' := by
    rintro s t ⟨k, F, hI, hF, hs⟩ ⟨l, G, hJ, hG, ht⟩
    refine ⟨k+l, F * X i^l + G * X i^k,
      I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ hJ), ?_, ?_⟩
    · apply IsHomogeneous.add
      · simpa only [Nat.add_assoc] using hF.mul (isHomogeneous_X_pow i l)
      · rw [Nat.add_comm k l, ← Nat.add_assoc]
        exact hG.mul (isHomogeneous_X_pow i k)
    · rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, ← hs, ← ht, pow_add,
        mul_assoc, mul_assoc, mul_comm (_ ^ l) (_ ^ k)]
  smul_mem' := by
    rintro a s ⟨k, F, hI, hF, hs⟩
    refine ⟨k, C a * F, I.mul_mem_left _ hI, hF.C_mul a, ?_⟩
    rw [smul_mul_assoc, hs, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K (Ternary K) (Rat K)]
    rfl

variable {I : Ideal (Ternary K)} {d : ℕ} {i : Fin 3} {s : Rat K}

/-- Clear a power of the chart variable to test membership. -/
theorem mem_chart : s ∈ chart I d i ↔
    ∃ k : ℕ, ∃ F : Ternary K, F ∈ I ∧ F.IsHomogeneous (d+k) ∧
      s * (algebraMap (Ternary K) (Rat K) (X i))^k = algebraMap (Ternary K) (Rat K) F :=
  Iff.rfl

private theorem homogeneous_quotient {F : Ternary K} {k : ℕ}
    (h : (F * X i^k).IsHomogeneous (d+k)) : F.IsHomogeneous d := by
  have he := homogeneousComponent_of_mem (m := d+k)
    ((mem_homogeneousSubmodule _ _).mpr h)
  rw [ite_eq_left rfl, (isHomogeneous_X_pow i k).homogeneousComponent_mul_right,
    ite_eq_left (by omega), Nat.add_sub_cancel] at he
  have he' := mul_right_cancel₀ (pow_ne_zero k (X_ne_zero i)) he
  exact he' ▸ homogeneousComponent_isHomogeneous d F

/-- A compatible section of the twisted ideal on the three standard opens
comes from a degree-`d` polynomial on the unrestricted plane. The two
relatively prime denominators at coordinates zero and one suffice. -/
theorem glue (hs : ∀ i, s ∈ chart I d i) :
    ∃ F : Ternary K, F.IsHomogeneous d ∧ s = algebraMap (Ternary K) (Rat K) F := by
  obtain ⟨k, F, _, hF, hsF⟩ := mem_chart.mp (hs 0)
  obtain ⟨l, G, _, _, hsG⟩ := mem_chart.mp (hs 1)
  have he : F * X 1^l = G * X 0^k := by
    apply IsFractionRing.injective (Ternary K) (Rat K)
    rw [map_mul, map_mul, map_pow, map_pow, ← hsF, ← hsG, mul_right_comm]
  have hrel : IsRelPrime (X 0 : Ternary K) (X 1) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (mt X_dvd_X.mp (by decide))
  have hd : X 0^k ∣ F := hrel.pow.dvd_of_dvd_mul_right
    (show X 0^k ∣ F * X 1^l from he.symm ▸ dvd_mul_left _ _)
  obtain ⟨Q, hQ⟩ := hd
  rw [mul_comm] at hQ
  rw [hQ] at hF hsF
  refine ⟨Q, homogeneous_quotient hF, ?_⟩
  have hn : algebraMap (Ternary K) (Rat K) (X 0) ≠ 0 := by
    intro h
    exact X_ne_zero 0 (IsFractionRing.injective (Ternary K) (Rat K)
      (h.trans (map_zero _).symm))
  apply mul_right_cancel₀ (pow_ne_zero k hn)
  rw [hsF, map_mul, map_pow]

/-- For the structure sheaf twisted by `d`, compatible chart fractions
are exactly the images of homogeneous forms of degree `d`. -/
theorem glue_top_iff : (∀ i, s ∈ chart ⊤ d i) ↔
    ∃ F : Ternary K, F.IsHomogeneous d ∧ s = algebraMap (Ternary K) (Rat K) F := by
  refine ⟨glue, ?_⟩
  rintro ⟨F, hF, rfl⟩ i
  exact mem_chart.mpr ⟨0, F, Submodule.mem_top, hF, by rw [pow_zero, mul_one]⟩

end
end SHGH36.Sections
