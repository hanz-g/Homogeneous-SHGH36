module

public import SHGH36.TateThetaSum
public import SHGH36.TateExponent

@[expose] public section

/-!
# Formal theta series and their multiplication coefficients

For each offset we sum the Laurent monomials of frequencies `freq` with
formal exponents `expo`. A structure coefficient collects pairs of shifts
whose frequencies add to an unshifted frequency of the target level.
-/

noncomputable section

namespace SHGH36.Tate

open Finset PowerSeries

/-- The normalized Fourier series of the basis element of offset `i`. -/
def theta (D R r i : ℕ) : Fourier :=
  monomialSum (fun s : ℤ => (expo D R r i s).toNat)
    (fun s => LaurentPolynomial.T (freq D R r i s))

/-- Pairs summing to the frequency of the unshifted target term. -/
abbrev ShiftPairs (D R r r' i i' j : ℕ) :=
  {s : ℤ × ℤ // freq D R r i s.1 + freq D R r' i' s.2 = freq D R (r+r') j 0}

/-- The combined deformation exponent of a pair. -/
def pairExpo {D R r r' i i' j : ℕ} (s : ShiftPairs D R r r' i i' j) : ℕ :=
  (expo D R r i s.val.1).toNat + (expo D R r' i' s.val.2).toNat

/-- The scalar Fourier coefficient of the product at the unshifted target frequency. -/
def structureCoeff (D R r r' i i' j : ℕ) : Base :=
  monomialSum (fun s : ShiftPairs D R r r' i i' j => pairExpo s) (fun _ => 1)

variable {D R r r' i i' : ℕ}

theorem finite_pairExpo (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D) (hi : i < 3*r) (hi' : i' < 3*r') (j : ℕ) :
    FiniteBelow (fun s : ShiftPairs D R r r' i i' j => pairExpo s) :=
  (FiniteBelow.add (finite_expo hg hi) (finite_expo hg' hi')).subtype _

/-- A finite formula for every coefficient of a normalized theta series. -/
theorem coeff_theta (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r) (n : ℕ) :
    coeff n (theta D R r i) =
      ∑ s ∈ Icc (-(n:ℤ)) n, if expo D R r i s = (n:ℤ)
        then LaurentPolynomial.T (freq D R r i s) else 0 := by
  unfold theta
  rw [coeff_monomialSum_of_subset _ _ _ (Icc (-(n:ℤ)) n) (by
    intro s hs
    exact mem_Icc.mpr (abs_le.mp ((expo_ge_abs hg hi s).trans (by omega))))]
  refine sum_congr rfl fun s _ => ?_
  have := expo_nonneg hg hi s
  split_ifs <;> first | rfl | omega

/-- Only shift zero contributes at the special fiber. -/
theorem constantCoeff_theta (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r) :
    constantCoeff (theta D R r i) = LaurentPolynomial.T ((first D R r:ℤ) + i) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_theta hg hi]
  simp

/-- The coefficients count exactly the pairs with the specified total
frequency and exponent. -/
theorem coeff_structureCoeff (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D) (hi : i < 3*r) (hi' : i' < 3*r') (j n : ℕ) :
    coeff n (structureCoeff D R r r' i i' j) =
      (Nat.card {s : ℤ × ℤ //
        freq D R r i s.1 + freq D R r' i' s.2 = freq D R (r+r') j 0 ∧
        expo D R r i s.1 + expo D R r' i' s.2 = (n:ℤ)} : ℂ) := by
  rw [structureCoeff, coeff_monomialSum_one ℂ _ (finite_pairExpo hg hg' hi hi' j)]
  apply congrArg Nat.cast
  apply Nat.card_congr
  have he (s : ℤ × ℤ) : (expo D R r i s.1).toNat + (expo D R r' i' s.2).toNat = n ↔
      expo D R r i s.1 + expo D R r' i' s.2 = (n:ℤ) := by
    have := expo_nonneg hg hi s.1
    have := expo_nonneg hg' hi' s.2
    omega
  exact {
    toFun := fun s => ⟨s.val.val, s.val.property, (he _).mp s.property⟩
    invFun := fun s => ⟨⟨s.val, s.property.1⟩, (he _).mpr s.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The same count on a finite square, using the growth of both exponents. -/
theorem coeff_structureCoeff_box (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D) (hi : i < 3*r) (hi' : i' < 3*r') (j n : ℕ) :
    coeff n (structureCoeff D R r r' i i' j) =
      (((Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n).filter fun s =>
        freq D R r i s.1 + freq D R r' i' s.2 = freq D R (r+r') j 0 ∧
        expo D R r i s.1 + expo D R r' i' s.2 = (n:ℤ)).card : ℂ) := by
  rw [coeff_structureCoeff hg hg' hi hi' j n]
  let P (s : ℤ × ℤ) := freq D R r i s.1 + freq D R r' i' s.2 = freq D R (r+r') j 0 ∧
    expo D R r i s.1 + expo D R r' i' s.2 = (n:ℤ)
  let B := Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n
  have hs : {s | P s} = (↑(B.filter P) : Set (ℤ × ℤ)) := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, B, mem_product, mem_Icc]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have h₁ := expo_nonneg hg hi s.1
    have h₂ := expo_nonneg hg' hi' s.2
    have h₃ := h.2
    exact ⟨abs_le.mp ((expo_ge_abs hg hi s.1).trans (by omega)),
      abs_le.mp ((expo_ge_abs hg' hi' s.2).trans (by omega))⟩
  change (Nat.card ↥{s | P s} : ℂ) = ((B.filter P).card : ℂ)
  rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset]

end SHGH36.Tate
