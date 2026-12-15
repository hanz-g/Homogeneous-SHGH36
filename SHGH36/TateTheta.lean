module

public import SHGH36.TateThetaDef

@[expose] public section

/-!
# Multiplication formula for the normalized formal theta series

Write each frequency of a product uniquely as a normalized target frequency
and a common shift. Removing that shift from both factors produces a term in
the scalar coefficient. This decomposition preserves both the Fourier
monomial and the total exponent of the deformation variable.
-/

noncomputable section

namespace SHGH36.Tate

variable {D R r r' i i' : ℕ}

private abbrev ProductIndex (D R r r' i i' : ℕ) :=
  Σ j : Fin (3*(r+r')), ShiftPairs D R r r' i i' j × ℤ

/-- Restore the common shift in the two factors. -/
private def unshift (x : ProductIndex D R r r' i i') : ℤ × ℤ :=
  (x.2.1.val.1 + x.2.2, x.2.1.val.2 + x.2.2)

private theorem freq_unshift (x : ProductIndex D R r r' i i') :
    freq D R r i (unshift x).1 + freq D R r' i' (unshift x).2 =
      freq D R (r+r') x.1 x.2.2 := by
  have h := x.2.1.property
  unfold freq at h ⊢
  unfold unshift
  push_cast at h ⊢
  linarith only [h]

private theorem unshift_bijective (hrr : 0 < r+r') :
    Function.Bijective (unshift : ProductIndex D R r r' i i' → ℤ × ℤ) := by
  constructor
  · rintro ⟨j, s, m⟩ ⟨j', s', m'⟩ h
    have hfr : freq D R (r+r') j m = freq D R (r+r') j' m' := by
      have hx := freq_unshift (D := D) (R := R) (r := r) (r' := r')
        (i := i) (i' := i') ⟨j, s, m⟩
      rw [h] at hx
      exact hx.symm.trans (freq_unshift ⟨j', s', m'⟩)
    obtain ⟨_, _, hu⟩ := freq_decomp D R hrr (freq D R (r+r') j' m')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hu (j, m) hfr).trans (hu (j', m') rfl).symm)
    have hs : s = s' := Subtype.ext (Prod.ext
      (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h)))
    rw [hs]
  · rintro ⟨s, s'⟩
    obtain ⟨⟨j,m⟩, hm, _⟩ := freq_decomp D R hrr (freq D R r i s + freq D R r' i' s')
    exact ⟨⟨j, ⟨(s-m, s'-m), freq_shift hm.symm⟩, m⟩,
      Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩

private theorem expo_unshift (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D)
    (htot : 0 < gap D R (r+r') ∧ gap D R (r+r') < D)
    (hi : i < 3*r) (hi' : i' < 3*r') (x : ProductIndex D R r r' i i') :
    pairExpo x.2.1 + (expo D R (r+r') x.1 x.2.2).toNat =
      (expo D R r i (unshift x).1).toNat + (expo D R r' i' (unshift x).2).toNat := by
  have he := expo_shift (hg.1.trans hg.2) (freq_unshift x)
  dsimp only [unshift] at he ⊢
  simp only [add_sub_cancel_right] at he
  unfold pairExpo
  have := expo_nonneg hg hi x.2.1.val.1
  have := expo_nonneg hg' hi' x.2.1.val.2
  have := expo_nonneg htot x.1.isLt x.2.2
  have := expo_nonneg hg hi (x.2.1.val.1 + x.2.2)
  have := expo_nonneg hg' hi' (x.2.1.val.2 + x.2.2)
  omega

private theorem structureCoeff_mul_theta (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D)
    (htot : 0 < gap D R (r+r') ∧ gap D R (r+r') < D)
    (hi : i < 3*r) (hi' : i' < 3*r') (j : Fin (3*(r+r'))) :
    lift (structureCoeff D R r r' i i' j) * theta D R (r+r') j =
      monomialSum (fun x : ShiftPairs D R r r' i i' j × ℤ =>
        pairExpo x.1 + (expo D R (r+r') j x.2).toNat)
        (fun x => LaurentPolynomial.T (freq D R (r+r') j x.2)) := by
  have he := finite_pairExpo hg hg' hi hi' j
  rw [lift, structureCoeff, theta, monomialSum_map he,
    monomialSum_mul he (finite_expo htot j.isLt)]
  simp only [map_one, one_mul]

/-- Multiplication in the normalized theta basis, over the formal base ring. -/
theorem theta_mul (hg : 0 < gap D R r ∧ gap D R r < D)
    (hg' : 0 < gap D R r' ∧ gap D R r' < D)
    (htot : 0 < gap D R (r+r') ∧ gap D R (r+r') < D)
    (hi : i < 3*r) (hi' : i' < 3*r') :
    theta D R r i * theta D R r' i' =
      ∑ j : Fin (3*(r+r')), lift (structureCoeff D R r r' i i' j) * theta D R (r+r') j := by
  let I (j : Fin (3*(r+r'))) := ShiftPairs D R r r' i i' j × ℤ
  let e (j : Fin (3*(r+r'))) (x : I j) := pairExpo x.1 + (expo D R (r+r') j x.2).toNat
  let c (j : Fin (3*(r+r'))) (x : I j) : LaurentPolynomial ℂ :=
    LaurentPolynomial.T (freq D R (r+r') j x.2)
  have he (j : Fin (3*(r+r'))) : FiniteBelow (e j) :=
    FiniteBelow.add (finite_pairExpo hg hg' hi hi' j) (finite_expo htot j.isLt)
  symm
  calc
    _ = ∑ j, monomialSum (e j) (c j) :=
      Finset.sum_congr rfl fun j _ => structureCoeff_mul_theta hg hg' htot hi hi' j
    _ = _ := by
      rw [monomialSum_sigma e he c, theta, theta,
        monomialSum_mul (finite_expo hg hi) (finite_expo hg' hi')]
      refine monomialSum_bij unshift (unshift_bijective (by omega))
        (expo_unshift hg hg' htot hi hi') fun x => ?_
      dsimp only [c]
      rw [← LaurentPolynomial.T_add, freq_unshift]

end SHGH36.Tate
