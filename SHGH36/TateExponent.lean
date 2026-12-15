module

public import SHGH36.TateParameters

@[expose] public section

/-!
Integer frequencies and powers in the normalized theta series. Doubling
the exponent clears the only denominator. For multiplication one subtracts
the shift of the target frequency from both source indices.
-/

namespace SHGH36.Tate

def freq (D R r i : ℕ) (s : ℤ) : ℤ :=
  (first D R r:ℤ) + i + 3*(r:ℤ)*s

def expo (D R r i : ℕ) (s : ℤ) : ℤ :=
  s * (2*((gap D R r:ℤ) + (D:ℤ)*i) + (D:ℤ)*3*r*(s-1))

variable {D R r r' i i' j : ℕ} {s s' m : ℤ}

@[simp] theorem freq_zero (D R r i : ℕ) :
    freq D R r i 0 = (first D R r:ℤ) + i := by simp [freq]

@[simp] theorem expo_zero (D R r i : ℕ) : expo D R r i 0 = 0 := by simp [expo]

private lemma quadratic_bound {a b : ℤ} (ha : 0 < a) (hab : a < b) (s : ℤ) :
    |s| ≤ s*(2*a+b*(s-1)) := by
  have hb := ha.trans hab
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [abs_of_neg hs]
    have h₁ : 2*a+b*(s-1) ≤ -1 := by
      linarith only [show a+1 ≤ b by omega,
        mul_nonpos_of_nonneg_of_nonpos hb.le (show s+1 ≤ 0 by omega)]
    simpa using mul_le_mul_of_nonpos_left h₁ hs.le
  · simp
  · rw [abs_of_pos hs]
    have h₁ : 1 ≤ 2*a+b*(s-1) := by
      linarith only [show 1 ≤ a by omega, mul_nonneg hb.le (show 0 ≤ s-1 by omega)]
    simpa using mul_le_mul_of_nonneg_left h₁ hs.le

/-- The open endpoint bounds ensure at least linear growth in both directions. -/
theorem expo_ge_abs (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (s : ℤ) : |s| ≤ expo D R r i s := by
  unfold expo
  apply quadratic_bound
  · have : 0 < (gap D R r:ℤ) := by exact_mod_cast hg.1
    positivity
  · have h₁ : (gap D R r:ℤ) < D := by exact_mod_cast hg.2
    have h₂ : (i:ℤ)+1 ≤ 3*r := by exact_mod_cast (show i+1 ≤ 3*r from hi)
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg D)]

theorem expo_nonneg (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (s : ℤ) : 0 ≤ expo D R r i s :=
  (abs_nonneg _).trans (expo_ge_abs hg hi s)

theorem expo_eq_zero_iff (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (s : ℤ) : expo D R r i s = 0 ↔ s = 0 := by
  constructor
  · intro h
    exact abs_nonpos_iff.mp ((expo_ge_abs hg hi s).trans_eq h)
  · rintro rfl
    exact expo_zero _ _ _ _

theorem expo_pos_iff (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (s : ℤ) : 0 < expo D R r i s ↔ s ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (expo_nonneg hg hi s), ne_comm]
  exact not_congr (expo_eq_zero_iff hg hi s)

theorem finite_expo (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (n : ℕ) : Set.Finite {s : ℤ | (expo D R r i s).toNat ≤ n} := by
  refine (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset ?_
  intro s hs
  change (expo D R r i s).toNat ≤ n at hs
  exact abs_le.mp ((expo_ge_abs hg hi s).trans (by omega))

/-- Each integer occurs once, with an offset in the base column and an
integer shift. -/
theorem freq_decomp (D R : ℕ) (hr : 0 < r) (k : ℤ) :
    ∃! p : Fin (3*r) × ℤ, freq D R r p.1.val p.2 = k := by
  let x := k - (first D R r:ℤ)
  let d := 3*(r:ℤ)
  have hd : 0 < d := by unfold d; positivity
  have h₀ := Int.emod_nonneg x hd.ne'
  have h₁ := Int.emod_lt_of_pos x hd
  let i : Fin (3*r) := ⟨(x%d).toNat, by unfold d at h₁ ⊢; omega⟩
  have hi : (i.val:ℤ) = x%d := Int.toNat_of_nonneg h₀
  have hdiv := Int.emod_add_mul_ediv x d
  refine ⟨(i, x/d), ?_, ?_⟩
  · change (first D R r:ℤ) + i.val + d*(x/d) = k
    rw [hi, add_assoc, hdiv]
    unfold x
    omega
  · rintro ⟨j,t⟩ hj
    change (first D R r:ℤ) + j.val + d*t = k at hj
    have h : (j.val:ℤ)+d*t = x := by unfold x; omega
    have hj' : (j.val:ℤ) = x%d := by
      rw [← h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
        (show (j.val:ℤ) < d by unfold d; omega)]
    have he : j = i := Fin.ext (by omega)
    have ht : t = x/d := by
      apply mul_left_cancel₀ hd.ne'
      omega
    exact Prod.ext he ht

theorem freq_shift (h : freq D R r i s + freq D R r' i' s' = freq D R (r+r') j m) :
    freq D R r i (s-m) + freq D R r' i' (s'-m) = freq D R (r+r') j 0 := by
  unfold freq at h ⊢
  push_cast at h ⊢
  linarith only [h]

/-- Difference of exponents under a common shift, expressed in terms of the
full frequency so that the right side adds across factors. -/
theorem expo_sub (hD : 0 < D) (R r i : ℕ) (s m : ℤ) :
    expo D R r i s - expo D R r i (s-m) =
    m*(2*((D:ℤ)*freq D R r i s - (R:ℤ)*r) - (D:ℤ)*3*r*(m+1)) := by
  have hg : (D:ℤ)*first D R r = (R:ℤ)*r + gap D R r := by
    exact_mod_cast (gap_eq (R := R) (r := r) hD)
  have he : (gap D R r:ℤ) = (D:ℤ)*first D R r - (R:ℤ)*r := by linarith only [hg]
  unfold expo freq
  rw [he]
  ring

theorem expo_shift (hD : 0 < D)
    (h : freq D R r i s + freq D R r' i' s' = freq D R (r+r') j m) :
    expo D R r i s + expo D R r' i' s' =
      expo D R (r+r') j m + expo D R r i (s-m) + expo D R r' i' (s'-m) := by
  have ht := expo_sub hD R (r+r') j m m
  rw [sub_self, expo_zero, sub_zero, ← h, Nat.cast_add] at ht
  linarith only [ht, expo_sub hD R r i s m, expo_sub hD R r' i' s' m]

end SHGH36.Tate
