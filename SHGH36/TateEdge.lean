module

public import SHGH36.TateExponent

@[expose] public section

/-!
The endpoint term in multiplication by a theta series of level one.
Two products have identical initial frequency. In one of them a single
additional pair of shifts occurs through an explicit power of the
deformation parameter. Its frequency is the missing endpoint.
-/

namespace SHGH36.Tate

variable {D R r i j T : ℕ}

@[simp] theorem expo_first (D R r : ℕ) :
    expo D R r 0 1 = 2*(gap D R r:ℤ) := by simp [expo]

theorem expo_last (D R : ℕ) (hi : i+1 = 3*r) :
    expo D R r i (-1) = 2*((D:ℤ) - gap D R r) := by
  have h : (i:ℤ)+1 = 3*r := by exact_mod_cast hi
  unfold expo
  linarith only [congrArg ((D:ℤ) * ·) h]

private lemma low_positive {s a b D : ℤ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : D ≤ b)
    (hs : 0 < s) (h : s*(2*a + b*(s-1)) < 2*D) : s = 1 ∧ a < D := by
  by_cases he : s = 1
  · subst s
    simp only [sub_self, mul_zero, add_zero, one_mul] at h
    omega
  have hs' : 2 ≤ s := by omega
  have h₁ : D ≤ 2*a+b*(s-1) := by
    linarith only [ha, hb, mul_nonneg (hD.trans hb) (show 0 ≤ s-2 by omega)]
  exact (h.not_ge (mul_le_mul hs' h₁ hD hs.le)).elim

/-- Before order `2*D`, a nonconstant term can only come from a boundary
index, shifted once in the corresponding direction. -/
theorem expo_low (hg : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3*r)
    (hT : T < 2*D) {s : ℤ} (h : expo D R r i s ≤ (T:ℤ)) :
    s = 0 ∨ (s = 1 ∧ i = 0 ∧ 2*gap D R r ≤ T) ∨
      (s = -1 ∧ i+1 = 3*r ∧ 2*(D-gap D R r) ≤ T) := by
  let a := (gap D R r:ℤ) + (D:ℤ)*i
  let b := (D:ℤ)*3*r
  have hD : (0:ℤ) ≤ D := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : (D:ℤ) ≤ b := by
    unfold b
    linarith only [mul_nonneg hD (show 0 ≤ 3*(r:ℤ)-1 by omega)]
  have hab : 0 ≤ b-a := by
    unfold a b
    linarith only [show (gap D R r:ℤ) < D by exact_mod_cast hg.2,
      mul_le_mul_of_nonneg_left (show (i:ℤ)+1 ≤ 3*r by omega) hD]
  have h' : s*(2*a+b*(s-1)) < 2*(D:ℤ) :=
    lt_of_le_of_lt h (by exact_mod_cast hT)
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hn : -s*(2*(b-a)+b*(-s-1)) < 2*(D:ℤ) := by linarith only [h']
    obtain ⟨hs', ha'⟩ := low_positive hD hab hb (neg_pos.mpr hs) hn
    have hs₀ : s = -1 := by omega
    have hi₀ : i+1 = 3*r := by
      by_contra hi'
      unfold a b at ha'
      linarith only [ha', show (gap D R r:ℤ) < D by exact_mod_cast hg.2,
        mul_le_mul_of_nonneg_left (show (i:ℤ)+2 ≤ 3*r by omega) hD]
    rw [hs₀, expo_last D R hi₀] at h
    exact Or.inr (Or.inr ⟨hs₀, hi₀, by omega⟩)
  · exact Or.inl hs
  · obtain ⟨hs₀, ha'⟩ := low_positive hD ha hb hs h'
    have hi₀ : i = 0 := by
      by_contra hi'
      unfold a at ha'
      linarith only [ha', Int.natCast_nonneg (gap D R r),
        mul_nonneg hD (show 0 ≤ (i:ℤ)-1 by omega)]
    rw [hs₀, hi₀, expo_first] at h
    exact Or.inr (Or.inl ⟨hs₀, hi₀, by omega⟩)

/-- Data for the difference of the two products indexed by `(i,j)` and
`(i',j')`. Their first unequal coefficient occurs in degree `T`, from
shift `(s₀,0)` in the first product, and has target offset `k`. -/
structure Edge (D R r i j i' j' k T : ℕ) (s₀ : ℤ) : Prop where
  one_gap : 0 < gap D R 1 ∧ gap D R 1 < D
  level_gap : 0 < gap D R r ∧ gap D R r < D
  hi : i < 3
  hj : j < 3*r
  hi' : i' < 3
  hj' : j' < 3*r
  hk : k < 3*(r+1)
  pos : 0 < T
  freq0 : freq D R 1 i 0 + freq D R r j 0 = freq D R 1 i' 0 + freq D R r j' 0
  freq1 : freq D R 1 i s₀ + freq D R r j 0 = freq D R (r+1) k 0
  expo1 : expo D R 1 i s₀ + expo D R r j 0 = (T:ℤ)
  low : ∀ s t : ℤ, expo D R 1 i s + expo D R r j t ≤ (T:ℤ) →
    s = 0 ∧ t = 0 ∨ s = s₀ ∧ t = 0
  low' : ∀ s t : ℤ, expo D R 1 i' s + expo D R r j' t ≤ (T:ℤ) →
    s = 0 ∧ t = 0

theorem edge_right (hrpos : 0 < r)
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D)
    (hnext : 0 < gap D R (r+1) ∧ gap D R (r+1) < D)
    (hsum : gap D R 1 + gap D R r < D) :
    Edge D R r 0 (3*r-1) 1 (3*r-2) (3*r+2) (2*gap D R 1) 1 := by
  have he : first D R 1 + first D R r = first D R (r+1) := by
    rcases first_add (h₁.1.trans h₁.2) h₁ hr hnext with h | h
    · exact h.1
    · exact (hsum.not_ge h.2.le).elim
  have hT : 2*gap D R 1 < 2*D := by omega
  refine ⟨h₁, hr, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [freq_zero]
    omega
  · simp [freq]
    omega
  · simp
  · intro s t h
    have a := expo_low h₁ (by decide : 0 < 3*1) hT
      (le_trans (le_add_of_nonneg_right (expo_nonneg hr (by omega : 3*r-1 < 3*r) t)) h)
    have b := expo_low hr (by omega : 3*r-1 < 3*r) hT
      (le_trans (le_add_of_nonneg_left (expo_nonneg h₁ (by decide : 0 < 3*1) s)) h)
    omega
  · intro s t h
    have a := expo_low h₁ (by decide : 1 < 3*1) hT
      (le_trans (le_add_of_nonneg_right (expo_nonneg hr (by omega : 3*r-2 < 3*r) t)) h)
    have b := expo_low hr (by omega : 3*r-2 < 3*r) hT
      (le_trans (le_add_of_nonneg_left (expo_nonneg h₁ (by decide : 1 < 3*1) s)) h)
    omega

theorem edge_left (hrpos : 0 < r)
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D)
    (hnext : 0 < gap D R (r+1) ∧ gap D R (r+1) < D)
    (hsum : D < gap D R 1 + gap D R r) :
    Edge D R r 2 0 1 1 0 (2*(D-gap D R 1)) (-1) := by
  have he : first D R 1 + first D R r = first D R (r+1) + 1 := by
    rcases first_add (h₁.1.trans h₁.2) h₁ hr hnext with h | h
    · exact (hsum.not_ge h.2.le).elim
    · exact h.1
  have hT : 2*(D-gap D R 1) < 2*D := by omega
  refine ⟨h₁, hr, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [freq_zero]
    omega
  · simp [freq]
    omega
  · rw [expo_last D R (by decide : 2+1 = 3*1), expo_zero]
    omega
  · intro s t h
    have a := expo_low h₁ (by decide : 2 < 3*1) hT
      (le_trans (le_add_of_nonneg_right (expo_nonneg hr (by omega : 0 < 3*r) t)) h)
    have b := expo_low hr (by omega : 0 < 3*r) hT
      (le_trans (le_add_of_nonneg_left (expo_nonneg h₁ (by decide : 2 < 3*1) s)) h)
    omega
  · intro s t h
    have a := expo_low h₁ (by decide : 1 < 3*1) hT
      (le_trans (le_add_of_nonneg_right (expo_nonneg hr (by omega : 1 < 3*r) t)) h)
    have b := expo_low hr (by omega : 1 < 3*r) hT
      (le_trans (le_add_of_nonneg_left (expo_nonneg h₁ (by decide : 1 < 3*1) s)) h)
    omega

end SHGH36.Tate
