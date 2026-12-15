module

public import SHGH36.OuterBoxCheck
public import SHGH36.Outer
public import SHGH36.Critical

@[expose] public section

/-!
Soundness of the supplement's bounded-order classification. The ordinary
residual test always works in the upper degree. In the lower degree the
integer tests leave only ten entries after the small-kernel reduction.
-/

namespace SHGH36.Outer

open scoped Real

variable {n q b e m r k : ℕ}

namespace Box

/-- The integer square root evaluates the critical adjoint degree exactly.
When the lower system is square the lower endpoint is included. -/
theorem adjoint_eq (hr : Critical n m r) : adjoint n m = r+3 := by
  obtain ⟨h₁, h₂⟩ := hr.bounds
  have hl : 2*r+3 ≤ Nat.sqrt (4*(n*m*(m+1))+1) :=
    Nat.le_sqrt.mpr (by linarith only [h₁])
  have hu : Nat.sqrt (4*(n*m*(m+1))+1) < 2*r+5 :=
    Nat.sqrt_lt.mpr (by linarith only [h₂])
  unfold adjoint
  omega

/-- Both squarings preserve the needed order. The first integer test also
rules out any truncation of the natural-number subtraction. -/
theorem fits_sound (h : fits n q m k = true) :
    (m:ℝ)*√(n:ℝ) + √(q:ℝ) ≤ (k:ℝ) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  have h₁' : (n:ℝ)*m*m + q ≤ (k:ℝ)*k := by exact_mod_cast h₁
  have h₂' := (Nat.cast_le (α := ℝ)).mpr h₂
  push_cast [Nat.cast_sub h₁] at h₂'
  have h₃ : 2*((m:ℝ)*√(n:ℝ))*√(q:ℝ) ≤ (k:ℝ)*k - ((n:ℝ)*m*m + q) := by
    apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr h₁')).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [h₂']
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [h₃]

theorem small (h : (r+3-1)*(r+3) ≤ n*m*(m+1)+4) :
    sections (r+1) ≤ n*length m + 2 := by
  rw [show r+3-1 = r+2 by omega] at h
  have hs : 2*sections (r+1) = (r+2)*(r+3) := two_sections (r+1)
  have ht : n*m*(m+1) = 2*(n*length m) := by
    rw [Nat.mul_assoc, ← two_length]
    ring
  omega

end Box

/-- The extra degree in the upper member of the critical pair suffices for
the ordinary residual test in every remainder class. -/
theorem residual_succ (hn : 36 ≤ n) (hx : √(n:ℝ) < 2*m) (hbe : n = 4*b+e)
    (he : e ≤ 5) (hr : Critical n m r) :
    (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ ((r+1:ℕ):ℝ)+3 := by
  have hx₀ : 6 ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hn
  have hq : √((b+e:ℕ):ℝ) ≤ √(n:ℝ)/2+1 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [add_sq, div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith only [hx₀, show (e:ℝ) ≤ 5 by exact_mod_cast he,
      show (n:ℝ) = 4*b+e by exact_mod_cast hbe]
  have hd := (hr.window (Or.inl rfl)).2
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)] at hd
  have h := critical_lower (u := 1/4) (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hd
    (by norm_num) (by linarith only [hx₀]) (by linarith only [hx])
  push_cast at hq ⊢
  linarith only [h, hq]

/-- Complete classification in the finite box. In the second alternative
the known upper dimension is at most two, so a nonzero form in degree `r`
would have too many independent multiples in degree `r+1`. -/
theorem box (hn : 36 ≤ n) (hn' : n < 225) (hm : 0 < m) (hm' : m ≤ 42)
    (hmn : n < 4*m^2) (hbe : n = 4*b+e) (he : e = 2 ∨ e = 3 ∨ e = 5)
    (hr : Critical n m r) :
    (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ ((r+1:ℕ):ℝ)+3 ∧
    ((m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ (r:ℝ)+3 ∨
     sections (r+1) ≤ n*length m + 2 ∨ e = 5 ∧ Ten b m (r+3)) := by
  have hx : √(n:ℝ) < 2*m := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    linarith only [show (n:ℝ) < 4*(m:ℝ)^2 by exact_mod_cast hmn]
  refine ⟨residual_succ hn hx hbe (by omega) hr, ?_⟩
  have hmn' : n < 4*m*m := by simpa only [sq, mul_assoc] using hmn
  have h := Box.checked (show b < 56 by omega) he hm hm'
  simp only [Box.ok, ← hbe, Box.adjoint_eq hr, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, not_lt.mpr hn, not_le.mpr hn', not_le.mpr hmn', false_or] at h
  rcases h with (h | h) | h
  · exact Or.inl (by simpa only [Nat.cast_add, Nat.cast_ofNat] using Box.fits_sound h)
  · exact Or.inr (Or.inl (Box.small h))
  · exact Or.inr (Or.inr h)

end SHGH36.Outer
