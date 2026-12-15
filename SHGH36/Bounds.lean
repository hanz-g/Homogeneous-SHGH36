module

public import SHGH36.Discrete
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Bounds for §5. The tests here are on arbitrary nonnegative integral
multiplicity sums. No bound on the interpolation degree or order is imposed. -/

namespace SHGH36

noncomputable def spread (b l A B : ℝ) : ℝ := A^2/b + B^2/5 - l^2

namespace Check

lemma sqrtWindow {b x : ℝ} (hb : 8 ≤ b) (hb' : b ≤ 12)
    (hx : 0 ≤ x) (hx2 : x^2 = 4*b+5) : 200/33 < x ∧ x < 73/10 := by
  constructor
  · nlinarith
  · nlinarith

/-- Completing the square around the volume ray, leaving only the variance
of the five light points. This avoids any approximation of √n. -/
lemma varianceBound {b l x A B σ : ℝ} (hb : 0 < b)
    (hx : 0 < x) (hx2 : x^2 = 4*b+5) (hs : 2*A+B = x*l-σ) :
    (B-5*(l/x))^2/5 - 2*(l/x)*σ ≤ spread b l A B := by
  have he : spread b l A B =
      (A-2*b*(l/x))^2/b + (B-5*(l/x))^2/5 - 2*(l/x)*σ := by
    unfold spread
    have hσ : σ = x*l-(2*A+B) := by linarith
    rw [hσ]
    field_simp
    ring_nf
    grind
  rw [he]
  linarith [div_nonneg (sq_nonneg (A-2*b*(l/x))) hb.le]

lemma exact_cap {b l s : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx2 : x^2 = 4*(b:ℝ)+5)
    (hs : (s:ℝ) < x*l) (hg : x*l-(s:ℝ) < 1) : sumCap b l = s := by
  have h : (x*l)^2 = (4*(b:ℝ)+5)*l*l := by rw [mul_pow, hx2]; ring
  apply sumCap_eq
  · have hu : (s:ℝ)*s < (4*(b:ℝ)+5)*l*l := by
      rw [← h, ← sq (s:ℝ)]
      exact sq_lt_sq₀ (by positivity) (by positivity) |>.mpr hs
    exact_mod_cast hu
  · have hu : (4*(b:ℝ)+5)*l*l ≤ ((s:ℝ)+1)*(s+1) := by
      rw [← h, ← sq]
      exact sq_le_sq₀ (by positivity) (by positivity) |>.mpr (by linarith)
    exact_mod_cast hu

lemma exact_lower {b l s B : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx2 : x^2 = 4*(b:ℝ)+5)
    (hs : (s:ℝ) < x*l)
    (hB : 19*(l:ℝ)/20 + 87*(x*l-s) < B) : lower b l s ≤ B := by
  have h : (x*l)^2 = (4*(b:ℝ)+5)*l*l := by rw [mul_pow, hx2]; ring
  have hu : (s:ℝ)*s < (4*(b:ℝ)+5)*l*l := by
    rw [← h, ← sq]
    exact sq_lt_sq₀ (by positivity) (by positivity) |>.mpr hs
  apply lower_le (by exact_mod_cast hu)
  let T := 1740*1740*(4*b+5)*l*l
  have hT : (T : ℝ) = (1740*(x*l))^2 := by
    unfold T
    push_cast
    rw [mul_pow, h]
    ring
  have hle : (T.sqrt : ℝ)^2 ≤ (T:ℝ) := by exact_mod_cast Nat.sqrt_le' T
  rw [hT] at hle
  have hw := (sq_le_sq₀ (by positivity : 0 ≤ (T.sqrt:ℝ))
    (by positivity : 0 ≤ 1740*(x*l))).mp hle
  have ht : (T.sqrt:ℝ)+19*l < 20*B+1740*s := by linarith
  exact_mod_cast ht

end Check
end SHGH36
