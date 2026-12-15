module

public import SHGH36.Critical

@[expose] public section

/-!
Numerical inequalities for adjoint interpolation. The first estimate bounds
the rank of the pairing by a quarter of the square of the adjoint degree.
The second uses nefness against a form of degree at most half that degree.
-/

namespace SHGH36

open Finset

variable {ι : Type*} [Fintype ι]

private lemma cast_adjoint_sum (w a : ι → ℕ) (ha : ∀ i, a i ≤ w i + 1) :
    ((∑ i, a i * (w i + 1 - a i) : ℕ) : ℝ) =
      ∑ i, (a i:ℝ) * ((w i:ℝ) + 1 - a i) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul, Nat.cast_sub (ha i), Nat.cast_add, Nat.cast_one]

theorem adjoint_quarter (w a : ι → ℕ) (k : ℕ) (ha : ∀ i, a i ≤ w i + 1)
    (hbig : ∑ i, ((w i:ℝ)+1)^2 < (k:ℝ)^2) :
    4 * (∑ i, a i * (w i + 1 - a i)) < k^2 := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat, cast_adjoint_sum w a ha, Nat.cast_pow, mul_sum]
  refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) hbig
  linarith only [sq_nonneg ((w i:ℝ)+1-2*a i)]

private lemma adjoint_bound (w a : ι → ℝ) (k t : ℝ)
    (ht : 0 < t) (htk : 2*t ≤ k) (hbig : ∑ i, (w i)^2 < k^2)
    (hnef : ∑ i, w i*a i ≤ k*t) :
    ∑ i, a i * (w i - a i) < t * (k - t) := by
  have hk : 0 < k := by linarith only [ht, htk]
  have hsq : 0 ≤ k^2 * (∑ i, (a i)^2) - 2*(k*t)*(∑ i, w i*a i) +
      t^2 * (∑ i, (w i)^2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro i _
    linarith only [sq_nonneg (k*a i-t*w i)]
  have eq : ∑ i, a i*(w i-a i) = (∑ i, w i*a i) - ∑ i, (a i)^2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eq]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg k)
  linarith only [hsq, mul_pos (sq_pos_of_pos ht) (sub_pos.mpr hbig),
    mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr htk)) (sub_nonneg.mpr hnef)]

/-- A form of degree `t` under the half-degree threshold cannot carry the
local lengths required by the global lower bound on the pairing rank. -/
theorem adjoint_strict (w a : ι → ℕ) (k t : ℕ) (ht : 0 < t) (htk : 2*t ≤ k)
    (ha : ∀ i, a i ≤ w i + 1) (hbig : ∑ i, ((w i:ℝ)+1)^2 < (k:ℝ)^2)
    (hnef : ∑ i, ((w i:ℝ)+1)*a i ≤ (k:ℝ)*t) :
    ∑ i, a i * (w i + 1 - a i) < t * (k - t) := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [cast_adjoint_sum w a ha, Nat.cast_mul, Nat.cast_sub (show t ≤ k by omega)]
  exact adjoint_bound (fun i => (w i:ℝ)+1) (fun i => (a i:ℝ)) _ _
    (by exact_mod_cast ht) (by exact_mod_cast htk) hbig hnef

end SHGH36
