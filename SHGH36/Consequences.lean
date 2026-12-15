module

public import SHGH36.Induction
public import SHGH36.Projective
public import SHGH36.Tate

@[expose] public section

/-! Consequences of the valuative construction for plane interpolation. -/

namespace SHGH36
open MvPolynomial
open scoped Real
noncomputable section

/-- Ordinary strict Nagata, including unequal prescribed multiplicities.
The order of a polynomial at a point is its actual Taylor order. -/
theorem nagata_strict {q : ℕ} (hq : 10 ≤ q) (P : Fin q → Plane ℂ) (hp : VeryGeneral P)
    {d : ℕ} (hd : 0 < d) (a : Fin q → ℕ)
    (hn : ¬ Function.Injective (jets P a d)) :
    (↑(∑ i, a i) : ℝ) < (d:ℝ)*√(q:ℝ) := by
  have h := weighted_zero (plane_valuations (4*q) (by omega)) hd P hp a hn
  have hs : √(4*q:ℕ) = 2*√(q:ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity),
      show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  unfold total at h
  linarith only [h]

theorem nagata_for_form {q : ℕ} (hq : 10 ≤ q) (P : Fin q → Plane ℂ) (hp : VeryGeneral P)
    {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) (hd : 0 < f.totalDegree)
    (a : Fin q → ℕ) (ha : ∀ i, Vanishes (P i) (a i) f) :
    (↑(∑ i, a i) : ℝ) < f.totalDegree * √(q:ℝ) :=
  nagata_strict hq P hp hd a
    (not_inj_iff.mpr ⟨⟨f,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩,
      fun he => hf (congrArg Subtype.val he), ha⟩)

/-- Weighted strict inequality with b heavy and e light points. This
includes all e≥2 once 4b+e>36, with no upper bound on e. -/
theorem weighted_volume {b e d : ℕ} (hn : 36 < 4*b+e) (he : 2 ≤ e)
    (P : Fin b ⊕ Fin e → Plane ℂ) (hp : VeryGeneral P)
    (hd : 0 < d) (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hs : ¬ Function.Injective (jets P (Sum.elim a c) d)) :
    2*(total a:ℝ)+total c < √(4*b+e:ℕ)*d :=
  weighted_strict hp he (plane_valuations _ hn) hd a c hs

theorem large_order {n m : ℕ} (hn : 36 ≤ n) (hm : n < 4*m^2)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d : ℕ) : Expected P d m :=
  large_order_of_valuations plane_valuations hn hm P hp d

theorem large_order_projective {n m : ℕ} (hn : 36 ≤ n) (hm : n < 4*m^2)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d : ℕ) :
    Module.finrank ℂ ↥(projectiveSystem P (fun _ => m) d) =
      (d+2).choose 2 - n * (m+1).choose 2 :=
  (large_order hn hm P hp d).projective

end
end SHGH36
