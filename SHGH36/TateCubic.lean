module

public import SHGH36.TateCubicBasis
public import SHGH36.TateTheta
public import SHGH36.TateEdgeCoeff

@[expose] public section

/-!
# The Hesse cubic relation for the Fourier theta series

The three cubes and the mixed product all have Fourier frequencies
divisible by three. At level three, this selects three of the nine
theta functions. The cubes specialize to the same three monomials,
so they give a basis of this summand over the deformation ring.
-/

namespace SHGH36.Tate
open Finset PowerSeries
noncomputable section

namespace Cubic

variable {D R i j k l : ℕ}

/-- The nine coefficients in a product of three level-one sections. -/
def tripleCoeff (D R i j k l : ℕ) : Base :=
  ∑ m : Fin 6, structureCoeff D R 1 1 j k m * structureCoeff D R 1 2 i m l

theorem triple_expand
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    theta D R 1 i * theta D R 1 j * theta D R 1 k =
      ∑ l : Fin 9, lift (tripleCoeff D R i j k l) * theta D R 3 l := by
  have h₁ := hg 1 (by decide) (by decide)
  have h₂ := hg 2 (by decide) (by decide)
  have h₃ := hg 3 (by decide) (by decide)
  rw [mul_assoc, theta_mul h₁ h₁ h₂ hj hk, mul_sum]
  simp only [tripleCoeff, map_sum, map_mul, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_left_comm (theta D R 1 i), theta_mul h₁ h₂ h₃ hi m.isLt, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_assoc]

theorem tripleCoeff_zero
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (h : (i+j+k)%3 = 0)
    (hl : (first D R 3+l)%3 ≠ 0) :
    tripleCoeff D R i j k l = 0 := by
  have h₁ := hg 1 (by decide) (by decide)
  have h₂ := hg 2 (by decide) (by decide)
  apply sum_eq_zero
  intro m _
  by_cases hm : (first D R 1+j+first D R 1+k)%3 = (first D R 2+m.val)%3
  · rw [structureCoeff_eq_zero_of_mod (k:=l) h₁ h₂ hi m.isLt (by norm_num; omega), mul_zero]
  · rw [structureCoeff_eq_zero_of_mod (k:=m.val) h₁ h₁ hj hk hm, zero_mul]

/-- Each of the three divisible frequencies is three times one of the
initial frequencies at level one. -/
def offset (D R : ℕ) (i : Fin 3) : ℕ := 3 * first D R 1 - first D R 3 + 3 * i.val

theorem triple_bounds (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D) :
    first D R 3 ≤ 3 * first D R 1 ∧ 3 * first D R 1 ≤ first D R 3 + 2 := by
  have h₁ := hg 1 (by decide) (by decide)
  have h₂ := hg 2 (by decide) (by decide)
  have h₃ := hg 3 (by decide) (by decide)
  have h₁₂ := first_add hD h₁ h₁ h₂
  have h₂₃ := first_add hD h₁ h₂ h₃
  norm_num at h₁₂ h₂₃
  omega

theorem offset_lt (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D)
    (i : Fin 3) : offset D R i < 9 := by
  have := triple_bounds hD hg
  unfold offset
  omega

/-- The level-three sections with frequencies divisible by three. -/
def selected (D R : ℕ) (i : Fin 3) : Fourier := theta D R 3 (offset D R i)

theorem triple_span (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (h : (i+j+k)%3 = 0) :
    ∃ v, theta D R 1 i * theta D R 1 j * theta D R 1 k = combine (selected D R) v := by
  let e : Fin 3 → Fin 9 := fun t => ⟨offset D R t, offset_lt hD hg t⟩
  have he : Function.Injective e := by
    intro a b hab
    have h' : offset D R a = offset D R b := congrArg Fin.val hab
    unfold offset at h'
    omega
  refine ⟨fun t => tripleCoeff D R i j k (e t), ?_⟩
  rw [triple_expand hg hi hj hk, combine]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
  intro l hl
  have hmod : (first D R 3 + l.val)%3 ≠ 0 := by
    intro hl'
    apply hl
    refine ⟨⟨l.val / 3, by omega⟩, Fin.ext ?_⟩
    have := triple_bounds hD hg
    change 3 * first D R 1 - first D R 3 + 3 * (l.val / 3) = l.val
    omega
  rw [tripleCoeff_zero hg hi hj hk h hmod, map_zero, zero_mul]

/-- The mixed product specializes to the middle of the three cubes. -/
theorem cubic_full (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D) :
    ∃ a b c : Base, constantCoeff a = 0 ∧ constantCoeff b = 1 ∧ constantCoeff c = 0 ∧
      theta D R 1 0 * theta D R 1 1 * theta D R 1 2 =
        lift a * theta D R 1 0 ^ 3 + lift b * theta D R 1 1 ^ 3 + lift c * theta D R 1 2 ^ 3 := by
  let F : Fin 3 → Fourier := fun i => theta D R 1 i ^ 3
  let k : Fin 3 → ℤ := fun i => 3 * ((first D R 1:ℤ) + i.val)
  have hk : Function.Injective k := by
    intro i j h
    unfold k at h
    omega
  have h₁ := hg 1 (by decide) (by decide)
  have h₃ := hg 3 (by decide) (by decide)
  have hQ (i : Fin 3) : constantCoeff (selected D R i) = LaurentPolynomial.T (k i) := by
    rw [selected, constantCoeff_theta h₃ (offset_lt hD hg i)]
    have := triple_bounds hD hg
    apply congrArg LaurentPolynomial.T
    unfold offset k
    omega
  have hF (i : Fin 3) : constantCoeff (F i) = LaurentPolynomial.T (k i) := by
    rw [show F i = _ from rfl, map_pow, constantCoeff_theta h₁ i.isLt, LaurentPolynomial.T_pow]
    norm_num [k]
  have hspan (i : Fin 3) : ∃ v, F i = combine (selected D R) v := by
    rw [show F i = theta D R 1 i * theta D R 1 i * theta D R 1 i by unfold F; ring]
    exact triple_span hD hg i.isLt i.isLt i.isLt (by omega)
  have hP : constantCoeff (theta D R 1 0 * theta D R 1 1 * theta D R 1 2) =
      LaurentPolynomial.T (k 1) := by
    rw [map_mul, map_mul, constantCoeff_theta (i:=0) h₁ (by decide),
      constantCoeff_theta (i:=1) h₁ (by decide), constantCoeff_theta (i:=2) h₁ (by decide),
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    apply congrArg LaurentPolynomial.T
    norm_num [k]
    ring
  have hP' := triple_span (i:=0) (j:=1) (k:=2) hD hg (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨x,hx,hc⟩ := reexpand _ _ k hk hQ hF hspan 1 hP hP'
  refine ⟨x 0, x 1, x 2, by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, ?_⟩
  rw [combine, Fin.sum_univ_three] at hx
  exact hx

end Cubic

/-- The cubic relation with vanishing special-fibre coefficient of the last cube. -/
theorem cubic_relation {D R : ℕ} (hD : 0 < D)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 0 < gap D R r ∧ gap D R r < D) :
    ∃ a b c : Base, constantCoeff c = 0 ∧
      theta D R 1 0 * theta D R 1 1 * theta D R 1 2 =
        lift a * theta D R 1 0 ^ 3 + lift b * theta D R 1 1 ^ 3 + lift c * theta D R 1 2 ^ 3 := by
  obtain ⟨a,b,c,_,_,hc,h⟩ := Cubic.cubic_full hD hg
  exact ⟨a,b,c,hc,h⟩

end
end SHGH36.Tate
