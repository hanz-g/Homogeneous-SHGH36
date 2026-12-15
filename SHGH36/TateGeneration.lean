module

public import SHGH36.TateSpan
public import SHGH36.TateTheta
public import SHGH36.TateChart

@[expose] public section

/-!
# Generation of the theta germs in each positive level

The multiplication formula and the spanning theorem express every germ
as a combination of products of germs in the two lower levels. The
homogeneous coordinate `Z` clears the affine denominator at each step.
-/

noncomputable section

namespace SHGH36.Tate

open Finset MvPolynomial

variable {D R r : ℕ}

private lemma combine_products {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq η] (c : ι → κ → Scal) (d : ι → κ → η → Scal) (u : η → Series)
    (k : η) (hc : ∀ l, (∑ i, ∑ j, c i j * d i j l) = if l = k then 1 else 0) :
    (∑ i, ∑ j, c i j • ∑ l, d i j l • u l) = u k := by
  simp only [smul_sum, smul_smul]
  have he (i : ι) : (∑ j, ∑ l, (c i j * d i j l) • u l) =
      ∑ l, ∑ j, (c i j * d i j l) • u l := sum_comm
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_smul, hc]
  simp

private theorem germ_theta_mul
    (hg : ∀ s : ℕ, 1 ≤ s → s ≤ r+1 → 0 < gap D R s ∧ gap D R s < D)
    (hr : 0 < r) (i : Fin 3) (j : Fin (3*r)) :
    germ (theta D R 1 i) * germ (theta D R r j) =
      ∑ l : Fin (3*(r+1)), inc (structureCoeff D R 1 r i j l) •
        germ (theta D R (r+1) l) := by
  have ht := theta_mul (hg 1 le_rfl (by omega)) (hg r hr (by omega))
    (hg (1+r) (by omega) (by omega)) i.isLt j.isLt
  rw [Nat.add_comm 1 r] at ht
  rw [← map_mul, ht, map_sum]
  simp only [map_mul, germ_lift, PowerSeries.smul_eq_C_mul]

/-- The degree-`r+1` germs are linear combinations of products in degrees
`1` and `r`. -/
theorem germ_theta_decomp (hD : 0 < D) (hr : 0 < r)
    (hg : ∀ s : ℕ, 1 ≤ s → s ≤ r+1 → 0 < gap D R s ∧ gap D R s < D)
    (k : Fin (3*(r+1))) :
    ∃ c : Fin 3 → Fin (3*r) → Scal,
      (∑ i, ∑ j, c i j • (germ (theta D R 1 i) * germ (theta D R r j))) =
        germ (theta D R (r+1) k) := by
  obtain ⟨c, hc⟩ := span_product hD hr hg k
  refine ⟨c, ?_⟩
  simp_rw [germ_theta_mul hg hr]
  exact combine_products c
    (fun i j (l : Fin (3*(r+1))) => inc (structureCoeff D R 1 r i j l))
    (fun (l : Fin (3*(r+1))) => germ (theta D R (r+1) l)) k hc

private def evalSpace (X : Fin 2 → Series) (Z : Series) (s : ℕ) : Submodule Scal Series :=
  LinearMap.range ((LinearMap.mulLeft Scal (Z ^ s)).comp
    ((aeval X).toLinearMap.comp (restrictTotalDegree (Fin 2) Scal s).subtype))

private lemma evalSpace_mul {X : Fin 2 → Series} {Z a b : Series}
    (ha : a ∈ evalSpace X Z 1) (hb : b ∈ evalSpace X Z r) :
    a*b ∈ evalSpace X Z (r+1) := by
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  refine ⟨⟨g.val * f.val, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp g.property)
      ((mem_restrictTotalDegree _ _ _).mp f.property)))⟩, ?_⟩
  change Z^(r+1) * aeval X (g.val*f.val) =
    (Z^1 * aeval X f.val) * (Z^r * aeval X g.val)
  rw [pow_succ, pow_one, map_mul]
  ac_rfl

private lemma evalSpace_one (X : Fin 2 → Series) (Z : Series)
    (h₀ : Z = germ (theta D R 1 0)) (h₁ : Z * X 0 = germ (theta D R 1 1))
    (h₂ : Z * X 1 = germ (theta D R 1 2)) (i : ℕ) (hi : i < 3*1) :
    germ (theta D R 1 i) ∈ evalSpace X Z 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · refine ⟨⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, ?_⟩
    change Z^1 * aeval X (1 : MvPolynomial (Fin 2) Scal) = _
    rw [pow_one, map_one, mul_one, h₀]
  · refine ⟨⟨MvPolynomial.X 0, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, ?_⟩
    change Z^1 * aeval X (MvPolynomial.X 0 : MvPolynomial (Fin 2) Scal) = _
    rw [pow_one, aeval_X, h₁]
  · refine ⟨⟨MvPolynomial.X 1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, ?_⟩
    change Z^1 * aeval X (MvPolynomial.X 1 : MvPolynomial (Fin 2) Scal) = _
    rw [pow_one, aeval_X, h₂]

/-- Every normalized germ of positive level `r` comes from an affine
polynomial of degree at most `r`, after clearing the denominator `Z^r`. -/
theorem generate (hD : 0 < D) (hr : 0 < r)
    (hg : ∀ s : ℕ, 1 ≤ s → s ≤ r → 0 < gap D R s ∧ gap D R s < D)
    (X : Fin 2 → Series) (Z : Series) (h₀ : Z = germ (theta D R 1 0))
    (h₁ : Z * X 0 = germ (theta D R 1 1)) (h₂ : Z * X 1 = germ (theta D R 1 2))
    (i : ℕ) (hi : i < 3*r) :
    ∃ f : Forms Scal r, Z^r * MvPolynomial.aeval X f.val = germ (theta D R r i) := by
  change germ (theta D R r i) ∈ evalSpace X Z r
  have hone := evalSpace_one X Z h₀ h₁ h₂
  induction r, hr using Nat.le_induction generalizing i with
  | base => exact hone i hi
  | succ r hr ih =>
    obtain ⟨c, hc⟩ := germ_theta_decomp hD hr hg ⟨i, hi⟩
    rw [← hc]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    exact (evalSpace X Z (r+1)).smul_mem _ (evalSpace_mul (hone a a.isLt)
      (ih (fun s hs ht => hg s hs (by omega)) b b.isLt))

end SHGH36.Tate
