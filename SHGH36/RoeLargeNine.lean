module

public import SHGH36.RoeLargeCubic
public import SHGH36.Critical
public import SHGH36.Submod

@[expose] public section

/-! Estimates at the nine centres in the large-point reduction. Specialize
to the cubic and remove it repeatedly. At the final step it suffices to
count the conditions along the remaining cubic. -/

namespace SHGH36.Roe
open MvPolynomial Module PowerGraph
noncomputable section

variable {ι : Type*} {d : ℕ}

/-- Dimension of the interpolation kernel with unequal orders. -/
abbrev nullity (P : ι → Plane ℂ) (w : ι → ℕ) (d : ℕ) :=
  finrank ℂ (LinearMap.ker (jets P w d))

theorem nullity_le [Finite ι] {P : ι → Plane ℂ} (hP : VeryGeneral P)
    (Q : ι → Plane ℂ) (w : ι → ℕ) (d : ℕ) : nullity P w d ≤ nullity Q w d := by
  have h := hP.rank_ge Q w d
  unfold jetRank at h
  have := (jets P w d).finrank_range_add_finrank_ker
  have := (jets Q w d).finrank_range_add_finrank_ker
  unfold nullity
  omega

/-- The first nine positive integer parameters on the cubic. -/
def cubic : Fin 9 → Plane ℂ := fun i => point 3 ((i.val + 1 : ℕ) : ℂ)

private def extra (s : ℕ) : Fin s → Plane ℂ := fun i => point 3 ((i.val + 10 : ℕ) : ℂ)

private theorem extra_dvd (hd : 0 < d) (w : Fin 9 → ℕ) (hw : ∑ i, w i ≤ 3 * d)
    (f : Forms ℂ d) (hf : f ∈ LinearMap.ker (jets cubic w d))
    (hg : f ∈ LinearMap.ker (eqJets (extra (3 * d - ∑ i, w i)) d 1)) :
    equation ℂ 3 ∣ f.val := by
  let s := 3 * d - ∑ i, w i
  let t : Fin 9 ⊕ Fin s → ℕ := Sum.elim (fun i => i.val + 1) (fun j => j.val + 10)
  let v : Fin 9 ⊕ Fin s → ℕ := Sum.elim w (fun _ => 1)
  have ht : Function.Injective t := by
    rintro (i | i) (j | j) h <;> simp [t] at h ⊢ <;> omega
  have ht0 : ∀ i, 0 < t i := by rintro (i | i) <;> simp [t]
  have hv : ∑ i, v i = 3 * d := by
    rw [Fintype.sum_sum_type]
    simp [v, s, Nat.add_sub_of_le hw]
  apply cubic_dvd hd ht ht0 hv ((mem_restrictTotalDegree _ _ _).1 f.property)
  rintro (i | i)
  · exact mem_system.mp hf i
  · exact mem_system.mp hg i

/-- On the original kernel, at most `3d - ∑w` extra values make the cubic
a fixed component. Any subspace containing the resulting multiples gives
an upper bound. -/
private theorem restrict_bound (hd : 0 < d) (w : Fin 9 → ℕ) (hw : ∑ i, w i ≤ 3 * d)
    (A : Submodule ℂ (Forms ℂ d))
    (hA : ∀ f ∈ LinearMap.ker (jets cubic w d), equation ℂ 3 ∣ f.val → f ∈ A) :
    nullity cubic w d + ∑ i, w i ≤ 3 * d + finrank ℂ A := by
  let U := LinearMap.ker (jets cubic w d)
  let G := eqJets (extra (3 * d - ∑ i, w i)) d 1
  have hle : U ⊓ LinearMap.ker G ≤ A :=
    fun f hf => hA f hf.1 (extra_dvd hd w hw f hf.1 hf.2)
  have hup := Submodule.finrank_le (U.map G)
  rw [dim_eqRows, show length 1 = 1 from rfl, Nat.mul_one] at hup
  have := finrank_map_add_finrank_inf_ker U G
  have := Submodule.finrank_mono hle
  change finrank ℂ U + _ ≤ _
  omega

private theorem degree_dvd {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hd : f.totalDegree ≤ d) (he : f = equation ℂ 3 * g) :
    3 + g.totalDegree ≤ d := by
  have hq : equation ℂ 3 ≠ 0 := fun h0 => hf (by rw [he, h0, zero_mul])
  have hg : g ≠ 0 := fun h0 => hf (by rw [he, h0, mul_zero])
  rw [he, ← weightedTotalDegree_one, Weighted.degree_mul _ hq hg,
    weightedTotalDegree_one, weightedTotalDegree_one] at hd
  exact (Nat.add_le_add_right (degree_equation ℂ 3) _).trans hd

private def mulCubic (d : ℕ) : Forms ℂ d →ₗ[ℂ] Forms ℂ (d + 3) :=
  ((LinearMap.mulLeft ℂ (equation ℂ 3)).comp
    (restrictTotalDegree (Fin 2) ℂ d).subtype).codRestrict _ fun g =>
      (mem_restrictTotalDegree _ _ _).2 <| by
        change (equation ℂ 3 * g.val).totalDegree ≤ d + 3
        rw [Nat.add_comm]
        refine (totalDegree_mul _ _).trans
          (Nat.add_le_add ?_ ((mem_restrictTotalDegree _ _ _).1 g.property))
        exact (totalDegree_sub _ _).trans (by simp)

/-- Remove one copy of the cubic after imposing the missing simple
conditions on it. -/
theorem peel (w : Fin 9 → ℕ) (d : ℕ) (hw : ∑ i, w i ≤ 3 * (d + 3)) :
    nullity cubic w (d + 3) + ∑ i, w i ≤
      3 * (d + 3) + nullity cubic (fun i => w i - 1) d := by
  let U := LinearMap.ker (jets cubic (fun i => w i - 1) d)
  refine le_trans (restrict_bound (by omega) w hw (U.map (mulCubic d)) ?_)
    (Nat.add_le_add_left (Submodule.finrank_map_le _ _) _)
  intro f hf hdvd
  by_cases hz : f.val = 0
  · rw [show f = 0 from Subtype.ext hz]
    exact Submodule.zero_mem _
  obtain ⟨g, hg⟩ := hdvd
  have hdeg := degree_dvd hz ((mem_restrictTotalDegree _ _ _).1 f.property) hg
  let p : Forms ℂ d := ⟨g, (mem_restrictTotalDegree _ _ _).2 (by omega)⟩
  rw [Submodule.mem_map]
  refine ⟨p, mem_system.mpr fun i => divide_equation ?_, Subtype.ext hg.symm⟩
  exact hg ▸ mem_system.mp hf i

private theorem sections_three (d : ℕ) : sections (d + 3) = sections d + 3 * (d + 3) := by
  rw [sections_succ (d + 2), sections_succ (d + 1), sections_succ d]
  omega

private theorem trivial_bound (w : Fin 9 → ℕ) (d : ℕ) :
    nullity cubic w d ≤ sections d :=
  (Submodule.finrank_le _).trans_eq (dim_forms ℂ d)

/-- Count just the tangential conditions on the cubic, with multiplicity.
This includes the borderline case. -/
theorem tangential (w : Fin 9 → ℕ) (hw : ∑ i, w i ≤ 3 * d) :
    nullity cubic w d + ∑ i, w i ≤ sections d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := trivial_bound w 0
    omega
  by_cases h3 : 3 ≤ d
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h3
    have hp := peel w r hw
    rw [sections_three]
    exact hp.trans <| by
      rw [Nat.add_comm (sections r)]
      exact Nat.add_le_add_left (trivial_bound _ _) _
  · have hA : ∀ f ∈ LinearMap.ker (jets cubic w d), equation ℂ 3 ∣ f.val →
        f ∈ (⊥ : Submodule ℂ (Forms ℂ d)) := by
      rintro f _ ⟨g, hg⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      by_contra hn
      have := degree_dvd hn ((mem_restrictTotalDegree _ _ _).1 f.property) hg
      omega
    have hb := restrict_bound hd w hw ⊥ hA
    rw [finrank_bot, Nat.add_zero] at hb
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> exact hb

/-- Removing `k` copies of the cubic and counting one more restriction
gives a linear bound in the total multiplicity. -/
theorem cubic_bound (k d : ℕ) (w : Fin 9 → ℕ) (hk : ∀ i, k ≤ w i)
    (hw : ∑ i, w i ≤ 3 * d) :
    nullity cubic w d + (k + 1) * (∑ i, w i) ≤ sections d + 9 * length k := by
  induction k generalizing d w with
  | zero => simpa [length] using tangential w hw
  | succ k ih =>
    have h3 : 3 ≤ d := by
      have hl : ∑ _i : Fin 9, 1 ≤ ∑ i, w i :=
        Finset.sum_le_sum fun i _ => Nat.le_trans (by omega) (hk i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hl
      omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h3
    let v (i : Fin 9) := w i - 1
    have hwi (i : Fin 9) : w i = v i + 1 :=
      (Nat.sub_add_cancel ((Nat.succ_pos k).trans_le (hk i))).symm
    have hwv : ∑ i, w i = ∑ i, v i + 9 := by
      calc
        _ = ∑ i, (v i + 1) := Finset.sum_congr rfl fun i _ => hwi i
        _ = _ := by simp [Finset.sum_add_distrib]
    have hv (i : Fin 9) : k ≤ v i := by
      have := hk i
      have := hwi i
      omega
    have hi := ih r v hv (by omega)
    have ht := peel w r hw
    change nullity cubic w (r + 3) + _ ≤ _ + nullity cubic v r at ht
    rw [sections_three, length_succ, Nat.add_mul (k + 1), one_mul,
      hwv, Nat.mul_add (k + 1)]
    rw [hwv] at ht
    rw [Nat.mul_comm (k + 1) 9]
    omega

/-- The same bound for very general centres, with arbitrary total order.
The larger orders give injectivity by weak Nagata. -/
theorem nine_total (P : Fin 9 → Plane ℂ) (hP : VeryGeneral P)
    (k d : ℕ) (w : Fin 9 → ℕ) (hk : ∀ i, k ≤ w i) :
    nullity P w d ≤ sections d + 9 * length k - (k + 1) * (∑ i, w i) := by
  by_cases hinj : Function.Injective (jets P w d)
  · rw [nullity, LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    exact Nat.zero_le _
  have hb := cubic_bound k d w hk (nine (Fintype.card_fin 9) P hP hinj)
  exact (nullity_le hP cubic w d).trans (by omega)

/-- At order `k` and `k+1` we may count the full jet length. At order
`k+2` we may count all but one condition. -/
theorem nine_bound (P : Fin 9 → Plane ℂ) (hP : VeryGeneral P)
    (k d : ℕ) (w c : Fin 9 → ℕ) (hk : ∀ i, k ≤ w i)
    (hc : ∀ i, c i + length k ≤ (k + 1) * w i) :
    nullity P w d ≤ sections d - ∑ i, c i := by
  have hb := nine_total P hP k d w hk
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at hs
  omega

end
end SHGH36.Roe
