module

public import SHGH36.Permutation
public import SHGH36.Valuation
public import SHGH36.Nine

@[expose] public section

/-! Symmetrizing the light multiplicities only takes e cyclic permutations.
This includes the ordinary volume bound at q points as a separate corollary. -/

namespace SHGH36
open MvPolynomial Finset
open scoped Real
noncomputable section

def PlaneValuations : Prop := ∀ n : ℕ, 36 < n → ValuativeNagata n

variable {K ι κ : Type*} [Field K] {P : ι → Plane K} {d b e : ℕ}

lemma degree_product_le [Fintype κ] (f : κ → Forms K d) :
    (∏ j, (f j).val).totalDegree ≤ Fintype.card κ * d := by
  classical
  suffices ∀ t : Finset κ, (∏ j ∈ t, (f j).val).totalDegree ≤ t.card * d by
    simpa using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi, Nat.add_mul,one_mul,add_comm (t.card*d)]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((mem_restrictTotalDegree _ _ _).mp (f i).property) ih)

theorem systems_product [Fintype κ] (w : κ → ι → ℕ)
    (h : ∀ j, ¬ Function.Injective (jets P (w j) d)) :
    ¬ Function.Injective (jets P (fun i => ∑ j, w j i) (Fintype.card κ * d)) := by
  choose f hf hg using fun j => not_inj_iff.mp (h j)
  apply not_inj_iff.mpr
  refine ⟨⟨∏ j, (f j).val,(mem_restrictTotalDegree _ _ _).mpr (degree_product_le f)⟩,?_,?_⟩
  · intro he
    have hn : (∏ j, (f j).val) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ hi => hf i (Subtype.ext hi)
    exact hn (congrArg Subtype.val he)
  · intro i
    rw [vanishes_iff_orderAt, Nat.cast_sum, orderAt_prod]
    exact sum_le_sum fun j _ => vanishes_iff_orderAt.mp (hg j i)

theorem VeryGeneral.average_light {P : Fin b ⊕ Fin e → Plane ℂ} (hp : VeryGeneral P)
    (he : 0 < e) (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hn : ¬ Function.Injective (jets P (Sum.elim a c) d)) :
    ¬ Function.Injective
      (jets P (Sum.elim (fun i => e*a i) (fun _ => total c)) (e*d)) := by
  let _ : NeZero e := ⟨he.ne'⟩
  let σ := fun j : Fin e =>
    Equiv.sumCongr (Equiv.refl (Fin b)) (Equiv.addRight j)
  have h := systems_product (fun j => Sum.elim a c ∘ σ j) fun j => hp.permute hn (σ j)
  have hw : (fun i => ∑ j, (Sum.elim a c ∘ σ j) i) =
      Sum.elim (fun i => e*a i) (fun _ => total c) := by
    funext i
    cases i with
    | inl i => simp [σ]
    | inr i => exact Equiv.sum_comp (Equiv.addLeft i) c
  rw [hw, Fintype.card_fin] at h
  exact h

theorem weighted_strict {P : Fin b ⊕ Fin e → Plane ℂ} (hp : VeryGeneral P)
    (he : 2 ≤ e) (hv : ValuativeNagata (4*b+e)) (hd : 0 < d)
    (a : Fin b → ℕ) (c : Fin e → ℕ)
    (hn : ¬ Function.Injective (jets P (Sum.elim a c) d)) :
    2*(total a:ℝ)+total c < √(4*b+e:ℕ)*d := by
  have he' : 0 < e := by omega
  have h := weighted_equal_of_ne_one (by omega : e ≠ 1) hv (Nat.mul_pos he' hd) P hp _
    (hp.average_light he' a c hn)
  have ht : total (fun i => e*a i) = e * total a := by simp [total, mul_sum]
  rw [ht, Nat.cast_mul, Nat.cast_mul] at h
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) e)
  linarith only [h]

theorem uniform_bound (hv : PlaneValuations) [Fintype ι] {q : ℕ}
    (hq : 9 ≤ q) (hι : Fintype.card ι = q) (P : ι → Plane ℂ) (hp : VeryGeneral P)
    (w : ι → ℕ) (hd : 0 < d) (hn : ¬ Function.Injective (jets P w d)) :
    (↑(∑ i, w i) : ℝ) ≤ √(q:ℝ)*d := by
  rcases eq_or_lt_of_le hq with rfl | ht
  · have h : √((9:ℕ):ℝ) = 3 := by
      rw [show ((9:ℕ):ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h]
    exact_mod_cast nine hι P hp hn
  let σ := (Fintype.equivFinOfCardEq hι).symm
  have hn' : ¬ Function.Injective (jets (P ∘ σ) (w ∘ σ) d) := by
    rwa [← LinearMap.ker_eq_bot, ker_reindex, LinearMap.ker_eq_bot]
  have h := weighted_zero (hv (4*q) (by omega)) hd _ (hp.reindex σ σ.injective) _ hn'
  have ht' : total (w ∘ σ) = ∑ i, w i := σ.sum_comp w
  have hs : √(4*q:ℕ) = 2*√(q:ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ht', hs] at h
  linarith only [h]

end
end SHGH36
