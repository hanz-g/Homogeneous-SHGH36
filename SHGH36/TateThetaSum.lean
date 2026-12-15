module

public import SHGH36.TateThetaBasic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Locally finite sums of formal monomials

The coefficient of degree `n` is obtained from the finitely many terms of
exponent at most `n`. Truncate both factors at this bound to prove the
product formula using just distributivity of finite sums.
-/

noncomputable section

namespace SHGH36.Tate

open PowerSeries Finset

variable {I J A B : Type*} [Semiring A] [Semiring B]

/-- Finiteness of all sublevel sets of an exponent function. -/
def FiniteBelow (e : I → ℕ) : Prop := ∀ n, Set.Finite {i | e i ≤ n}

theorem FiniteBelow.add {e : I → ℕ} {d : J → ℕ} (he : FiniteBelow e) (hd : FiniteBelow d) :
    FiniteBelow (fun x : I × J => e x.1 + d x.2) := by
  intro n
  apply ((he n).prod (hd n)).subset
  exact fun x hx => ⟨(Nat.le_add_right _ _).trans hx, (Nat.le_add_left _ _).trans hx⟩

theorem FiniteBelow.subtype {e : I → ℕ} (he : FiniteBelow e) (P : I → Prop) :
    FiniteBelow (fun x : Subtype P => e x.val) :=
  fun n => (he n).preimage Subtype.val_injective.injOn

/-- Sum the formal monomials with exponents `e i` and weights `c i`.
The product and functoriality lemmas below use local finiteness. -/
def monomialSum (e : I → ℕ) (c : I → A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ᶠ i, if n = e i then c i else 0

theorem coeff_monomialSum (e : I → ℕ) (c : I → A) (n : ℕ) :
    coeff n (monomialSum e c) = ∑ᶠ i, if n = e i then c i else 0 :=
  PowerSeries.coeff_mk _ _

theorem coeff_monomialSum_of_subset (e : I → ℕ) (c : I → A) (n : ℕ) (S : Finset I)
    (hS : ∀ i, e i = n → i ∈ S) :
    coeff n (monomialSum e c) = ∑ i ∈ S, if n = e i then c i else 0 := by
  rw [coeff_monomialSum]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_cases h : n = e i
  · exact hS i h.symm
  · exact (hi (ite_eq_right h)).elim

theorem coeff_monomialSum_one (A : Type*) [Semiring A] (e : I → ℕ)
    (he : FiniteBelow e) (n : ℕ) :
    coeff n (monomialSum e fun _ => (1 : A)) = (Nat.card {i // e i = n} : A) := by
  let S := {i | e i = n}
  have hS : S.Finite := (he n).subset fun _ hi => Eq.le hi
  rw [coeff_monomialSum_of_subset e _ n hS.toFinset (fun i hi =>
    hS.mem_toFinset.mpr hi)]
  change _ = (Nat.card ↥S : A)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
  calc
    _ = ∑ _i ∈ hS.toFinset, (1 : A) := by
      refine sum_congr rfl fun i hi => ?_
      exact ite_eq_left (Eq.symm (hS.mem_toFinset.mp hi))
    _ = _ := by simp

theorem coeff_truncate (e : I → ℕ) (c : I → A) (n : ℕ) (S : Finset I)
    (hS : ∀ i, e i = n → i ∈ S) :
    coeff n (monomialSum e c) = coeff n (∑ i ∈ S, monomial (e i) (c i)) := by
  rw [coeff_monomialSum_of_subset e c n S hS, map_sum]
  exact sum_congr rfl fun i _ => (coeff_monomial _ _ _).symm

theorem monomialSum_mul {e : I → ℕ} {d : J → ℕ} (he : FiniteBelow e) (hd : FiniteBelow d)
    (c : I → A) (b : J → A) :
    monomialSum e c * monomialSum d b =
      monomialSum (fun x : I × J => e x.1 + d x.2) (fun x => c x.1 * b x.2) := by
  apply PowerSeries.ext
  intro n
  let S := (he n).toFinset
  let T := (hd n).toFinset
  have hs (i : I) (hi : e i ≤ n) : i ∈ S := (he n).mem_toFinset.mpr hi
  have ht (j : J) (hj : d j ≤ n) : j ∈ T := (hd n).mem_toFinset.mpr hj
  calc
    _ = coeff n ((∑ i ∈ S, monomial (e i) (c i)) * (∑ j ∈ T, monomial (d j) (b j))) := by
      rw [coeff_mul, coeff_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_antidiagonal] at hx
      rw [coeff_truncate e c x.1 S (fun i hi => hs i (by omega)),
        coeff_truncate d b x.2 T (fun j hj => ht j (by omega))]
    _ = _ := by
      rw [coeff_truncate (fun x : I × J => e x.1 + d x.2) _ n (S ×ˢ T)
        (fun x hx => mem_product.mpr ⟨hs _ (by omega), ht _ (by omega)⟩)]
      simp only [sum_product, sum_mul, mul_sum, monomial_mul_monomial]
      rw [sum_comm]

theorem monomialSum_map {e : I → ℕ} (he : FiniteBelow e) (f : A →+* B) (c : I → A) :
    PowerSeries.map f (monomialSum e c) = monomialSum e (fun i => f (c i)) := by
  apply PowerSeries.ext
  intro n
  have h (i : I) (hi : e i = n) : i ∈ (he n).toFinset := (he n).mem_toFinset.mpr hi.le
  rw [coeff_map, coeff_monomialSum_of_subset _ _ _ _ h,
    coeff_monomialSum_of_subset _ _ _ _ h, map_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> first | rfl | exact map_zero _

theorem monomialSum_sigma {ι : Type*} [Fintype ι] {I : ι → Type*}
    (e : (i : ι) → I i → ℕ) (he : ∀ i, FiniteBelow (e i)) (c : (i : ι) → I i → A) :
    ∑ i, monomialSum (e i) (c i) =
      monomialSum (fun x : Sigma I => e x.1 x.2) (fun x => c x.1 x.2) := by
  apply PowerSeries.ext
  intro n
  let S (i : ι) := (he i n).toFinset
  have h (i : ι) (x : I i) (hx : e i x = n) : x ∈ S i := (he i n).mem_toFinset.mpr hx.le
  rw [map_sum, coeff_monomialSum_of_subset _ _ _ (univ.sigma S) (fun x hx =>
    mem_sigma.mpr ⟨mem_univ _, h _ _ hx⟩), sum_sigma]
  exact sum_congr rfl fun i _ => coeff_monomialSum_of_subset _ _ _ _ (h i)

theorem monomialSum_bij {e : I → ℕ} {d : J → ℕ} {c : I → A} {b : J → A}
    (f : I → J) (hf : Function.Bijective f)
    (hexp : ∀ i, e i = d (f i)) (hval : ∀ i, c i = b (f i)) :
    monomialSum e c = monomialSum d b := by
  apply PowerSeries.ext
  intro n
  rw [coeff_monomialSum, coeff_monomialSum]
  exact finsum_eq_of_bijective f hf fun i => by rw [hexp i, hval i]

end SHGH36.Tate
