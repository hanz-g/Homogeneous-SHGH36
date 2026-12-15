module

public import SHGH36.TateEdgeCoeff
public import TauCeti.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Surjectivity of multiplication by level one

Each ordinary product specializes to a coordinate vector. Their initial
frequencies fill all but one endpoint of the target interval. A difference
of two products, divided by its explicit leading power of the deformation
variable, specializes to the missing coordinate. These lifts span over
the fraction field by specialization of rank.
-/

noncomputable section

namespace SHGH36.Tate

open PowerSeries Module

variable {κ : Type*} [DecidableEq κ]

private def HasInitial (S : Submodule (FractionRing Base) (κ → FractionRing Base)) (k : κ) : Prop :=
  ∃ (T : ℕ) (v : κ → Base), (fun l => algebraMap Base (FractionRing Base) (v l)) ∈ S ∧
    ∀ l n, n ≤ T → coeff n (v l) = if n = T ∧ l = k then 1 else 0

private theorem HasInitial.normalize {S : Submodule (FractionRing Base) (κ → FractionRing Base)}
    {k : κ} (h : HasInitial S k) :
    ∃ v : κ → Base, (fun l => algebraMap Base (FractionRing Base) (v l)) ∈ S ∧
      ∀ l, constantCoeff (v l) = if l = k then 1 else 0 := by
  obtain ⟨T, f, hf, hc⟩ := h
  have hd : ∀ l, X ^ T ∣ f l := by
    intro l
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [hc l n hn.le, ite_eq_right (fun he => hn.ne he.1)]
  choose v hv using hd
  refine ⟨v, ?_, ?_⟩
  · have hn : algebraMap Base (FractionRing Base) (X ^ T) ≠ 0 := by
      intro he
      apply pow_ne_zero T (X_ne_zero (R := ℂ))
      exact IsFractionRing.injective Base (FractionRing Base) (he.trans (map_zero _).symm)
    apply (S.smul_mem_iff hn).mp
    simp only [hv, map_mul] at hf
    exact hf
  · intro l
    have he := hc l T le_rfl
    rw [hv l] at he
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_X_pow_mul (v l) T 0]
    simpa only [zero_add, true_and] using he

private theorem eq_top_of_initial [Fintype κ]
    (S : Submodule (FractionRing Base) (κ → FractionRing Base)) (h : ∀ k, HasInitial S k) :
    S = ⊤ := by
  choose v hv hc using fun k => (h k).normalize
  let A : Matrix κ κ Base := Matrix.of v
  have he : A.map (constantCoeff (R := ℂ)) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    exact (hc i j).trans (by simp only [eq_comm])
  have hr := Matrix.rank_map_le_rank_map_of_ker_le A constantCoeff
    (algebraMap Base (FractionRing Base)) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (IsFractionRing.injective Base (FractionRing Base))]
      exact bot_le)
  rw [he, Matrix.rank_one, ← Matrix.finrank_span_range_row] at hr
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_fintype_fun_eq_card]
  refine hr.trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  exact hv i

private def productRow (D R r : ℕ) (ij : Fin 3 × Fin (3*r)) (k : Fin (3*(r+1))) :
    FractionRing Base :=
  algebraMap Base (FractionRing Base) (structureCoeff D R 1 r ij.1.val ij.2.val k.val)

private def products (D R r : ℕ) :=
  Submodule.span (FractionRing Base) (Set.range (productRow D R r))

variable {D R r i j i' j' q T : ℕ} {s₀ : ℤ}

private theorem row_mem (hi : i < 3) (hj : j < 3*r) :
    (fun l : Fin (3*(r+1)) =>
      algebraMap Base (FractionRing Base) (structureCoeff D R 1 r i j l.val)) ∈ products D R r :=
  Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩

private theorem ordinary_initial (hr : 0 < r)
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D) (hg : 0 < gap D R r ∧ gap D R r < D)
    {k : Fin (3*(r+1))} (a : ℕ) (ha : a ≤ 3*r+1)
    (he : first D R 1 + first D R r + a = first D R (r+1) + k.val) :
    HasInitial (products D R r) k := by
  let i := min a 2
  let j := a-i
  have hi : i < 3 := by unfold i; omega
  have hj : j < 3*r := by unfold j i; omega
  have hfreq : first D R 1 + i + first D R r + j = first D R (r+1) + k.val := by
    unfold j i
    omega
  refine ⟨0, fun l => structureCoeff D R 1 r i j l.val, row_mem hi hj, ?_⟩
  intro l n hn
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_structureCoeff h₁ hg hi hj hfreq]
  simp only [true_and, Fin.val_inj]

private theorem Edge.initial (h : Edge D R r i j i' j' q T s₀)
    {k : Fin (3*(r+1))} (hk : k.val = q) : HasInitial (products D R r) k := by
  refine ⟨T, fun l => structureCoeff D R 1 r i j l.val -
      structureCoeff D R 1 r i' j' l.val, ?_, ?_⟩
  · simp only [map_sub]
    exact (products D R r).sub_mem (row_mem h.hi h.hj) (row_mem h.hi' h.hj')
  · intro l n hn
    simpa only [← hk, Fin.val_inj] using h.coeff_sub l.val n hn

private theorem products_eq_top (hD : 0 < D) (hr : 0 < r)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ r+1 → 0 < gap D R a ∧ gap D R a < D) :
    products D R r = ⊤ := by
  have h₁ := hg 1 le_rfl (by omega)
  have hg' := hg r hr (by omega)
  have hn := hg (r+1) (by omega) le_rfl
  apply eq_top_of_initial
  intro k
  rcases first_add hD h₁ hg' hn with ⟨he, hs⟩ | ⟨he, hs⟩
  · by_cases hk : k.val = 3*r+2
    · exact (edge_right hr h₁ hg' hn hs).initial hk
    · exact ordinary_initial hr h₁ hg' k.val (by omega) (by omega)
  · by_cases hk : k.val = 0
    · exact (edge_left hr h₁ hg' hn hs).initial hk
    · exact ordinary_initial hr h₁ hg' (k.val-1) (by omega) (by omega)

/-- Each target coordinate vector at level `r+1` is a linear combination of
the product vectors at levels `1` and `r`, over the fraction field. -/
theorem span_product (hD : 0 < D) (hr : 0 < r)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ r+1 → 0 < gap D R a ∧ gap D R a < D)
    (k : Fin (3*(r+1))) :
    ∃ c : Fin 3 → Fin (3*r) → FractionRing Base, ∀ l : Fin (3*(r+1)),
      (∑ i, ∑ j, c i j * algebraMap Base (FractionRing Base)
        (structureCoeff D R 1 r i.val j.val l.val)) = if l = k then 1 else 0 := by
  have hm : (fun l => if l = k then 1 else 0) ∈ products D R r := by
    rw [products_eq_top hD hr hg]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  refine ⟨fun i j => c (i,j), fun l => ?_⟩
  rw [Fintype.sum_prod_type] at hc
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productRow] using congrFun hc l

end SHGH36.Tate
