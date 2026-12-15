module

public import SHGH36.Main

@[expose] public section

/-!
# Rational open sets of maximal rank in characteristic zero

A maximal jet minor nonzero at one complex tuple defines a principal
open set over the rationals. Its nonvanishing works in every field of
characteristic zero. Products of minors give a single test for finitely
many pairs of degrees and multiplicities.
-/

namespace SHGH36
open MvPolynomial Finset

universe u

variable {n : ℕ}

private theorem map_universalMat {K : Type*} [Field K] [CharZero K]
    (P : Fin n → Plane K) (w : Fin n → ℕ) (d : ℕ) :
    (universalMat w d).map
        (aeval (R := ℚ) (fun x : Fin n × Fin 2 => P x.1 x.2)).toRingHom =
      jetMat P w d := by
  unfold universalMat jetMat
  rw [← jetMatrix_map]
  simp [Function.comp_def]

/-- A single rational minor certifies maximal rank over any characteristic
zero field. The polynomial is chosen before the field and the tuple. -/
theorem exists_homogeneous_SHGH_open (hn : 36 ≤ n) (d m : ℕ) :
    ∃ p : Coord (Fin n), p ≠ 0 ∧
      ∀ {K : Type u} [Field K] [CharZero K] (P : Fin n → Plane K),
        aeval (fun x => P x.1 x.2) p ≠ 0 → Expected P d m := by
  let w : Fin n → ℕ := fun _ => m
  obtain ⟨Q,hQ⟩ := exists_veryGeneral (Fin n)
  have h : min (sections d) (n * length m) ≤ (jetMat Q w d).rank := by
    rw [rank_jetMat]
    exact (homogeneous_SHGH_rank hn Q hQ d m).ge
  obtain ⟨r,c,hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp h
  refine ⟨((universalMat w d).submatrix r c).det, ?_, ?_⟩
  · intro hz
    rw [← specialize_mat, ← RingHom.map_det_submatrix, hz, map_zero] at hdet
    exact hdet rfl
  · intro K _ _ P hp
    rw [expected_iff_rank]
    apply le_antisymm
    · rw [← dim_forms K d, ← dim_eqRows K n m]
      exact le_min (LinearMap.finrank_range_le _) (Submodule.finrank_le _)
    · change _ ≤ jetRank P w d
      rw [← rank_jetMat, ← map_universalMat]
      refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r,c,?_⟩
      rw [← RingHom.map_det_submatrix]
      exact hp

/-- Algebraic independence over the rationals suffices in every
characteristic zero field, simultaneously for all orders and degrees. -/
theorem homogeneous_SHGH_of_algebraicIndependent {K : Type u} [Field K] [CharZero K]
    (hn : 36 ≤ n) (P : Fin n → Plane K)
    (hp : AlgebraicIndependent ℚ (fun x : Fin n × Fin 2 => P x.1 x.2))
    (d m : ℕ) : Expected P d m := by
  obtain ⟨p,hp₀,h⟩ := exists_homogeneous_SHGH_open.{u} hn d m
  exact h P fun he => hp₀ (algebraicIndependent_iff.mp hp p he)

/-- One nonzero polynomial simultaneously enforces distinct points
and maximal rank at all degree and multiplicity pairs in a finite set. -/
theorem exists_homogeneous_SHGH_open_finset (hn : 36 ≤ n) (S : Finset (ℕ × ℕ)) :
    ∃ p : Coord (Fin n), p ≠ 0 ∧
      ∀ {K : Type u} [Field K] [CharZero K] (P : Fin n → Plane K),
        aeval (fun x => P x.1 x.2) p ≠ 0 →
          Function.Injective P ∧ ∀ x ∈ S, Expected P x.1 x.2 := by
  choose p hp h using fun x : ℕ × ℕ => exists_homogeneous_SHGH_open.{u} hn x.1 x.2
  let Δ : Coord (Fin n) := ∏ i : Fin n, ∏ j ∈ univ.erase i, (X (i,0) - X (j,0))
  have hΔ : Δ ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun he =>
      (mem_erase.mp hj).1 (congrArg Prod.fst (X_injective he.symm))
  refine ⟨Δ * ∏ x ∈ S, p x, mul_ne_zero hΔ (prod_ne_zero_iff.mpr fun x _ => hp x), ?_⟩
  intro K _ _ P hP
  rw [map_mul, mul_ne_zero_iff] at hP
  have hps := hP.2
  rw [map_prod, prod_ne_zero_iff] at hps
  refine ⟨?_, fun x hx => h x P (hps x hx)⟩
  intro i j hij
  by_contra hne
  have hneq := hP.1
  unfold Δ at hneq
  simp only [map_prod, map_sub, aeval_X, prod_ne_zero_iff] at hneq
  exact hneq i (mem_univ i) j (mem_erase.mpr ⟨Ne.symm hne,mem_univ j⟩)
    (sub_eq_zero.mpr (congrFun hij 0))

/-- Every finite family is realized over the rationals at distinct points
whose coordinates are nonnegative integers. -/
theorem exists_rational_homogeneous_SHGH (hn : 36 ≤ n) (S : Finset (ℕ × ℕ)) :
    ∃ P : Fin n → Plane ℚ, Function.Injective P ∧ (∀ i j, ∃ k : ℕ, P i j = k) ∧
      ∀ x ∈ S, Expected P x.1 x.2 := by
  obtain ⟨p,hp,h⟩ := exists_homogeneous_SHGH_open_finset.{0} hn S
  obtain ⟨s,_,hs⟩ := exists_eval_ne_zero_on_simplex_lattice
    (fun _ : Fin n × Fin 2 => fun k : ℕ => (k : ℚ))
    (fun _ => Nat.cast_injective.injOn) hp le_rfl
  let P (i : Fin n) (j : Fin 2) := (s (i,j) : ℚ)
  obtain ⟨hi,he⟩ := h P (by rw [aeval_eq_eval]; exact hs)
  exact ⟨P, hi, fun i j => ⟨s (i,j),rfl⟩, he⟩

end SHGH36
