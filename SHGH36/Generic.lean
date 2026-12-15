module

public import SHGH36.Jets
public import TauCeti.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! The same rational generic tuple realizes the largest rank for every
multiplicity function and degree. Special configurations may be non-generic
and may have coincident points. -/

namespace SHGH36
open MvPolynomial Module
noncomputable section

variable {ι κ : Type*} {K : Type*} [Field K]

theorem VeryGeneral.reindex {P : ι → Plane ℂ} (hP : VeryGeneral P)
    (f : κ → ι) (hf : Function.Injective f) : VeryGeneral (P ∘ f) :=
  AlgebraicIndependent.comp hP (Prod.map f id) (hf.prodMap Function.injective_id)

def jetRank (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :=
  finrank K (LinearMap.range (jets P w d))

def jetMat (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) : Matrix (Rows w) (Mon d) K :=
  jetMatrix {u : Exp2 | u.degree ≤ d} (fun i : Rows w => P i.1) (fun i => i.2.val)

theorem rank_jetMat [Finite ι] (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    (jetMat P w d).rank = jetRank P w d := by
  classical
  let _ := Fintype.ofFinite (Mon d)
  unfold jetMat jetRank jets
  rw [← toMatrix_jetEval, LinearMap.rank_toMatrix]
  rfl

abbrev Coord (ι : Type*) := MvPolynomial (ι × Fin 2) ℚ

def specialize (P : ι → Plane ℂ) : Coord ι →+* ℂ :=
  (aeval (fun u : ι × Fin 2 => P u.1 u.2)).toRingHom

def universalMat (w : ι → ℕ) (d : ℕ) : Matrix (Rows w) (Mon d) (Coord ι) :=
  jetMatrix {u : Exp2 | u.degree ≤ d}
    (fun (i : Rows w) j => X (i.1,j)) (fun i => i.2.val)

theorem specialize_mat (P : ι → Plane ℂ) (w : ι → ℕ) (d : ℕ) :
    (universalMat w d).map (specialize P) = jetMat P w d := by
  unfold universalMat jetMat
  rw [← jetMatrix_map]
  simp [specialize, Function.comp_def]

variable [Finite ι] {P Q : ι → Plane ℂ} {w : ι → ℕ} {d : ℕ}

theorem VeryGeneral.rank_ge (hP : VeryGeneral P) (Q : ι → Plane ℂ) (w : ι → ℕ) (d : ℕ) :
    jetRank Q w d ≤ jetRank P w d := by
  rw [← rank_jetMat, ← rank_jetMat, ← specialize_mat, ← specialize_mat]
  apply Matrix.rank_map_le_rank_map_of_ker_le
  rw [(RingHom.injective_iff_ker_eq_bot (specialize P)).mp hP]
  exact bot_le

theorem VeryGeneral.rank_eq (hP : VeryGeneral P) (hQ : VeryGeneral Q)
    (w : ι → ℕ) (d : ℕ) : jetRank P w d = jetRank Q w d :=
  le_antisymm (hQ.rank_ge P w d) (hP.rank_ge Q w d)

theorem VeryGeneral.ker_dim_eq (hP : VeryGeneral P) (hQ : VeryGeneral Q)
    (w : ι → ℕ) (d : ℕ) :
    finrank ℂ (LinearMap.ker (jets P w d)) = finrank ℂ (LinearMap.ker (jets Q w d)) := by
  have h := hP.rank_eq hQ w d
  unfold jetRank at h
  have := (jets P w d).finrank_range_add_finrank_ker
  have := (jets Q w d).finrank_range_add_finrank_ker
  omega

theorem VeryGeneral.injective (hP : VeryGeneral P) (h : Function.Injective (jets Q w d)) :
    Function.Injective (jets P w d) := by
  have hr := hP.rank_ge Q w d
  unfold jetRank at hr
  rw [LinearMap.finrank_range_of_inj h] at hr
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := (jets P w d).finrank_range_add_finrank_ker
  omega

theorem VeryGeneral.surjective (hP : VeryGeneral P) (h : Function.Surjective (jets Q w d)) :
    Function.Surjective (jets P w d) := by
  have hr := hP.rank_ge Q w d
  unfold jetRank at hr
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at hr
  exact LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hr))

theorem VeryGeneral.expected {n d m : ℕ} {P Q : Fin n → Plane ℂ} (hP : VeryGeneral P)
    (h : Expected Q d m) : Expected P d m := by
  rw [expected_iff_rank] at h ⊢
  apply le_antisymm
  · rw [← dim_forms ℂ d, ← dim_eqRows ℂ n m]
    exact le_min (LinearMap.finrank_range_le _) (Submodule.finrank_le _)
  · rw [← h]
    exact hP.rank_ge Q _ d

end
end SHGH36
