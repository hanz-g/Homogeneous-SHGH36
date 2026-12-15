module

public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.JetEvaluation
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.Data.Finsupp.Weight
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section

/-! Affine chart of homogeneous plane interpolation. The source is the actual
submodule of polynomials of total degree at most d. Vanishing to order m
means all Taylor coefficients of total degree < m vanish (including order 0).
The Hilbert function here counts sections, not projective dimension. -/

namespace SHGH36
open MvPolynomial Module
noncomputable section

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Exp2 := Fin 2 →₀ ℕ
abbrev Forms (K : Type*) [Field K] (d : ℕ) := ↥(restrictTotalDegree (Fin 2) K d)
abbrev Mon (d : ℕ) := {α : Exp2 // α.degree ≤ d}
abbrev Part (m : ℕ) := {α : Exp2 // α.degree < m}
abbrev Rows {ι : Type*} (w : ι → ℕ) := Σ i, Part (w i)

def sections (d : ℕ) := (d+2).choose 2
def length (m : ℕ) := (m+1).choose 2

instance finitePart (m : ℕ) : Finite (Part m) :=
  Finite.of_injective (fun a : Part m => (⟨a.val, a.property.le⟩ : Mon m))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Mon m => z.val) h))

theorem card_mon (d : ℕ) : Nat.card (Mon d) = sections d := by
  simpa [sections] using Finsupp.card_degree_le_eq_choose (Fin 2) d

theorem card_part (m : ℕ) : Nat.card (Part m) = length m := by
  cases m with
  | zero =>
    have : IsEmpty (Part 0) := ⟨fun a => (Nat.not_lt_zero _) a.property⟩
    simp [length]
  | succ m =>
    let e : Part (m+1) ≃ Mon m :=
      { toFun := fun a => ⟨a.val,Nat.lt_succ_iff.mp a.property⟩
        invFun := fun a => ⟨a.val,Nat.lt_succ_iff.mpr a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (card_mon m)

variable {ι : Type*} {K : Type*} [Field K]

theorem dim_forms (K : Type*) [Field K] (d : ℕ) : finrank K (Forms K d) = sections d := by
  simpa [sections] using TauCeti.finrank_restrictTotalDegree (Fin 2) K d

/-- Hasse evaluation, with an arbitrary multiplicity function. -/
def jets (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    Forms K d →ₗ[K] Rows w → K :=
  jetEval {u : Exp2 | u.degree ≤ d} (fun i : Rows w => P i.1) (fun i => i.2.val)

theorem dim_rows (K : Type*) [Field K] [Fintype ι] (w : ι → ℕ) :
    finrank K (Rows w → K) = ∑ i, length (w i) := by
  let _ := Fintype.ofFinite (Rows w)
  rw [finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_sigma]
  simp only [card_part]

@[simp] theorem jets_apply (P : ι → Plane K) (w : ι → ℕ) (d : ℕ)
    (f : Forms K d) (i : Rows w) :
    jets P w d f i = eval (P i.1) (hasseDeriv i.2.val f.val) := jetEval_apply ..

/-- This is the fat point condition in translated coordinates. -/
def Vanishes (p : Plane K) (m : ℕ) (f : MvPolynomial (Fin 2) K) : Prop :=
  ∀ α : Exp2, α.degree < m → (taylor p f).coeff α = 0

theorem mem_system {P : ι → Plane K} {w : ι → ℕ} {d : ℕ} {f : Forms K d} :
    f ∈ LinearMap.ker (jets P w d) ↔ ∀ i, Vanishes (P i) (w i) f.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro he i α ha
    rw [coeff_taylor]
    simpa using congrFun he (⟨i,α,ha⟩ : Rows w)
  · intro he
    ext i
    simpa [coeff_taylor] using he i.1 i.2 i.2.property

/-- Rational algebraic independence of all affine coordinates imposes
simultaneously the countable family of rational nonvanishing conditions. -/
def VeryGeneral (P : ι → Plane ℂ) : Prop :=
  AlgebraicIndependent ℚ (fun i : ι × Fin 2 => P i.1 i.2)

theorem VeryGeneral.distinct {P : ι → Plane ℂ} (h : VeryGeneral P) : Function.Injective P := by
  intro i j e
  suffices (i, (0 : Fin 2)) = (j, 0) from congrArg Prod.fst this
  apply h.injective
  exact congrFun e 0

abbrev eqJets (P : ι → Plane K) (d m : ℕ) := jets P (fun _ => m) d

def Hilbert (P : ι → Plane K) (d m : ℕ) : ℕ :=
  finrank K (LinearMap.ker (eqJets P d m))

def Expected {n : ℕ} (P : Fin n → Plane K) (d m : ℕ) : Prop :=
  Hilbert P d m = sections d - n * length m

/-- The goal of Theorem 1.1 in its simultaneous affine formulation. -/
def HomogeneousSHGH (n : ℕ) : Prop :=
  ∀ P : Fin n → Plane ℂ, VeryGeneral P → ∀ d m, Expected P d m

variable {n : ℕ}

theorem dim_eqRows (K : Type*) [Field K] (n m : ℕ) :
    finrank K (Rows (fun _ : Fin n => m) → K) = n * length m := by
  rw [dim_rows]
  simp

theorem expected_iff_rank (P : Fin n → Plane K) (d m : ℕ) :
    Expected P d m ↔
      finrank K (LinearMap.range (eqJets P d m)) = min (sections d) (n * length m) := by
  have h := (eqJets P d m).finrank_range_add_finrank_ker
  rw [dim_forms] at h
  unfold Expected Hilbert
  omega

theorem expected_of_injective {P : Fin n → Plane K} {d m : ℕ}
    (h : Function.Injective (eqJets P d m)) : Expected P d m := by
  have ht := (eqJets P d m).finrank_le_finrank_of_injective h
  rw [dim_forms,dim_eqRows] at ht
  unfold Expected Hilbert
  rw [LinearMap.ker_eq_bot.mpr h, finrank_bot, Nat.sub_eq_zero_of_le ht]

theorem expected_of_surjective {P : Fin n → Plane K} {d m : ℕ}
    (h : Function.Surjective (eqJets P d m)) : Expected P d m := by
  have ht := (eqJets P d m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top,dim_forms,dim_eqRows] at ht
  unfold Expected Hilbert
  omega

theorem expected_zero (P : Fin n → Plane K) (d : ℕ) : Expected P d 0 := by
  apply expected_of_surjective
  intro y
  refine ⟨0,funext fun i => ?_⟩
  exact ((Nat.not_lt_zero _) i.2.property).elim

end
end SHGH36
