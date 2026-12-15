module

public import SHGH36.ProjectiveMain
public import Mathlib.LinearAlgebra.Projectivization.Basic

@[expose] public section

/-!
# Homogeneous interpolation on the complex projective plane

The point ideals and all exceptional loci descend to Mathlib's
projectivization. Each point is a line through the origin in `ℂ³`.
For every finite tuple, both the exceptional equations and the system
of forms can be evaluated using arbitrary nonzero representatives.
-/

namespace SHGH36
open MvPolynomial Module
noncomputable section

/-- The complex projective plane, as a quotient of nonzero triples. -/
abbrev ProjPlane := Projectivization ℂ (Fin 3 → ℂ)

namespace ProjPlane

/-- The homogeneous prime ideal of the projective point. -/
def ideal (P : ProjPlane) : Ideal (Ternary ℂ) := homogeneousPointIdeal P.rep

@[simp] theorem ideal_mk (x : Fin 3 → ℂ) (hx : x ≠ 0) :
    ideal (Projectivization.mk ℂ x hx) = homogeneousPointIdeal x := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  rw [ideal, ← hu, Units.smul_def, Pi.smul_def]
  exact homogeneousPointIdeal_scale x u.ne_zero

theorem ideal_isPrime (P : ProjPlane) : (ideal P).IsPrime :=
  homogeneousPointIdeal_isPrime P.rep_ne_zero

theorem mem_ideal {P : ProjPlane} {d : ℕ} {f : Ternary ℂ} (hf : f.IsHomogeneous d) :
    f ∈ ideal P ↔ eval P.rep f = 0 :=
  mem_homogeneousPointIdeal P.rep_ne_zero hf

variable {ι : Type}

/-- The degree-`d` space of forms vanishing to the indicated orders. -/
def system (P : ι → ProjPlane) (w : ι → ℕ) (d : ℕ) : Submodule ℂ (Ternary ℂ) :=
  homogeneousSubmodule (Fin 3) ℂ d ⊓
    Submodule.restrictScalars ℂ (⨅ i, ideal (P i) ^ w i : Ideal (Ternary ℂ))

theorem mem_system {P : ι → ProjPlane} {w : ι → ℕ} {d : ℕ} {f : Ternary ℂ} :
    f ∈ system P w d ↔ f.IsHomogeneous d ∧ ∀ i, f ∈ ideal (P i) ^ w i :=
  mem_homogeneousSystem (x := fun i => (P i).rep)

theorem system_mk (x : ι → Fin 3 → ℂ) (hx : ∀ i, x i ≠ 0) (w : ι → ℕ) (d : ℕ) :
    system (fun i => Projectivization.mk ℂ (x i) (hx i)) w d = homogeneousSystem x w d := by
  ext f
  simp only [mem_system, mem_homogeneousSystem, ideal_mk]

/-- The projective zero set of a rational multihomogeneous equation. -/
def zeroSet (p : projectiveExceptions ι) : Set (ι → ProjPlane) :=
  {P | (fun i => (P i).rep) ∈ projectiveZeroSet p.val}

/-- The fixed family of exceptional loci on the product of planes. -/
def exceptional (ι : Type) : Set (Set (ι → ProjPlane)) :=
  Set.range (zeroSet (ι := ι))

theorem exceptional_countable (ι : Type) [Countable ι] : (exceptional ι).Countable := by
  have := Set.countable_coe_iff.mpr (projectiveExceptions_countable ι)
  exact Set.countable_range _

/-- A tuple avoiding every rational multihomogeneous equation in the family. -/
def VeryGeneral (P : ι → ProjPlane) : Prop :=
  ProjectiveVeryGeneral (fun i => (P i).rep)

theorem veryGeneral_iff (P : ι → ProjPlane) :
    VeryGeneral P ↔ P ∉ ⋃₀ exceptional ι := by
  rw [exceptional, Set.sUnion_range, Set.mem_iUnion, not_exists]
  exact ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p,hp⟩⟩

private theorem exists_scale (x : ι → Fin 3 → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∃ u : ι → ℂ, (∀ i, u i ≠ 0) ∧
      (fun i => (Projectivization.mk ℂ (x i) (hx i)).rep) = fun i j => u i * x i j := by
  choose u hu using fun i => Projectivization.exists_smul_eq_mk_rep ℂ (x i) (hx i)
  refine ⟨fun i => u i, fun i => (u i).ne_zero, ?_⟩
  funext i
  exact (hu i).symm

variable [Fintype ι]

/-- Membership in an exceptional locus can be tested on any nonzero lifts. -/
theorem mk_mem_zeroSet_iff (p : projectiveExceptions ι) (x : ι → Fin 3 → ℂ)
    (hx : ∀ i, x i ≠ 0) :
    (fun i => Projectivization.mk ℂ (x i) (hx i)) ∈ zeroSet p ↔
      aeval (fun q => x q.1 q.2) p.val = 0 := by
  obtain ⟨u, hu, he⟩ := exists_scale x hx
  change (fun i => (Projectivization.mk ℂ (x i) (hx i)).rep) ∈ projectiveZeroSet p.val ↔ _
  rw [he]
  exact projectiveZeroSet_scale_iff p.property.2 x u hu

theorem veryGeneral_mk_iff (x : ι → Fin 3 → ℂ) (hx : ∀ i, x i ≠ 0) :
    VeryGeneral (fun i => Projectivization.mk ℂ (x i) (hx i)) ↔ ProjectiveVeryGeneral x := by
  obtain ⟨u, hu, he⟩ := exists_scale x hx
  rw [VeryGeneral, he, projectiveVeryGeneral_scale_iff x u hu]

theorem exists_veryGeneral (ι : Type) [Fintype ι] : ∃ P : ι → ProjPlane, VeryGeneral P := by
  obtain ⟨x, hx⟩ := exists_projectiveVeryGeneral ι
  have hne (i : ι) : x i ≠ 0 := fun hi => hx.ne_zero i 0 (congrFun hi 0)
  exact ⟨_, (veryGeneral_mk_iff x hne).mpr hx⟩

theorem exceptional_proper {Z : Set (ι → ProjPlane)} (hZ : Z ∈ exceptional ι) :
    Z ≠ Set.univ := by
  obtain ⟨P, hP⟩ := exists_veryGeneral ι
  exact (Set.ne_univ_iff_exists_notMem Z).mpr
    ⟨P, fun h => (veryGeneral_iff P).mp hP (Set.mem_sUnion.mpr ⟨Z,hZ,h⟩)⟩

theorem VeryGeneral.distinct {P : ι → ProjPlane} (hP : VeryGeneral P) :
    Function.Injective P := by
  intro i j hij
  have hx : ProjectiveVeryGeneral (fun i => (P i).rep) := hP
  apply hx.distinct
  funext k
  simp only [affineTuple, hij]

end ProjPlane

/-- The degree-`d` piece of the intersection of the `m`-th powers of the
homogeneous point ideals has the expected vector-space dimension. -/
theorem homogeneous_SHGH_projPlane {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → ProjPlane) (hP : ProjPlane.VeryGeneral P) (d m : ℕ) :
    finrank ℂ ↥(ProjPlane.system P (fun _ => m) d) =
      (d+2).choose 2 - n * (m+1).choose 2 :=
  homogeneous_SHGH_lifts hn (fun i => (P i).rep) hP d m

/-- The same dimension formula outside the explicit countable union. -/
theorem homogeneous_SHGH_outside {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → ProjPlane) (hP : P ∉ ⋃₀ ProjPlane.exceptional (Fin n)) (d m : ℕ) :
    finrank ℂ ↥(ProjPlane.system P (fun _ => m) d) =
      (d+2).choose 2 - n * (m+1).choose 2 :=
  homogeneous_SHGH_projPlane hn P ((ProjPlane.veryGeneral_iff P).mpr hP) d m

/-- **Simultaneous homogeneous SHGH on the projective plane.** There is
a countable family of proper multihomogeneous zero sets with nonempty
complement. Every tuple in the complement consists of distinct projective
points and satisfies the dimension formula for every degree and order. -/
theorem homogeneous_SHGH_projPlane_simultaneous (n : ℕ) (hn : 36 ≤ n) :
    ∃ E : Set (Set (Fin n → ProjPlane)), E.Countable ∧
      (∀ Z ∈ E, Z ≠ Set.univ ∧ ∃ p : projectiveExceptions (Fin n), Z = ProjPlane.zeroSet p) ∧
      (∃ P, P ∉ ⋃₀ E) ∧
      ∀ P, P ∉ ⋃₀ E → Function.Injective P ∧
        ∀ d m : ℕ, finrank ℂ ↥(ProjPlane.system P (fun _ => m) d) =
          (d+2).choose 2 - n * (m+1).choose 2 := by
  refine ⟨ProjPlane.exceptional (Fin n), ProjPlane.exceptional_countable _, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨p, rfl⟩ := hZ
    exact ⟨ProjPlane.exceptional_proper ⟨p, rfl⟩, p, rfl⟩
  · obtain ⟨P, hP⟩ := ProjPlane.exists_veryGeneral (Fin n)
    exact ⟨P, (ProjPlane.veryGeneral_iff P).mp hP⟩
  · intro P hP
    exact ⟨((ProjPlane.veryGeneral_iff P).mpr hP).distinct, homogeneous_SHGH_outside hn P hP⟩

end
end SHGH36
