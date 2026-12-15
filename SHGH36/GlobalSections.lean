module

public import SHGH36.ProjectiveMain
public import SHGH36.ChartSections

@[expose] public section

/-!
# Global sections of the twisted fat-point ideal

On each standard open the sections of the twist are homogeneous fractions
of degree `d` with numerator in the ideal. All three modules embed in the
same fraction field, so agreement on overlaps gives their intersection.
Gluing first yields a homogeneous polynomial, then dehomogenization
removes the local denominators in the point-ideal conditions.
-/

namespace SHGH36

open MvPolynomial Module
noncomputable section

namespace Sections
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K ι : Type*} [Field K] {d : ℕ}

/-- The ideal of the prescribed powers of the point ideals in the chart
with first coordinate one. -/
def fatPoints (P : ι → Plane K) (w : ι → ℕ) : Ideal (Ternary K) :=
  ⨅ i, projectivePointIdeal (P i) ^ w i

/-- The same construction on arbitrary homogeneous representatives,
using all two-by-two minors to generate each point ideal. -/
def homogeneousFatPoints (x : ι → Fin 3 → K) (w : ι → ℕ) : Ideal (Ternary K) :=
  ⨅ i, homogeneousPointIdeal (x i) ^ w i

private theorem homogeneous_pow {I : Ideal (Ternary K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 3) K)) (m : ℕ) :
    (I ^ m).IsHomogeneous (homogeneousSubmodule (Fin 3) K) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hI

theorem fatPoints_homogeneous (P : ι → Plane K) (w : ι → ℕ) :
    (fatPoints P w).IsHomogeneous (homogeneousSubmodule (Fin 3) K) := by
  apply Ideal.IsHomogeneous.iInf
  intro i
  apply homogeneous_pow
  apply Ideal.homogeneous_span
  rintro _ ⟨j,rfl⟩
  exact ⟨1,(isHomogeneous_X K j.succ).sub (isHomogeneous_C_mul_X _ _)⟩

theorem homogeneousFatPoints_homogeneous (x : ι → Fin 3 → K) (w : ι → ℕ) :
    (homogeneousFatPoints x w).IsHomogeneous (homogeneousSubmodule (Fin 3) K) := by
  apply Ideal.IsHomogeneous.iInf
  intro i
  apply homogeneous_pow
  apply Ideal.homogeneous_span
  rintro _ ⟨⟨j,l⟩,rfl⟩
  exact ⟨1,(isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩

theorem homogeneousFatPoints_scale (x : ι → Fin 3 → K) (u : ι → K) (hu : ∀ i, u i ≠ 0)
    (w : ι → ℕ) :
    homogeneousFatPoints (fun i j => u i * x i j) w = homogeneousFatPoints x w :=
  iInf_congr fun i => congrArg (· ^ w i) (homogeneousPointIdeal_scale (x i) (hu i))

theorem homogeneousFatPoints_chart {ι : Type} {x : ι → Fin 3 → ℂ} (hx : ∀ i, x i 0 ≠ 0)
    (w : ι → ℕ) : homogeneousFatPoints x w = fatPoints (affineTuple x) w :=
  iInf_congr fun i => congrArg (· ^ w i) (homogeneousPointIdeal_chart (hx i))

/-- Multiplying a homogeneous form by a power of the first coordinate
does not change its membership in any prescribed power of a point ideal. -/
theorem mul_X_pow_mem_point_iff (P : Plane K) (w : ℕ) {F : Ternary K}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    F * X 0 ^ k ∈ projectivePointIdeal P ^ w ↔ F ∈ projectivePointIdeal P ^ w := by
  rw [← vanishes_dehomogenize_iff (hF.mul (isHomogeneous_X_pow 0 k)),
    ← vanishes_dehomogenize_iff hF, map_mul, map_pow, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_same, one_pow, mul_one]

theorem mul_X_pow_mem_fatPoints_iff (P : ι → Plane K) (w : ι → ℕ) {F : Ternary K}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    F * X 0 ^ k ∈ fatPoints P w ↔ F ∈ fatPoints P w := by
  simp only [fatPoints, Ideal.mem_iInf, mul_X_pow_mem_point_iff _ _ hF k]

/-- Sections of the degree-`d` twist of a homogeneous ideal, using the
three standard charts of the projective plane inside one fraction field. -/
def globalSections (I : Ideal (Ternary K)) (d : ℕ) : Submodule K (Rat K) :=
  ⨅ i : Fin 3, chart I d i

theorem mem_globalSections {I : Ideal (Ternary K)} {s : Rat K} :
    s ∈ globalSections I d ↔ ∀ i, s ∈ chart I d i :=
  Submodule.mem_iInf _

/-- All compatible fractions lie in the image of the degree-`d` forms,
even before checking the ideal conditions. -/
instance finite_globalSections (I : Ideal (Ternary K)) (d : ℕ) :
    Module.Finite K ↥(globalSections I d) := by
  let _ : Module.Finite K (TernaryForms K d) :=
    Module.Finite.equiv (dehomogenizeEquiv K d).symm
  let f : TernaryForms K d →ₗ[K] Rat K :=
    (IsScalarTower.toAlgHom K (Ternary K) (Rat K)).toLinearMap.comp
      (homogeneousSubmodule (Fin 3) K d).subtype
  have h : globalSections I d ≤ LinearMap.range f := by
    intro s hs
    obtain ⟨F, hF, he⟩ := glue (mem_globalSections.mp hs)
    exact ⟨⟨F, hF⟩,he.symm⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Dimension of the space of global sections. -/
def h0 (I : Ideal (Ternary K)) (d : ℕ) : ℕ := finrank K (globalSections I d)

/-- Rational sections satisfying the fat-point conditions are exactly
the polynomial sections. The first chart detects every marked point. -/
theorem mem_globalSections_fatPoints {P : ι → Plane K} {w : ι → ℕ} {s : Rat K} :
    s ∈ globalSections (fatPoints P w) d ↔
    ∃ F ∈ projectiveSystem P w d, s = algebraMap (Ternary K) (Rat K) F := by
  rw [mem_globalSections]
  constructor
  · intro hs
    obtain ⟨F,hF,rfl⟩ := glue hs
    obtain ⟨k,G,hG,_,he⟩ := mem_chart.mp (hs 0)
    have hFG : F * X 0 ^ k = G := by
      apply IsFractionRing.injective (Ternary K) (Rat K)
      rwa [map_mul, map_pow]
    refine ⟨F,⟨hF,?_⟩,rfl⟩
    exact (mul_X_pow_mem_fatPoints_iff P w hF k).mp (hFG.symm ▸ hG)
  · rintro ⟨F,hF,rfl⟩ i
    exact mem_chart.mpr ⟨0,F,hF.2,hF.1,by rw [pow_zero, mul_one]⟩

/-- The canonical linear equivalence from homogeneous forms in the
intersection of point-ideal powers to compatible local fractions. -/
def projectiveEquiv (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    projectiveSystem P w d ≃ₗ[K] ↥(globalSections (fatPoints P w) d) := by
  let f := (IsScalarTower.toAlgHom K (Ternary K) (Rat K)).toLinearMap.comp
    (projectiveSystem P w d).subtype
  have hf (F : projectiveSystem P w d) : f F ∈ globalSections (fatPoints P w) d :=
    mem_globalSections_fatPoints.mpr ⟨F.val,F.property,rfl⟩
  refine LinearEquiv.ofBijective (f.codRestrict _ hf) ⟨?_,?_⟩
  · intro F G h
    apply Subtype.ext
    apply IsFractionRing.injective (Ternary K) (Rat K)
    exact congrArg Subtype.val h
  · intro s
    obtain ⟨F,hF,he⟩ := mem_globalSections_fatPoints.mp s.property
    exact ⟨⟨F,hF⟩,Subtype.ext he.symm⟩

@[simp] theorem projectiveEquiv_apply (P : ι → Plane K) (w : ι → ℕ) (d : ℕ)
    (F : projectiveSystem P w d) :
    (projectiveEquiv P w d F).val = algebraMap (Ternary K) (Rat K) F.val := rfl

theorem h0_fatPoints (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    h0 (fatPoints P w) d = finrank K (projectiveSystem P w d) :=
  (projectiveEquiv P w d).finrank_eq.symm

theorem h0_eq_jet_kernel (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    h0 (fatPoints P w) d = finrank K (LinearMap.ker (jets P w d)) :=
  (h0_fatPoints P w d).trans (projectiveSystem_finrank P w d)

end Sections

open Sections

/-- Global sections at points on the standard affine chart. -/
theorem homogeneous_SHGH_h0_affine {n : ℕ} (hn : 36 ≤ n)
    (P : Fin n → Plane ℂ) (hp : VeryGeneral P) (d m : ℕ) :
    h0 (fatPoints P (fun _ => m)) d = (d+2).choose 2 - n * (m+1).choose 2 :=
  (h0_fatPoints _ _ _).trans (homogeneous_SHGH_projective hn P hp d m)

/-- Global sections of the twist of the homogeneous fat-point ideal,
with the points given by arbitrary very general representatives. -/
theorem homogeneous_SHGH_h0 {n : ℕ} (hn : 36 ≤ n)
    (x : Fin n → Fin 3 → ℂ) (hx : ProjectiveVeryGeneral x) (d m : ℕ) :
    h0 (homogeneousFatPoints x (fun _ => m)) d = (d+2).choose 2 - n * (m+1).choose 2 := by
  obtain ⟨hnz,hp⟩ := (projectiveVeryGeneral_iff x).mp hx
  rw [homogeneousFatPoints_chart hnz]
  exact homogeneous_SHGH_h0_affine hn _ hp d m

/-- The global sections formula outside a single countable family of proper
multihomogeneous zero sets, simultaneously for every degree and order. -/
theorem homogeneous_SHGH_h0_very_general (n : ℕ) (hn : 36 ≤ n) :
    ∃ S : Set (ProjCoord (Fin n)), S.Countable ∧
      (∀ p ∈ S, p ≠ 0 ∧ Multihomogeneous p ∧
        ∃ x, (∀ i, x i ≠ 0) ∧ x ∉ projectiveZeroSet p) ∧
      (∃ x, x ∉ ⋃ p ∈ S, projectiveZeroSet p) ∧
      ∀ x, x ∉ ⋃ p ∈ S, projectiveZeroSet p →
        (∀ i, x i 0 ≠ 0) ∧ Function.Injective (affineTuple x) ∧
        ∀ d m : ℕ, h0 (homogeneousFatPoints x (fun _ => m)) d =
          (d+2).choose 2 - n * (m+1).choose 2 := by
  refine ⟨projectiveExceptions (Fin n), projectiveExceptions_countable _,
    fun _ hp => ⟨hp.1,hp.2,projectiveZeroSet_proper hp⟩,?_,?_⟩
  · obtain ⟨x,hx⟩ := exists_projectiveVeryGeneral (Fin n)
    exact ⟨x,(projectiveVeryGeneral_iff_notMem_iUnion x).mp hx⟩
  · intro x h
    have hx := (projectiveVeryGeneral_iff_notMem_iUnion x).mpr h
    exact ⟨fun i => hx.ne_zero i 0,hx.distinct,homogeneous_SHGH_h0 hn x hx⟩

end
end SHGH36
