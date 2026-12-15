module

public import SHGH36.ProjectiveForms

@[expose] public section

/-!
The projective linear system as an actual submodule of the ternary
polynomial ring. Its vector-space dimension counts sections, so the empty
linear system has dimension zero in the formula.
-/

namespace SHGH36

open MvPolynomial Module
noncomputable section

variable {ι K : Type*} [Field K] {n d m : ℕ}

/-- Degree-`d` ternary homogeneous forms in the intersection of the specified
powers of the point ideals of `[1 : Pᵢ₀ : Pᵢ₁]`. -/
def projectiveSystem (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) : Submodule K (Ternary K) :=
  homogeneousSubmodule (Fin 3) K d ⊓
    Submodule.restrictScalars K (⨅ i, projectivePointIdeal (P i) ^ w i : Ideal (Ternary K))

theorem mem_projectiveSystem {P : ι → Plane K} {w : ι → ℕ} {F : Ternary K} :
    F ∈ projectiveSystem P w d ↔ F.IsHomogeneous d ∧
      ∀ i, F ∈ projectivePointIdeal (P i) ^ w i := by
  change (F.IsHomogeneous d ∧ F ∈ (⨅ i, projectivePointIdeal (P i) ^ w i : Ideal (Ternary K))) ↔ _
  rw [Ideal.mem_iInf]

/-- On fixed-degree forms, membership in the projective system is exactly
the kernel condition for affine jet evaluation. -/
theorem mem_projectiveSystem_iff {P : ι → Plane K} {w : ι → ℕ} {F : TernaryForms K d} :
    F.val ∈ projectiveSystem P w d ↔
      dehomogenizeEquiv K d F ∈ LinearMap.ker (jets P w d) := by
  have hF : F.val.IsHomogeneous d := F.property
  rw [mem_projectiveSystem, and_iff_right hF, mem_system, dehomogenizeEquiv_apply]
  exact forall_congr' fun i => (vanishes_dehomogenize_iff hF (P i) (w i)).symm

/-- Restricting dehomogenization gives a linear equivalence of the two
systems. The point set and the orders may be arbitrary. -/
def projectiveSystemEquiv (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    projectiveSystem P w d ≃ₗ[K] ↥(LinearMap.ker (jets P w d)) := by
  have hle : projectiveSystem P w d ≤ homogeneousSubmodule (Fin 3) K d := inf_le_left
  let e := dehomogenizeEquiv K d
  let f := e.toLinearMap.comp (Submodule.inclusion hle)
  have hf (F : projectiveSystem P w d) : f F ∈ LinearMap.ker (jets P w d) :=
    (mem_projectiveSystem_iff (F := Submodule.inclusion hle F)).mp F.property
  refine LinearEquiv.ofBijective (f.codRestrict _ hf) ⟨?_, ?_⟩
  · intro F G h
    have hfg : f F = f G := congrArg (fun z : LinearMap.ker (jets P w d) => z.val) h
    exact Submodule.inclusion_injective hle (e.injective hfg)
  · intro g
    have hg : (e.symm g.val).val ∈ projectiveSystem P w d :=
      (mem_projectiveSystem_iff (F := e.symm g.val)).mpr
        (show e (e.symm g.val) ∈ LinearMap.ker (jets P w d) by
          rw [e.apply_symm_apply]
          exact g.property)
    exact ⟨⟨_,hg⟩, Subtype.ext (e.apply_symm_apply g.val)⟩

@[simp] theorem projectiveSystemEquiv_apply (P : ι → Plane K) (w : ι → ℕ) (d : ℕ)
    (F : projectiveSystem P w d) :
    (projectiveSystemEquiv P w d F).val.val = TauCeti.dehomogenize 0 F.val := rfl

theorem projectiveSystem_finrank (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) :
    finrank K (projectiveSystem P w d) = finrank K (LinearMap.ker (jets P w d)) :=
  (projectiveSystemEquiv P w d).finrank_eq

theorem expected_iff_projective {P : Fin n → Plane K} :
    Expected P d m ↔ finrank K (projectiveSystem P (fun _ => m) d) =
      sections d - n*length m := by
  rw [projectiveSystem_finrank]
  rfl

/-- The homogeneous dimension formula for the actual intersection of
ordinary powers of the projective point ideals. -/
theorem Expected.projective {P : Fin n → Plane K} (h : Expected P d m) :
    finrank K (projectiveSystem P (fun _ => m) d) = sections d - n*length m :=
  expected_iff_projective.mp h

end
end SHGH36
