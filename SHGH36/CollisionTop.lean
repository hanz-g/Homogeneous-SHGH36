module

public import SHGH36.Jets

@[expose] public section

/-! Binary forms and the graded pieces of a local jet condition. -/

namespace SHGH36
open MvPolynomial Module
noncomputable section

abbrev Grade (K : Type*) [Field K] (k : ℕ) :=
  ↥(homogeneousSubmodule (Fin 2) K k)

theorem dim_grade (K : Type*) [Field K] (k : ℕ) : finrank K (Grade K k) = k + 1 :=
  TauCeti.finrank_homogeneousSubmodule_fin_two K k

/-- The degree `k` homogeneous component as a binary form. -/
def grade (K : Type*) [Field K] (k : ℕ) : MvPolynomial (Fin 2) K →ₗ[K] Grade K k :=
  (homogeneousComponent k).codRestrict _ (homogeneousComponent_mem k)

def topPart (K : Type*) [Field K] (k : ℕ) : Forms K k →ₗ[K] Grade K k :=
  (grade K k).comp (restrictTotalDegree (Fin 2) K k).subtype

variable {K : Type*} [Field K] {κ : Type*}

/-- The order-`k` Taylor part in coordinates centred at `p`. -/
def taylorGrade (p : Plane K) (d k : ℕ) : Forms K d →ₗ[K] Grade K k :=
  (grade K k).comp ((taylor p).toLinearMap.comp (restrictTotalDegree (Fin 2) K d).subtype)

@[simp] theorem taylorGrade_apply (p : Plane K) (d k : ℕ) (f : Forms K d) :
    taylorGrade p d k f = grade K k (taylor p f.val) := rfl

/-- Top parts of polynomials of degree at most `k` meeting the given jet conditions. -/
def topSystem (Q : κ → Plane K) (w : κ → ℕ) (k : ℕ) : Submodule K (Grade K k) :=
  (LinearMap.ker (jets Q w k)).map (topPart K k)

@[simp] theorem grade_val (k : ℕ) (p : MvPolynomial (Fin 2) K) :
    (grade K k p).val = homogeneousComponent k p := rfl

@[simp] theorem topPart_apply (k : ℕ) (p : Forms K k) :
    topPart K k p = grade K k p.val := rfl

theorem mem_topSystem {Q : κ → Plane K} {w : κ → ℕ} {k : ℕ} {g : Grade K k} :
    g ∈ topSystem Q w k ↔ ∃ p : Forms K k,
      (∀ j, Vanishes (Q j) (w j) p.val) ∧ topPart K k p = g := by
  simp only [topSystem, Submodule.mem_map, mem_system]

theorem grade_eq_zero_iff {p : MvPolynomial (Fin 2) K} {k : ℕ} :
    grade K k p = 0 ↔ ∀ α : Exp2, α.degree = k → p.coeff α = 0 := by
  rw [← Subtype.val_inj, grade_val, Submodule.coe_zero]
  constructor
  · intro h α ha
    simpa [coeff_homogeneousComponent, ha]
      using congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff α) h
  · intro h
    ext α
    rw [coeff_homogeneousComponent]
    split
    · simp [h α ‹_›]
    · simp

theorem vanishes_iff_grade {p : Plane K} {m : ℕ} {f : MvPolynomial (Fin 2) K} :
    Vanishes p m f ↔ ∀ k, k < m → grade K k (taylor p f) = 0 := by
  constructor
  · intro h k hk
    exact grade_eq_zero_iff.mpr fun α ha => h α (ha ▸ hk)
  · intro h α ha
    exact grade_eq_zero_iff.mp (h _ ha) α rfl

theorem vanishes_succ_iff_grade {p : Plane K} {m : ℕ} {f : MvPolynomial (Fin 2) K} :
    Vanishes p (m + 1) f ↔ Vanishes p m f ∧ grade K m (taylor p f) = 0 := by
  rw [vanishes_iff_grade, vanishes_iff_grade]
  constructor
  · exact fun h => ⟨fun k hk => h _ (Nat.lt_succ_of_lt hk), h _ m.lt_succ_self⟩
  · rintro ⟨h, hm⟩ k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hm
    · exact h k hlt


/-- Injectivity in degree `l` rules out every nonzero graded piece through `l`. -/
theorem topSystem_eq_bot_of_injective {Q : κ → Plane K} {w : κ → ℕ} {k l : ℕ}
    (h : Function.Injective (jets Q w l)) (hk : k ≤ l) : topSystem Q w k = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨p, hp, rfl⟩ := mem_topSystem.mp hg
  have hp' : p.val ∈ restrictTotalDegree (Fin 2) K l :=
    (mem_restrictTotalDegree _ _ _).2 (((mem_restrictTotalDegree _ _ _).1 p.property).trans hk)
  have hpl : (⟨p.val, hp'⟩ : Forms K l) ∈ LinearMap.ker (jets Q w l) := mem_system.mpr hp
  rw [LinearMap.ker_eq_bot.mpr h, Submodule.mem_bot] at hpl
  have hp0 : p = 0 := Subtype.ext (congrArg (fun q : Forms K l => q.val) hpl)
  rw [hp0, map_zero]
  exact Submodule.zero_mem _

end
end SHGH36
