module

public import SHGH36.Critical
public import SHGH36.Order
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Jets and principal systems of bounded degree

The Chinese remainder theorem gives simultaneous arbitrary jets once the
degree is sufficiently large. A multiple of a fixed form vanishing to
order `a` has its order `a+c` jet determined by the multiplier's order
`c` jet. All assertions hold over any field.
-/

namespace SHGH36
open Module MvPolynomial
noncomputable section

variable {K ι : Type*} [Field K] {P : ι → Plane K}
  {f g : MvPolynomial (Fin 2) K} {p : Plane K} {u v d r : ℕ}

theorem Vanishes.mul (hf : Vanishes p u f) (hg : Vanishes p v g) :
    Vanishes p (u+v) (f*g) := by
  rw [vanishes_iff_mem_pow, pow_add]
  exact Ideal.mul_mem_mul (vanishes_iff_mem_pow.mp hf) (vanishes_iff_mem_pow.mp hg)

/-- A coordinate separating two points makes their ideal powers comaximal.
The Chinese remainder theorem can therefore use the actual order at
each point, including order zero. -/
theorem exists_mixed_taylor [Finite ι] (hP : Function.Injective P)
    (w : ι → ℕ) (y : Rows w → K) :
    ∃ f : MvPolynomial (Fin 2) K, ∀ i : Rows w,
      (taylor (P i.1) f).coeff i.2.val = y i := by
  classical
  have hpair : Pairwise (Function.onFun IsCoprime
      (fun i => vanishingIdeal K {P i} ^ w i)) := by
    intro i j hij
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hP.ne hij)
    let a : MvPolynomial (Fin 2) K := (X k - C (P i k)) * C (P j k - P i k)⁻¹
    apply IsCoprime.pow
    refine Ideal.isCoprime_iff_exists.mpr ⟨a, ?_, 1 - a, ?_, by abel⟩
    · simp [a]
    · simp [a, mul_inv_cancel₀ (sub_ne_zero.mpr hk.symm)]
  let (i : ι) := Fintype.ofFinite (Part (w i))
  let localJet (i : ι) := ∑ α : Part (w i), monomial α.val (y ⟨i, α⟩)
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal hpair
    (fun i => taylor (-P i) (localJet i))
  refine ⟨f, ?_⟩
  rintro ⟨i, α⟩
  have h := (vanishes_iff_mem_pow.mpr (hf i)) α.val α.property
  rw [map_sub, taylor_taylor, add_neg_cancel, taylor_zero, AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h
  change (taylor (P i) f).coeff α.val = y ⟨i, α⟩
  rw [h]
  simp [localJet, coeff_monomial, Subtype.val_inj]

/-- A single degree works for all prescribed jet values. -/
theorem exists_surjective_jets [Finite ι] (hP : Function.Injective P) (w : ι → ℕ) :
    ∃ d, Function.Surjective (jets P w d) := by
  classical
  let _ := Fintype.ofFinite (Rows w)
  let B := Pi.basisFun K (Rows w)
  choose f hf using fun i => exists_mixed_taylor hP w (B i)
  let d := Finset.univ.sup fun i => (f i).totalDegree
  refine ⟨d, LinearMap.range_eq_top.mp ?_⟩
  rw [eq_top_iff, ← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hi : (f i).totalDegree ≤ d :=
    Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ i)
  refine ⟨⟨f i, (mem_restrictTotalDegree _ _ _).mpr hi⟩, ?_⟩
  funext j
  rw [jets_apply, ← coeff_taylor]
  exact hf i j

namespace Bezout

/-- All multiples of a fixed polynomial in a bounded degree space. -/
def multiples (f : MvPolynomial (Fin 2) K) (d : ℕ) : Submodule K (Forms K d) where
  carrier := {x | f ∣ x.val}
  zero_mem' := dvd_zero _
  add_mem' := fun hx hy => dvd_add hx hy
  smul_mem' := by
    intro a x hx
    change f ∣ a • x.val
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hx _

@[simp] theorem mem_multiples {x : Forms K d} : x ∈ multiples f d ↔ f ∣ x.val := Iff.rfl

/-- A common multiple of relatively prime polynomials is a multiple of
their product, with no loss from the degree filtration. -/
theorem multiples_inf (hfg : IsRelPrime f g) (d : ℕ) :
    multiples f d ⊓ multiples g d = multiples (f*g) d := by
  ext x
  simp only [Submodule.mem_inf, mem_multiples]
  exact ⟨fun h => hfg.mul_dvd h.1 h.2, fun h =>
    ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩

def mulForms (f : MvPolynomial (Fin 2) K) {r d : ℕ} (hd : f.totalDegree + r = d) :
    Forms K r →ₗ[K] Forms K d :=
  ((LinearMap.mulLeft K f).comp (restrictTotalDegree (Fin 2) K r).subtype).codRestrict _
    fun x => (mem_restrictTotalDegree _ _ _).mpr <| (totalDegree_mul f x.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp x.property) _).trans_eq hd)

@[simp] theorem mulForms_apply (hd : f.totalDegree + r = d) (x : Forms K r) :
    (mulForms f hd x).val = f*x.val := rfl

theorem range_mulForms (hf : f ≠ 0) (hd : f.totalDegree + r = d) :
    LinearMap.range (mulForms f hd) = multiples f d := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have hdeg : y.totalDegree ≤ r := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hx := (mem_restrictTotalDegree _ _ _).mp x.property
      rw [hy, totalDegree_mul_of_isDomain hf hy0, ← hd] at hx
      exact Nat.le_of_add_le_add_left hx
    exact ⟨⟨y, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩, Subtype.ext hy.symm⟩

theorem dim_multiples (hf : f ≠ 0) (hd : f.totalDegree + r = d) :
    finrank K (multiples f d) = sections r := by
  have hinj : Function.Injective (mulForms f hd) := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ hf (congrArg (fun z : Forms K d => z.val) h))
  rw [← range_mulForms hf hd, LinearMap.finrank_range_of_inj hinj, dim_forms]

/-- At each point `f` supplies `a i` orders for free, so the image of its
multiples in order `a+c` jets has dimension at most the length of `c`. -/
theorem dim_jets_multiples_le [Fintype ι] (hf : f ≠ 0) (hd : f.totalDegree + r = d)
    (a c : ι → ℕ) (ha : ∀ i, Vanishes (P i) (a i) f) :
    finrank K ((multiples f d).map (jets P (a+c) d)) ≤ ∑ i, length (c i) := by
  let L := (jets P (a+c) d).comp (mulForms f hd)
  have hk : LinearMap.ker (jets P c r) ≤ LinearMap.ker L := by
    intro x hx
    unfold L
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, mem_system]
    exact fun i => (ha i).mul (mem_system.mp hx i)
  have hker := Submodule.finrank_mono hk
  have h₁ := (jets P c r).finrank_range_add_finrank_ker
  have h₂ := L.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_le (LinearMap.range (jets P c r))
  rw [dim_rows] at h₃
  rw [← range_mulForms hf hd, ← LinearMap.range_comp]
  change finrank K (LinearMap.range L) ≤ _
  omega

end Bezout
end
end SHGH36
