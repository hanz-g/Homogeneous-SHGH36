module

public import SHGH36.Existence

@[expose] public section

/-!
# A countable exceptional locus in the product of projective planes

Take all nonzero rational multihomogeneous equations on the coordinate
lifts. Their zero sets are invariant under independent changes of scale.
Avoiding all of them is equivalent to being in the standard affine chart
with algebraically independent coordinates. The equivalence uses separate
homogenization in each group of three variables.
-/

namespace SHGH36
open MvPolynomial
noncomputable section

/-- The rational polynomial ring in the homogeneous coordinates of the points. -/
abbrev ProjCoord (ι : Type) := MvPolynomial (ι × Fin 3) ℚ

variable {ι : Type}

/-- All terms have one fixed degree in each group of three variables. -/
def Multihomogeneous (p : ProjCoord ι) : Prop :=
  ∃ d : ι → ℕ, ∀ α ∈ p.support, ∀ i, ∑ j, α (i,j) = d i

/-- Equations for the exceptional hypersurfaces in the product of planes. -/
def projectiveExceptions (ι : Type) : Set (ProjCoord ι) := {p | p ≠ 0 ∧ Multihomogeneous p}

/-- A tuple of projective coordinate lifts avoids all exceptional hypersurfaces. -/
def ProjectiveVeryGeneral (x : ι → Fin 3 → ℂ) : Prop :=
  ∀ p ∈ projectiveExceptions ι, aeval (fun q => x q.1 q.2) p ≠ 0

/-- Coordinates in the chart where the first coordinate is nonzero. -/
def affineTuple (x : ι → Fin 3 → ℂ) (i : ι) (j : Fin 2) : ℂ :=
  x i j.succ / x i 0

/-- Coordinate lifts on the affine chart with first coordinate one. -/
def liftTuple (P : ι → Plane ℂ) (i : ι) : Fin 3 → ℂ := Fin.cons 1 (P i)

@[simp] theorem affineTuple_liftTuple (P : ι → Plane ℂ) :
    affineTuple (liftTuple P) = P := by
  funext i j
  simp [affineTuple, liftTuple]

theorem projectiveExceptions_countable (ι : Type) [Countable ι] :
    (projectiveExceptions ι).Countable := by
  have := countable_polynomials (ι × Fin 3)
  exact Set.to_countable _

theorem exists_projectiveVeryGeneral (ι : Type) [Countable ι] :
    ∃ x : ι → Fin 3 → ℂ, ProjectiveVeryGeneral x := by
  obtain ⟨x, hx⟩ := independent_complex (ι × Fin 3)
  exact ⟨fun i j => x (i,j), fun p hp h => hp.1 (algebraicIndependent_iff.mp hx p h)⟩

/-- A single injective affine tuple avoids any prescribed family of
nonzero rational equations. All such families are countable as sets. -/
theorem exists_avoid_rational_equations [Countable ι] {S : Set (Coord ι)}
    (hS : ∀ p ∈ S, p ≠ 0) :
    ∃ P : ι → Plane ℂ, Function.Injective P ∧ ∀ p ∈ S, specialize P p ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_veryGeneral ι
  exact ⟨P, hP.distinct, fun p hp => (veryGeneral_iff P).mp hP p (hS p hp)⟩

theorem coordinate_mem_projectiveExceptions (i : ι) (j : Fin 3) :
    X (i,j) ∈ projectiveExceptions ι := by
  classical
  refine ⟨X_ne_zero _, fun k => if i = k then 1 else 0, ?_⟩
  rw [support_X]
  intro α hα k
  rw [Finset.mem_singleton.mp hα]
  by_cases h : i = k <;> simp [Finsupp.single_apply, h]

theorem ProjectiveVeryGeneral.ne_zero {x : ι → Fin 3 → ℂ}
    (hx : ProjectiveVeryGeneral x) (i : ι) (j : Fin 3) : x i j ≠ 0 := by
  simpa only [aeval_X] using hx _ (coordinate_mem_projectiveExceptions i j)

/-- Zero set of a projective equation on tuples of coordinate lifts. -/
def projectiveZeroSet (p : ProjCoord ι) : Set (ι → Fin 3 → ℂ) :=
  {x | aeval (fun q => x q.1 q.2) p = 0}

theorem projectiveVeryGeneral_iff_notMem_iUnion (x : ι → Fin 3 → ℂ) :
    ProjectiveVeryGeneral x ↔ x ∉ ⋃ p ∈ projectiveExceptions ι, projectiveZeroSet p := by
  simp [ProjectiveVeryGeneral, projectiveZeroSet]

/-- Every exceptional equation misses a tuple of nonzero lifts. -/
theorem projectiveZeroSet_proper [Countable ι] {p : ProjCoord ι}
    (hp : p ∈ projectiveExceptions ι) :
    ∃ x : ι → Fin 3 → ℂ, (∀ i, x i ≠ 0) ∧ x ∉ projectiveZeroSet p := by
  obtain ⟨x, hx⟩ := exists_projectiveVeryGeneral ι
  exact ⟨x, fun i hi => hx.ne_zero i 0 (congrFun hi 0), hx p hp⟩

variable [Fintype ι]

/-- An individual multihomogeneous equation has the same vanishing locus
for every choice of nonzero scales on the point representatives. -/
theorem Multihomogeneous.scale_iff {p : ProjCoord ι} (hp : Multihomogeneous p)
    (x : ι → Fin 3 → ℂ) (u : ι → ℂ) (hu : ∀ i, u i ≠ 0) :
    aeval (fun q => u q.1 * x q.1 q.2) p ≠ 0 ↔ aeval (fun q => x q.1 q.2) p ≠ 0 := by
  obtain ⟨d, hd⟩ := hp
  have he : aeval (fun q => u q.1 * x q.1 q.2) p =
      (∏ i, u i ^ d i) * aeval (fun q => x q.1 q.2) p := by
    rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow, Finset.prod_mul_distrib]
    have hprod : ∏ q : ι × Fin 3, u q.1 ^ α q = ∏ i, u i ^ d i := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => by
        change ∏ j, u i ^ α (i,j) = u i ^ d i
        rw [Finset.prod_pow_eq_pow_sum, hd α hα i]
    rw [hprod, mul_left_comm]
  have hn : ∏ i, u i ^ d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu i)
  rw [he, mul_ne_zero_iff, and_iff_right hn]

theorem projectiveZeroSet_scale_iff {p : ProjCoord ι} (hp : Multihomogeneous p)
    (x : ι → Fin 3 → ℂ) (u : ι → ℂ) (hu : ∀ i, u i ≠ 0) :
    (fun i j => u i * x i j) ∈ projectiveZeroSet p ↔ x ∈ projectiveZeroSet p :=
  not_iff_not.mp (hp.scale_iff x u hu)

theorem projectiveVeryGeneral_scale_iff (x : ι → Fin 3 → ℂ) (u : ι → ℂ)
    (hu : ∀ i, u i ≠ 0) :
    ProjectiveVeryGeneral (fun i j => u i * x i j) ↔ ProjectiveVeryGeneral x :=
  forall_congr' fun _ => forall_congr' fun hp => hp.2.scale_iff x u hu

private theorem projectiveVeryGeneral_lift_iff {x : ι → Fin 3 → ℂ}
    (hx : ∀ i, x i 0 ≠ 0) :
    ProjectiveVeryGeneral x ↔ ProjectiveVeryGeneral (liftTuple (affineTuple x)) := by
  have he : (fun i j => x i 0 * liftTuple (affineTuple x) i j) = x := by
    funext i j
    cases j using Fin.cases with
    | zero => simp [liftTuple]
    | succ k => simp [liftTuple, affineTuple, mul_div_cancel₀ _ (hx i)]
  have h := projectiveVeryGeneral_scale_iff (liftTuple (affineTuple x)) (fun i => x i 0) hx
  rwa [he] at h

namespace Exceptional

/-- Set the first variable of each group to one. -/
def restrict (p : ProjCoord ι) : Coord ι :=
  aeval (fun q : ι × Fin 3 => Fin.cons (α := fun _ => Coord ι) 1 (fun j : Fin 2 => X (q.1,j)) q.2) p

omit [Fintype ι] in
theorem eval_restrict (p : ProjCoord ι) (P : ι → Plane ℂ) :
    specialize P (restrict p) = aeval (fun q => liftTuple P q.1 q.2) p := by
  change aeval (fun q : ι × Fin 2 => P q.1 q.2) (restrict p) = _
  rw [restrict, comp_aeval_apply]
  congr 2
  funext ⟨i,j⟩
  cases j using Fin.cases <;> simp [liftTuple]

/-- Restriction to the chart retains every nonzero multihomogeneous equation. -/
theorem restrict_ne_zero {p : ProjCoord ι} (hp : p ∈ projectiveExceptions ι) :
    restrict p ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_projectiveVeryGeneral ι
  have h := (projectiveVeryGeneral_lift_iff (fun i => hx.ne_zero i 0)).mp hx p hp
  rw [← eval_restrict] at h
  exact fun he => h (by rw [he, map_zero])

/-- Maximum affine degree in each pair of variables. -/
def blockDegree (p : Coord ι) (i : ι) : ℕ :=
  p.support.sup fun α => ∑ j, α (i,j)

/-- Supply the missing degree in the first coordinate of each point. -/
def pad (d : ι → ℕ) (α : ι × Fin 2 →₀ ℕ) : ι × Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q =>
    Fin.cons (α := fun _ => ℕ) (d q.1 - ∑ j, α (q.1,j))
      (fun j => α (q.1,j)) q.2

private theorem pad_zero (d : ι → ℕ) (α : ι × Fin 2 →₀ ℕ) (i : ι) :
    pad d α (i,0) = d i - ∑ j, α (i,j) := rfl

private theorem pad_succ (d : ι → ℕ) (α : ι × Fin 2 →₀ ℕ) (i : ι) (j : Fin 2) :
    pad d α (i,j.succ) = α (i,j) := by
  change Fin.cons (α := fun _ => ℕ) (d i - ∑ j, α (i,j)) (fun j => α (i,j)) j.succ = _
  rw [Fin.cons_succ]

/-- Homogenize separately in the variables of each point. -/
def multiLift (p : Coord ι) : ProjCoord ι :=
  ∑ α ∈ p.support, monomial (pad (blockDegree p) α) (p.coeff α)

theorem multiLift_multihomogeneous (p : Coord ι) : Multihomogeneous (multiLift p) := by
  classical
  refine ⟨blockDegree p, fun β hβ i => ?_⟩
  obtain ⟨α, hα, hβ'⟩ := Finset.mem_biUnion.mp (support_sum (show β ∈
    (∑ α ∈ p.support, monomial (pad (blockDegree p) α) (p.coeff α)).support from hβ))
  have hb := Finset.mem_singleton.mp (support_monomial_subset hβ')
  rw [hb, Fin.sum_univ_succ, pad_zero]
  simp only [pad_succ]
  exact Nat.sub_add_cancel (Finset.le_sup (f := fun α => ∑ j, α (i,j)) hα)

theorem eval_multiLift (p : Coord ι) (P : ι → Plane ℂ) :
    aeval (fun q => liftTuple P q.1 q.2) (multiLift p) = specialize P p := by
  change _ = aeval (fun q : ι × Fin 2 => P q.1 q.2) p
  conv_rhs => rw [p.as_sum]
  rw [multiLift, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun i _ => by
    rw [Fin.prod_univ_succ]
    simp only [liftTuple, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul, pad_succ]

theorem multiLift_mem {p : Coord ι} (hp : p ≠ 0) :
    multiLift p ∈ projectiveExceptions ι := by
  refine ⟨?_, multiLift_multihomogeneous p⟩
  obtain ⟨P, hP⟩ := exists_veryGeneral ι
  intro he
  exact (veryGeneral_iff P).mp hP p hp (by rw [← eval_multiLift, he, map_zero])

end Exceptional

theorem projectiveVeryGeneral_liftTuple_iff (P : ι → Plane ℂ) :
    ProjectiveVeryGeneral (liftTuple P) ↔ VeryGeneral P := by
  rw [veryGeneral_iff]
  constructor
  · intro h p hp
    rw [← Exceptional.eval_multiLift]
    exact h _ (Exceptional.multiLift_mem hp)
  · intro h p hp
    rw [← Exceptional.eval_restrict]
    exact h _ (Exceptional.restrict_ne_zero hp)

/-- Avoiding all exceptional projective equations is equivalent to being
in the first affine chart with algebraically independent coordinates. -/
theorem projectiveVeryGeneral_iff (x : ι → Fin 3 → ℂ) :
    ProjectiveVeryGeneral x ↔ (∀ i, x i 0 ≠ 0) ∧ VeryGeneral (affineTuple x) := by
  constructor
  · intro hx
    have h₀ := fun i => hx.ne_zero i 0
    exact ⟨h₀, (projectiveVeryGeneral_liftTuple_iff _).mp
      ((projectiveVeryGeneral_lift_iff h₀).mp hx)⟩
  · rintro ⟨h₀, h⟩
    exact (projectiveVeryGeneral_lift_iff h₀).mpr
      ((projectiveVeryGeneral_liftTuple_iff _).mpr h)

theorem ProjectiveVeryGeneral.distinct {x : ι → Fin 3 → ℂ} (hx : ProjectiveVeryGeneral x) :
    Function.Injective (affineTuple x) :=
  ((projectiveVeryGeneral_iff x).mp hx).2.distinct

end
end SHGH36
