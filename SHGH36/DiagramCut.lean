module

public import SHGH36.DiagramEuler
public import SHGH36.Collision
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-! Diagram cutting by specializing one point. Allow signed weights so
either end of either coordinate can be used in the cut. A common power of
the scaling parameter clears denominators, and the filtered rank lemma
takes the limit. -/

namespace SHGH36.Diagram
open MvPolynomial Module Filter Collision
noncomputable section

def Small (N : ℕ) (D : Set Exp2) : Prop :=
  ∃ s : Finset Exp2, D ⊆ ↑s ∧ s.card ≤ N

def Supported (D : Set Exp2) (f : Poly) : Prop := ∀ α ∈ f.support, α ∈ D

def probe (m : ℕ) : Poly →ₗ[ℂ] Rows (fun _ : Unit => m) → ℂ :=
  evalJets (fun _ => 1) (fun _ => m)

/-- N is a bound on the initial number of coefficients. The estimate
holds for every family supported on the diagram, and for any number
of points. -/
def Attains (m N : ℕ) (D : Set Exp2) : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : V →ₗ[ℂ] Poly), Function.Injective A → (∀ x, Supported D (A x)) →
    ∃ P : Fin n → Plane ℂ,
      finrank ℂ (LinearMap.ker ((evalJets P (fun _ => m)).comp A)) ≤ N - n * length m

/-- For every section with vanishing jets at (1,1), the highest-weight
monomials belong to the residual diagram. -/
def Pivots (m : ℕ) (w : Plane ℤ) (D R : Set Exp2) : Prop :=
  ∀ f : Poly, Supported D f → Vanishes 1 m f → ∀ α ∈ f.support,
    (∀ β ∈ f.support, Finsupp.weight w β ≤ Finsupp.weight w α) → α ∈ R

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {m N N' B : ℕ} {D R : Set Exp2} {w : Plane ℤ}

theorem Attains.mono (h : Attains m N D) (hR : R ⊆ D) (hN : N ≤ N') : Attains m N' R := by
  intro n V _ _ _ A hi hA
  obtain ⟨P, hP⟩ := h n V A hi (fun x _ hα => hR (hA x _ hα))
  exact ⟨P, hP.trans (Nat.sub_le_sub_right hN _)⟩

theorem Small.finrank_le (h : Small N D) (A : V →ₗ[ℂ] Poly) (hi : Function.Injective A)
    (hA : ∀ x, Supported D (A x)) : finrank ℂ V ≤ N := by
  obtain ⟨s, hs, hN⟩ := h
  let F : V →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi fun α => (lcoeff ℂ α.val).comp A
  have hF : Function.Injective F := by
    intro x y he
    apply hi
    ext α
    by_cases hα : α ∈ s
    · exact congrFun he ⟨α,hα⟩
    · have hz (v : V) : (A v).coeff α = 0 :=
        of_not_not fun hn => hα (hs (hA v α (mem_support_iff.mpr hn)))
      rw [hz, hz]
  have hle := LinearMap.finrank_le_finrank_of_injective hF
  rw [finrank_pi, Fintype.card_coe] at hle
  exact hle.trans hN

theorem attains_empty (m : ℕ) : Attains m 0 ∅ := by
  intro n V _ _ _ A hi hA
  have he : Small 0 ∅ := ⟨∅, Set.empty_subset _, le_rfl⟩
  exact ⟨0, (Submodule.finrank_le _).trans (by simpa using he.finrank_le A hi hA)⟩

theorem Small.weight_bounds (h : Small N D) (w : Plane ℤ) :
    ∃ B : ℕ, ∀ α ∈ D, -(B : ℤ) ≤ Finsupp.weight w α ∧ Finsupp.weight w α ≤ B := by
  obtain ⟨s, hs, _⟩ := h
  let r (α : Exp2) := (Finsupp.weight w α).natAbs
  refine ⟨s.sup r, fun α hα => ?_⟩
  have hh : (Finsupp.weight w α).natAbs ≤ s.sup r := Finset.le_sup (f := r) (hs hα)
  omega

theorem coeff_signed_rescale (z : ℂ) (hz : z ≠ 0) (w : Plane ℤ) (f : Poly) (α : Exp2) :
    (rescale (fun i => z ^ w i) f).coeff α = z ^ Finsupp.weight w α * f.coeff α := by
  rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_two, Finsupp.weight_eq_sum,
    Fin.sum_univ_two, zpow_add₀ hz, nsmul_eq_mul, nsmul_eq_mul, zpow_mul', zpow_mul',
    zpow_natCast, zpow_natCast]

theorem rescale_sum (z : ℂ) (hz : z ≠ 0) {f : Poly}
    (hb : ∀ α ∈ f.support, -(B : ℤ) ≤ Finsupp.weight w α ∧ Finsupp.weight w α ≤ B) :
    z ^ B • rescale (fun i => z ^ w i) f =
      ∑ k ∈ Finset.range (2 * B + 1),
        z ^ k • weightedHomogeneousComponent w ((k : ℤ) - B) f := by
  ext α
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_signed_rescale z hz,
    coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_weightedHomogeneousComponent]
  by_cases hα : f.coeff α = 0
  · simp [hα]
  obtain ⟨h₀, h₁⟩ := hb α (mem_support_iff.mpr hα)
  let k := ((B : ℤ) + Finsupp.weight w α).toNat
  have hk : (k : ℤ) = B + Finsupp.weight w α := by unfold k; omega
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega), ← zpow_natCast z k, hk, zpow_add₀ hz, zpow_natCast, mul_assoc]
  · intro j _ hj
    rw [ite_eq_right (by omega), mul_zero]

def gradeMap (m B : ℕ) (w : Plane ℤ) (A : V →ₗ[ℂ] Poly) (k : ℕ) :=
  (probe m).comp ((weightedHomogeneousComponent w ((k : ℤ) - B)).comp A)

def lower (m B : ℕ) (w : Plane ℤ) (D : Set Exp2) (k : ℕ) :=
  (restrictSupport ℂ {α : Exp2 | α ∈ D ∧ Finsupp.weight w α < (k : ℤ) - B}).map (probe m)

theorem gradeMap_le_lower (A : V →ₗ[ℂ] Poly) (hA : ∀ x, Supported D (A x))
    (m B : ℕ) (w : Plane ℤ) (i j : ℕ) (hij : j < i) :
    LinearMap.range (gradeMap m B w A j) ≤ lower m B w D i := by
  rintro _ ⟨x,rfl⟩
  refine ⟨weightedHomogeneousComponent w ((j : ℤ) - B) (A x),
    (mem_restrictSupport_iff ℂ).mpr ?_, rfl⟩
  intro α hα
  rw [Finset.mem_coe, support_weightedHomogeneousComponent] at hα
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hα
  exact ⟨hA x α h1, by omega⟩

theorem Pivots.limit (h : Pivots m w D R)
    (hb : ∀ α ∈ D, -(B : ℤ) ≤ Finsupp.weight w α ∧ Finsupp.weight w α ≤ B)
    {A : V →ₗ[ℂ] Poly} {x : V} (hx : Supported D (A x))
    (hl : ∀ k, k ≤ 2 * B → gradeMap m B w A k x ∈ lower m B w D k) :
    Supported R (A x) := by
  intro α hα
  obtain ⟨h₀,h₁⟩ := hb α (hx α hα)
  let k := ((B : ℤ) + Finsupp.weight w α).toNat
  have hk : (k : ℤ) - B = Finsupp.weight w α := by unfold k; omega
  obtain ⟨g,hg,he⟩ := hl k (by omega)
  have hgm : ∀ β ∈ g.support, β ∈ D ∧ Finsupp.weight w β < Finsupp.weight w α := by
    intro β hβ
    have hh : β ∈ D ∧ Finsupp.weight w β < (k : ℤ) - B :=
      (mem_restrictSupport_iff ℂ).mp hg hβ
    rwa [hk] at hh
  let p := weightedHomogeneousComponent w (Finsupp.weight w α) (A x)
  have hpe : probe m g = probe m p := by
    change probe m g = probe m (weightedHomogeneousComponent w ((k : ℤ) - B) (A x)) at he
    rwa [hk] at he
  have hs : ∀ β ∈ (p - g).support, β ∈ D ∧ Finsupp.weight w β ≤ Finsupp.weight w α := by
    intro β hβ
    rcases Finset.mem_union.mp (support_sub _ _ _ hβ) with hβ | hβ
    · unfold p at hβ
      rw [support_weightedHomogeneousComponent] at hβ
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hβ
      exact ⟨hx _ h1,h2.le⟩
    · exact ⟨(hgm _ hβ).1,(hgm _ hβ).2.le⟩
  have hv : Vanishes 1 m (p - g) := by
    have hz : probe m (p - g) = 0 := by rw [map_sub, hpe, sub_self]
    exact evalJets_eq_zero.mp hz ()
  refine h _ (fun β hβ => (hs β hβ).1) hv α ?_ (fun β hβ => (hs β hβ).2)
  have hg0 : g.coeff α = 0 := by
    by_contra hn
    exact lt_irrefl _ (hgm _ (mem_support_iff.mpr hn)).2
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hg0, sub_zero]
  simpa [p, coeff_weightedHomogeneousComponent] using mem_support_iff.mp hα

theorem scaled_zero {z : ℂ} (hz : z ≠ 0) {x : V} {A : V →ₗ[ℂ] Poly}
    (hb : ∀ α ∈ (A x).support, -(B : ℤ) ≤ Finsupp.weight w α ∧ Finsupp.weight w α ≤ B)
    (hv : Vanishes (fun i => z ^ w i) m (A x)) :
    (∑ j ∈ Finset.range (2 * B + 1), z ^ j • gradeMap m B w A j :
      V →ₗ[ℂ] Rows (fun _ : Unit => m) → ℂ) x = 0 := by
  have hv' : Vanishes ((fun i => z ^ w i) * 1) m (A x) := by simpa
  have he : probe m (rescale (fun i => z ^ w i) (A x)) = 0 :=
    evalJets_eq_zero.mpr fun _ => hv'.rescale
  have hs := congrArg (probe m) (rescale_sum z hz hb)
  rw [map_smul, he, smul_zero, map_sum] at hs
  simp only [map_smul] at hs
  rw [LinearMap.sum_apply]
  exact hs.symm

/-- One cut removes a full jet. A final cut is allowed to remove
a smaller diagram. -/
theorem Attains.of_pivots (hc : Small N D) (h : Pivots m w D R)
    (hr : Attains m N' R) (hle : N' ≤ N - length m) : Attains m N D := by
  intro n V _ _ _ A hi hA
  cases n with
  | zero =>
    refine ⟨0,(Submodule.finrank_le _).trans ?_⟩
    simpa using hc.finrank_le A hi hA
  | succ n =>
    let U := (restrictSupport ℂ R).comap A
    obtain ⟨Q, hQ⟩ := hr n U (A.comp U.subtype) (hi.comp U.subtype_injective)
      (fun x _ hα => (mem_restrictSupport_iff ℂ).mp x.property hα)
    let F := (evalJets Q (fun _ => m)).comp A
    let T := (LinearMap.ker (F.comp U.subtype)).map U.subtype
    have ht : finrank ℂ T ≤ N' - n * length m :=
      (Submodule.finrank_map_le _ _).trans hQ
    obtain ⟨B, hb⟩ := hc.weight_bounds w
    have hl := filtered_limit (gradeMap m B w A) (lower m B w D) (2 * B)
      (gradeMap_le_lower A hA m B w) F T (by
        intro x hx hlim
        have hx' : x ∈ U := (mem_restrictSupport_iff ℂ).mpr
          (fun _ hα => h.limit hb (hA x) hlim _ hα)
        exact ⟨⟨x,hx'⟩, LinearMap.mem_ker.mpr hx, rfl⟩)
    obtain ⟨z,hz,hz0⟩ := (hl.and (eventually_cofinite_ne 0)).exists
    let P : Fin (n+1) → Plane ℂ := Fin.cons (fun i => z ^ w i) Q
    refine ⟨P,(Submodule.finrank_mono ?_).trans (hz.trans (ht.trans ?_))⟩
    · intro x hx
      have hv := evalJets_eq_zero.mp (LinearMap.mem_ker.mp hx)
      constructor
      · apply LinearMap.mem_ker.mpr
        exact evalJets_eq_zero.mpr fun i => by simpa [P] using hv i.succ
      · apply LinearMap.mem_ker.mpr
        exact scaled_zero hz0 (fun α hα => hb α (hA x α hα)) (by simpa [P] using hv 0)
    · rw [Nat.succ_mul]
      omega

theorem Attains.expected {n m d : ℕ} (h : Attains m (sections d) D)
    (hD : ∀ α : Exp2, α.degree ≤ d → α ∈ D)
    {P : Fin n → Plane ℂ} (hp : VeryGeneral P) : Expected P d m := by
  let A := (restrictTotalDegree (Fin 2) ℂ d).subtype
  obtain ⟨Q, hQ⟩ := h n (Forms ℂ d) A (Submodule.subtype_injective _)
    (fun x α hα => hD _ ((mem_restrictSupport_iff ℂ).mp x.property hα))
  apply hp.expected (Q := Q)
  have he : (evalJets Q (fun _ => m)).comp A = eqJets Q d m :=
    LinearMap.ext (fun x => evalJets_eq_jets _ _ x)
  rw [he] at hQ
  have hle : Hilbert Q d m ≤ sections d - n * length m := hQ
  apply Nat.le_antisymm hle
  have h1 := (eqJets Q d m).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range (eqJets Q d m))
  rw [dim_forms] at h1
  rw [dim_eqRows] at h2
  unfold Hilbert
  omega

end
end SHGH36.Diagram
