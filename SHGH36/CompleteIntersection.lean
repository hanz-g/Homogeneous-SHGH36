module

public import SHGH36.CompleteIntersectionLine
public import SHGH36.Bezout
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Regularity of an affine complete intersection

Write `V_d` for the image of the forms of degree at most `d` in the affine
quotient by the two equations. The Bézout dimension count gives an equation
for any linear coordinate in this quotient. On a fibre avoiding the roots
of that equation, the two restrictions are coprime.

With the slope chosen to preserve the degree of the first equation,
univariate division shows `V_{d+1} ⊆ ℓ V_d` for the equation `ℓ` of this
fibre as soon as `d + 2 ≥ deg f + deg g`. Thus the dimensions, and hence
the spaces, stabilize at the required bound, even if there are intersections
at infinity.
-/

namespace SHGH36
open MvPolynomial Module
noncomputable section

namespace CompleteIntersection

variable {K : Type*} [Field K] {f g : Poly K}

/-- The degree filtration on the affine quotient. -/
def piece (I : Ideal (Poly K)) (d : ℕ) : Submodule K (Poly K ⧸ I) :=
  (restrictTotalDegree (Fin 2) K d).map (Ideal.Quotient.mkₐ K I).toLinearMap

instance finitePiece (I : Ideal (Poly K)) (d : ℕ) : Module.Finite K (piece I d) := by
  unfold piece
  infer_instance

theorem mem_piece {I : Ideal (Poly K)} {d : ℕ} {x : Poly K ⧸ I} :
    x ∈ piece I d ↔ ∃ p : Poly K, p.totalDegree ≤ d ∧ Ideal.Quotient.mk I p = x := by
  rw [piece, Submodule.mem_map]
  simp only [mem_restrictTotalDegree, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]

open Bezout in
theorem dim_piece_le (hf : f ≠ 0) (hg : g ≠ 0) (hfg : IsRelPrime f g)
    {d r : ℕ} (hd : f.totalDegree + g.totalDegree + r = d) :
    finrank K (piece (Ideal.span {f,g}) d) ≤ f.totalDegree * g.totalDegree := by
  let I := Ideal.span ({f,g} : Set (Poly K))
  let J := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (restrictTotalDegree (Fin 2) K d)
  have hker : multiples f d ⊔ multiples g d ≤ LinearMap.ker J := by
    apply sup_le
    · rintro p ⟨a,ha⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_pair.mpr ⟨a,0, by simp [ha, mul_comm]⟩)
    · rintro p ⟨b,hb⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_pair.mpr ⟨0,b, by simp [hb, mul_comm]⟩)
  have h := J.finrank_range_add_finrank_ker
  have hr : LinearMap.range J = piece I d := LinearMap.range_domRestrict _ _
  rw [hr, dim_forms] at h
  have he := codim_sup_multiples hf hg hfg hd
  have hl := Submodule.finrank_mono hker
  exact Nat.le_of_add_le_add_left <| calc
    finrank K ↥(multiples f d ⊔ multiples g d) + finrank K (piece I d)
      ≤ finrank K (LinearMap.ker J) + finrank K (piece I d) := Nat.add_le_add_right hl _
    _ = sections d := (Nat.add_comm _ _).trans h
    _ = _ := he.symm

/-- A finite-dimensional part of the quotient already contains enough
powers of a linear coordinate to witness its algebraicity. -/
private theorem axis_relation (hf : f ≠ 0) (hg : g ≠ 0) (hfg : IsRelPrime f g) (u : K) :
    ∃ (d : ℕ) (a : Fin (d+1) → K), (∃ i, a i ≠ 0) ∧
      (∑ i, a i • (axis u) ^ i.val) ∈ Ideal.span ({f,g} : Set (Poly K)) := by
  let d := f.totalDegree + g.totalDegree + f.totalDegree * g.totalDegree
  let I := Ideal.span ({f,g} : Set (Poly K))
  have hd : finrank K (piece I d) ≤ f.totalDegree * g.totalDegree :=
    dim_piece_le hf hg hfg (r := f.totalDegree * g.totalDegree) rfl
  have hv (i : Fin (d+1)) : Ideal.Quotient.mk I ((axis u) ^ i.val) ∈ piece I d := by
    refine mem_piece.mpr ⟨_,?_,rfl⟩
    exact (totalDegree_pow _ _).trans <| (Nat.mul_le_mul_left _ (axis_degree u)).trans <|
      (mul_one _).trans_le i.is_le
  let v := fun i : Fin (d+1) => (⟨_, hv i⟩ : piece I d)
  have hn : ¬ LinearIndependent K v := by
    intro hi
    have h := hi.fintype_card_le_finrank.trans hd
    rw [Fintype.card_fin] at h
    unfold d at h
    omega
  obtain ⟨a,ha,ha'⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨d,a,ha',Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change Ideal.Quotient.mkₐ K I _ = 0
  have he := congrArg (fun x : piece I d => x.val) ha
  simpa only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
    Ideal.Quotient.mkₐ_eq_mk, v] using he

private theorem exists_nonroot [Infinite K] {d : ℕ} (a : Fin (d+1) → K)
    (ha : ∃ i, a i ≠ 0) : ∃ t, ∑ i, a i * t ^ i.val ≠ 0 := by
  by_contra! hn
  let P : Polynomial K := ∑ i, Polynomial.C (a i) * Polynomial.X ^ i.val
  have hz : P = 0 := by
    apply Polynomial.funext
    intro t
    simp [P, Polynomial.eval_finsetSum, hn]
  obtain ⟨i,hi⟩ := ha
  apply hi
  have h := congrArg (fun q : Polynomial K => q.coeff i.val) hz
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj] using h

/-- On a suitable line parallel to the chosen direction, the two
restrictions generate the unit ideal. -/
theorem exists_intercept [Infinite K] (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : IsRelPrime f g) (u : K) :
    ∃ t, IsCoprime (restrictLine u t f) (restrictLine u t g) := by
  obtain ⟨d,a,ha,he⟩ := axis_relation hf hg hfg u
  obtain ⟨t,ht⟩ := exists_nonroot a ha
  obtain ⟨A,B,hAB⟩ := Ideal.mem_span_pair.mp he
  let c := ∑ i, a i * t ^ i.val
  let R := restrictLine u t
  have hc : R A * R f + R B * R g = Polynomial.C c := by
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_sum]
    simp only [R, map_smul, map_pow, restrictLine_axis, Polynomial.smul_eq_C_mul]
    simp only [c, map_sum, map_mul, map_pow]
  refine ⟨t, Polynomial.C c⁻¹ * R A, Polynomial.C c⁻¹ * R B, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hc, ← map_mul, inv_mul_cancel₀ ht, map_one]

theorem piece_stabilizes {u t : K}
    (hr : (restrictLine u t f).natDegree = f.totalDegree)
    (hcp : IsCoprime (restrictLine u t f) (restrictLine u t g))
    (hf : 0 < f.totalDegree) (hg : 0 < g.totalDegree)
    {d : ℕ} (hd : f.totalDegree + g.totalDegree ≤ d + 2) :
    piece (Ideal.span {f,g}) d = piece (Ideal.span {f,g}) (d+1) := by
  let I := Ideal.span ({f,g} : Set (Poly K))
  let μ := LinearMap.mulLeft K (Ideal.Quotient.mk I (line u t))
  have h₁ : piece I d ≤ piece I (d+1) := by
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_piece.mp hx
    exact mem_piece.mpr ⟨p, Nat.le_succ_of_le hp, he⟩
  have h₂ : piece I (d+1) ≤ (piece I d).map μ := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_piece.mp hx
    obtain ⟨q,hq,he⟩ := reduce_on_line hr hcp hf hg hd p hp
    refine ⟨Ideal.Quotient.mk I q, mem_piece.mpr ⟨q,hq,rfl⟩, ?_⟩
    have hz : Ideal.Quotient.mk I (p - line u t * q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_sub, map_mul, sub_eq_zero] at hz
    exact hz.symm
  exact Submodule.eq_of_le_of_finrank_eq h₁
    (Nat.le_antisymm (Submodule.finrank_mono h₁)
      ((Submodule.finrank_mono h₂).trans (Submodule.finrank_map_le μ _)))

/-- Every class admits a representative of degree at most `deg f + deg g - 2`. -/
theorem representative [Infinite K] (hf : 0 < f.totalDegree) (hg : 0 < g.totalDegree)
    (hfg : IsRelPrime f g) (p : Poly K) :
    ∃ q : Poly K, q.totalDegree + 2 ≤ f.totalDegree + g.totalDegree ∧
      p - q ∈ Ideal.span {f,g} := by
  have hf' : f ≠ 0 := fun h => by simp [h] at hf
  have hg' : g ≠ 0 := fun h => by simp [h] at hg
  obtain ⟨u,hu⟩ := exists_slope hf'
  obtain ⟨t,ht⟩ := exists_intercept hf' hg' hfg u
  let I := Ideal.span ({f,g} : Set (Poly K))
  let d := f.totalDegree + g.totalDegree - 2
  have hs (n : ℕ) : piece I (d+n) = piece I d := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (piece_stabilizes (hu t) ht hf hg (d := d+n) (by unfold d; omega)).symm.trans ih
  have hp : Ideal.Quotient.mk I p ∈ piece I (d+p.totalDegree) :=
    mem_piece.mpr ⟨p, Nat.le_add_left _ _, rfl⟩
  rw [hs] at hp
  obtain ⟨q,hq,he⟩ := mem_piece.mp hp
  refine ⟨q, by unfold d at hq; omega, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact he.symm

end CompleteIntersection

variable {K : Type*} [Field K] {f g : MvPolynomial (Fin 2) K}
  {L : MvPolynomial (Fin 2) K →ₗ[K] K}

private theorem annihilator_constant (hf : f ≠ 0) (hd : f.totalDegree = 0)
    (hfL : ∀ p, L (f*p) = 0) : L = 0 := by
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : f.coeff 0 ≠ 0 := fun hz => hf (he.trans (by rw [hz,map_zero]))
  apply LinearMap.ext
  intro p
  have h := hfL p
  rw [he, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- A functional annihilating two relatively prime principal ideals and
all forms through degree `deg f + deg g - 2` vanishes identically. -/
theorem annihilator_eq_zero_of_isRelPrime [Infinite K]
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (hfL : ∀ p, L (f*p) = 0) (hgL : ∀ p, L (g*p) = 0)
    (hlow : ∀ p, p.totalDegree + 2 ≤ f.totalDegree + g.totalDegree → L p = 0) :
    L = 0 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h | h
  · exact annihilator_constant hf h hfL
  rcases Nat.eq_zero_or_pos g.totalDegree with h' | h'
  · exact annihilator_constant hg h' hgL
  apply LinearMap.ext
  intro p
  obtain ⟨q,hq,he⟩ := CompleteIntersection.representative h h' hfg p
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp he
  have hp : p = a * f + b * g + q := by rw [hab, sub_add_cancel]
  rw [hp, map_add, map_add, mul_comm a, mul_comm b, hfL, hgL, hlow q hq, zero_add, zero_add]
  rfl

end
end SHGH36
