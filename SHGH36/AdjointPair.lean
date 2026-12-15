module

public import SHGH36.Bezout
public import SHGH36.Collision
public import SHGH36.Growth

@[expose] public section

/-!
# A pairing associated to a relation on jets

If interpolation fails in degree `d`, there is a nonzero linear functional
`L` on the polynomial ring, supported on the fat points, vanishing on all
forms of degree at most `d`. The pairing `(p,q) ↦ L(pq)` is symmetric.
We compute in a sufficiently large degree `D` so that its kernel there is
the truncation of the full annihilator ideal.
-/

namespace SHGH36.Adjoint
open Module MvPolynomial
noncomputable section

variable {K : Type*} [Field K]

section Pairing

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Dimension bound for a pair of orthogonal subspaces, allowing a
nontrivial radical. -/
theorem dim_orthogonal (B : V →ₗ[K] Dual K V) (U W : Submodule K V)
    (h : ∀ x ∈ U, ∀ y ∈ W, B x y = 0) :
    finrank K U + finrank K W ≤ finrank K V + finrank K B.ker := by
  have hle : U.map B ≤ W.dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h x hx)
  have h₁ := Submodule.finrank_mono hle
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h₃ := finrank_map_add_finrank_inf_ker U B
  have h₄ := Submodule.finrank_mono (inf_le_right : U ⊓ B.ker ≤ B.ker)
  omega

theorem dim_orthogonal_sup (B : V →ₗ[K] Dual K V) (hs : ∀ x y, B x y = B y x)
    (U W : Submodule K V) (h : ∀ x ∈ U, ∀ y ∈ W, B x y = 0) :
    finrank K ↥(B.ker ⊔ U) + finrank K ↥(B.ker ⊔ W) ≤ finrank K V + finrank K B.ker := by
  apply dim_orthogonal B
  intro x hx y hy
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add B, LinearMap.mem_ker.mp hx₁, zero_add, map_add, h x₂ hx₂ y₂ hy₂, add_zero,
    hs, LinearMap.mem_ker.mp hy₁]
  rfl

private theorem dim_sup_ker (B : V →ₗ[K] Dual K V) (U : Submodule K V) :
    finrank K ↥(B.ker ⊔ U) = finrank K B.ker + finrank K (U.map B) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq B.ker U
  rw [inf_comm] at h₁
  have h₂ := finrank_map_add_finrank_inf_ker U B
  omega

/-- The ranks seen from any two mutually orthogonal families add up to
at most the rank of the whole pairing. -/
theorem rank_orthogonal {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (B : V →ₗ[K] Dual K V) (hs : ∀ x y, B x y = B y x)
    (p : X →ₗ[K] V) (q : Y →ₗ[K] V) (h : ∀ x y, B (p x) (q y) = 0) :
    finrank K (LinearMap.range (B.comp p)) + finrank K (LinearMap.range (B.comp q)) ≤
      finrank K B.range := by
  have he := dim_orthogonal_sup B hs p.range q.range (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact h x y)
  rw [dim_sup_ker, dim_sup_ker, ← LinearMap.range_comp, ← LinearMap.range_comp] at he
  have := B.finrank_range_add_finrank_ker
  omega

end Pairing

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {ι : Type*} {P : ι → Plane K} {w : ι → ℕ} {d D s r : ℕ}
    {L : Poly K →ₗ[K] K} {f g : Poly K}

/-- A relation on the rows of the interpolation matrix, pulled back along
the map taking arbitrary polynomials to their prescribed jets. -/
structure Obstruction (P : ι → Plane K) (w : ι → ℕ) (d : ℕ) where
  L : Poly K →ₗ[K] K
  ne : L ≠ 0
  low : ∀ f, f.totalDegree ≤ d → L f = 0
  support : ∀ f, (∀ i, Vanishes (P i) (w i) f) → L f = 0

theorem exists_obstruction [Finite ι] (hP : Function.Injective P)
    (hn : ¬ Function.Surjective (jets P w d)) : Nonempty (Obstruction P w d) := by
  obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range (jets P w d))
    (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hn))
  refine ⟨l.comp (Collision.evalJets P w), ?_, ?_, ?_⟩
  · intro he
    apply hl
    obtain ⟨D, hD⟩ := exists_surjective_jets hP w
    apply LinearMap.ext
    intro y
    obtain ⟨p, rfl⟩ := hD y
    rw [← Collision.evalJets_eq_jets]
    exact LinearMap.congr_fun he p.val
  · intro f hf
    let x : Forms K d := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hf⟩
    exact LinearMap.mem_ker.mp (hker ⟨x, (Collision.evalJets_eq_jets P w x).symm⟩)
  · intro f hf
    rw [LinearMap.comp_apply, Collision.evalJets_eq_zero.mpr hf, map_zero]

/-- Membership in the annihilator ideal of a functional. -/
def Kills (L : Poly K →ₗ[K] K) (f : Poly K) : Prop := ∀ q, L (f*q) = 0

theorem Kills.of_dvd (h : Kills L f) (hfg : f ∣ g) : Kills L g := by
  obtain ⟨p, rfl⟩ := hfg
  intro q
  rw [mul_assoc]
  exact h _

theorem unit_of_totalDegree_zero (hf : f ≠ 0) (hd : f.totalDegree = 0) : IsUnit f := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd] at hf ⊢
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hf))

theorem Kills.pos (h : Kills L f) (hL : L ≠ 0) (hf : f ≠ 0) : 0 < f.totalDegree := by
  by_contra! hz
  have hu := unit_of_totalDegree_zero hf (Nat.eq_zero_of_le_zero hz)
  apply hL
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (hu.dvd : f ∣ x)
  exact h y

theorem Obstruction.kills (o : Obstruction P w d) (h : ∀ i, Vanishes (P i) (w i) f) :
    Kills o.L f := by
  intro q
  apply o.support
  intro i
  rw [vanishes_iff_mem_pow]
  exact Ideal.mul_mem_right q _ (vanishes_iff_mem_pow.mp (h i))

/-- A least-degree equation for the annihilator scheme. -/
theorem Obstruction.exists_minimal [Fintype ι] (o : Obstruction P w d) :
    ∃ f, f ≠ 0 ∧ Kills o.L f ∧
      ∀ g, g ≠ 0 → Kills o.L g → f.totalDegree ≤ g.totalDegree := by
  classical
  let n := ∑ i, length (w i)
  have hn : ¬ Function.Injective (jets P w n) := by
    intro h
    have hle := (jets P w n).finrank_le_finrank_of_injective h
    rw [dim_rows, dim_forms] at hle
    change sections n ≤ n at hle
    nlinarith [two_sections n]
  obtain ⟨p, hp, hv⟩ := not_inj_iff.mp hn
  have hex : ∃ s, ∃ f : Poly K, f ≠ 0 ∧ Kills o.L f ∧ f.totalDegree = s :=
    ⟨_, p.val, fun he => hp (Subtype.ext he), o.kills hv, rfl⟩
  obtain ⟨f, hf, hkill, he⟩ := Nat.find_spec hex
  refine ⟨f, hf, hkill, fun g hg hk => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨g, hg, hk, rfl⟩

/-- The pairing induced by `L`, with the two input degrees kept separate. -/
def moment (L : Poly K →ₗ[K] K) (s D : ℕ) : Forms K s →ₗ[K] Dual K (Forms K D) :=
  ((LinearMap.mul K (Poly K)).compr₂ L).compl₁₂
    (restrictTotalDegree (Fin 2) K s).subtype (restrictTotalDegree (Fin 2) K D).subtype

@[simp] theorem moment_apply (L : Poly K →ₗ[K] K) (x : Forms K s) (y : Forms K D) :
    moment L s D x y = L (x.val*y.val) := rfl

theorem moment_symm (L : Poly K →ₗ[K] K) (D : ℕ) (x y : Forms K D) :
    moment L D D x y = moment L D D y x := by rw [moment_apply, moment_apply, mul_comm]

theorem multiples_le_ker (h : Kills L f) (s D : ℕ) :
    Bezout.multiples f s ≤ LinearMap.ker (moment L s D) := by
  intro x hx
  exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => h.of_dvd (Bezout.mem_multiples.mp hx) y.val)

/-- Once the second input realizes all jet values, vanishing of the
pairing is equivalent to annihilating the full functional. -/
theorem Obstruction.mem_ker (o : Obstruction P w d) (hs : Function.Surjective (jets P w D))
    {x : Forms K s} : x ∈ LinearMap.ker (moment o.L s D) ↔ Kills o.L x.val := by
  constructor
  · intro hx y
    obtain ⟨z, hz⟩ := hs (Collision.evalJets P w y)
    have hy : ∀ i, Vanishes (P i) (w i) (y-z.val) := by
      rw [← Collision.evalJets_eq_zero, map_sub, Collision.evalJets_eq_jets, hz, sub_self]
    have h₁ := o.kills hy x.val
    have h₂ : o.L (x.val*z.val) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z
    rw [mul_comm, mul_sub, map_sub, h₂, sub_zero] at h₁
    exact h₁
  · intro hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hx y.val)

end
end SHGH36.Adjoint
