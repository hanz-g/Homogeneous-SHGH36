module

public import SHGH36.CollisionTop
public import SHGH36.CollisionRank
public import SHGH36.Generic
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

@[expose] public section

/-! Collision of plane jets at multiple centres. The vectors may differ from
centre to centre. We retain an arbitrary fixed linear map throughout. -/

namespace SHGH36
open MvPolynomial Module Filter
noncomputable section

variable {K Y ι κ ρ : Type*} [Field K] [AddCommGroup Y] [Module K Y] {d : ℕ}

/-- The limiting system. Each homogeneous Taylor component must itself be
the top part of a section vanishing to the prescribed orders at the vectors. -/
def collisionSystem (F : Forms K d →ₗ[K] Y) (P : ι → Plane K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) : Submodule K (Forms K d) :=
  LinearMap.ker F ⊓ ⨅ i, ⨅ k, (topSystem (Q i) w k).comap (taylorGrade (P i) d k)

theorem mem_collisionSystem {F : Forms K d →ₗ[K] Y} {P : ι → Plane K}
    {Q : ι → κ → Plane K} {w : κ → ℕ} {f : Forms K d} :
    f ∈ collisionSystem F P Q w ↔ F f = 0 ∧
      ∀ i k, grade K k (taylor (P i) f.val) ∈ topSystem (Q i) w k := by
  simp only [collisionSystem, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_iInf,
    Submodule.mem_comap, taylorGrade_apply]

/-- Taylor expansion commutes with diagonal changes of variables if the
expansion point is rescaled as well. -/
theorem taylor_rescale (a p : Plane K) (f : MvPolynomial (Fin 2) K) :
    taylor p (rescale a f) = rescale a (taylor (a * p) f) := by
  suffices (taylor p).comp (rescale a) = (rescale a).comp (taylor (a * p)) from
    DFunLike.congr_fun this f
  apply algHom_ext
  intro i
  simp [rescale_eq_aeval, mul_add]

theorem Vanishes.rescale {a p : Plane K} {m : ℕ} {f : MvPolynomial (Fin 2) K}
    (h : Vanishes (a * p) m f) : Vanishes p m (MvPolynomial.rescale a f) := by
  intro α ha
  rw [taylor_rescale, coeff_rescale, h α ha, mul_zero]

private theorem rescale_sum {f : MvPolynomial (Fin 2) K}
    (hf : f.totalDegree ≤ d) (z : K) :
    rescale (fun _ => z) f =
      ∑ k ∈ Finset.range (d + 1), z ^ k • homogeneousComponent k f := by
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hf, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := (homogeneousComponent_isHomogeneous k f).aeval_smul z
    (X : Fin 2 → MvPolynomial (Fin 2) K)
  rw [aeval_X_left_apply] at he
  simpa only [rescale_eq_aeval, Pi.smul_def, smul_eq_C_mul] using he

namespace Collision

/-- Jet evaluation before imposing a degree bound. -/
def evalJets (Q : κ → Plane K) (w : κ → ℕ) :
    MvPolynomial (Fin 2) K →ₗ[K] Rows w → K :=
  LinearMap.pi fun j => (aeval (Q j.1)).toLinearMap.comp (hasseDeriv j.2.val)

theorem evalJets_eq_jets (Q : κ → Plane K) (w : κ → ℕ) (p : Forms K d) :
    evalJets Q w p.val = jets Q w d p := by
  ext j
  simp [evalJets]

theorem evalJets_eq_zero {Q : κ → Plane K} {w : κ → ℕ} {f : MvPolynomial (Fin 2) K} :
    evalJets Q w f = 0 ↔ ∀ j, Vanishes (Q j) (w j) f := by
  let p : Forms K f.totalDegree := ⟨f, (mem_restrictTotalDegree _ _ _).2 le_rfl⟩
  rw [show evalJets Q w f = jets Q w _ p from evalJets_eq_jets Q w p,
    ← LinearMap.mem_ker, mem_system]

/-- The jets of polynomials of degree strictly less than `k`, including the
zero subspace for `k = 0`. -/
def lowerJets (Q : κ → Plane K) (w : κ → ℕ) (k : ℕ) : Submodule K (Rows w → K) :=
  (LinearMap.ker (topPart K k)).map (jets Q w k)

theorem mem_lowerJets {Q : κ → Plane K} {w : κ → ℕ} {k : ℕ} {y : Rows w → K} :
    y ∈ lowerJets Q w k ↔ ∃ p : MvPolynomial (Fin 2) K,
      (p = 0 ∨ p.totalDegree < k) ∧ evalJets Q w p = y := by
  rw [lowerJets, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.val, ?_, evalJets_eq_jets _ _ _⟩
    rcases eq_or_ne p.val 0 with h | h
    · exact Or.inl h
    right
    refine lt_of_le_of_ne ((mem_restrictTotalDegree _ _ _).1 p.property) ?_
    intro he
    apply homogeneousComponent_totalDegree_ne_zero p.val h
    rw [he]
    exact congrArg (fun g : Grade K k => g.val) (LinearMap.mem_ker.mp hp)
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | h
    · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, map_zero]⟩
    let q : Forms K k := ⟨p, (mem_restrictTotalDegree _ _ _).2 h.le⟩
    exact ⟨q, LinearMap.mem_ker.mpr (Subtype.ext (homogeneousComponent_eq_zero _ _ h)),
      (evalJets_eq_jets _ _ q).symm⟩

theorem mem_lowerJets_of_lt (Q : κ → Plane K) (w : κ → ℕ) {j k : ℕ}
    (hj : j < k) (f : MvPolynomial (Fin 2) K) :
    evalJets Q w (homogeneousComponent j f) ∈ lowerJets Q w k := by
  exact mem_lowerJets.mpr ⟨_, Or.inr
    ((homogeneousComponent_isHomogeneous j f).totalDegree_le.trans_lt hj), rfl⟩

theorem mem_lowerJets_iff (Q : κ → Plane K) (w : κ → ℕ) (k : ℕ)
    (f : MvPolynomial (Fin 2) K) :
    evalJets Q w (homogeneousComponent k f) ∈ lowerJets Q w k ↔
      grade K k f ∈ topSystem Q w k := by
  let g : Forms K k := ⟨homogeneousComponent k f, (mem_restrictTotalDegree _ _ _).2
    (homogeneousComponent_isHomogeneous k f).totalDegree_le⟩
  have hg : topPart K k g = grade K k f := Subtype.ext
    (homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous k f))
  rw [show evalJets Q w (homogeneousComponent k f) = jets Q w k g from evalJets_eq_jets Q w g]
  rw [lowerJets, Submodule.mem_map, topSystem, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [LinearMap.mem_ker] at hp
    refine ⟨g - p, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, he, sub_self]
    · rw [map_sub, hp, sub_zero, hg]
  · rintro ⟨p, hp, he⟩
    rw [LinearMap.mem_ker] at hp
    refine ⟨g - p, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, he, hg, sub_self]
    · rw [map_sub, hp, sub_zero]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The coefficient of `z ^ k` in the jets after rescaling the local coordinates. -/
def componentJets (L : ι → V →ₗ[K] MvPolynomial (Fin 2) K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) (k : ℕ) : V →ₗ[K] ι → Rows w → K :=
  LinearMap.pi fun i => (evalJets (Q i) w).comp ((homogeneousComponent k).comp (L i))

/-- Jet blocks at all centres coming from strictly lower degrees. -/
def lowerBlocks (Q : ι → κ → Plane K) (w : κ → ℕ) (k : ℕ) :
    Submodule K (ι → Rows w → K) :=
  Submodule.pi Set.univ fun i => lowerJets (Q i) w k

theorem mem_lowerBlocks {Q : ι → κ → Plane K} {w : κ → ℕ} {k : ℕ}
    {y : ι → Rows w → K} : y ∈ lowerBlocks Q w k ↔ ∀ i, y i ∈ lowerJets (Q i) w k := by
  simp [lowerBlocks, Submodule.mem_pi]

theorem componentJets_sum (L : ι → V →ₗ[K] MvPolynomial (Fin 2) K)
    (hL : ∀ i x, (L i x).totalDegree ≤ d)
    (Q : ι → κ → Plane K) (w : κ → ℕ) (x : V) (z : K) (i : ι) :
    (∑ j ∈ Finset.range (d + 1), z ^ j • componentJets L Q w j : V →ₗ[K] ι → Rows w → K)
        x i = evalJets (Q i) w (rescale (fun _ => z) (L i x)) := by
  rw [rescale_sum (hL i x), map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

/-- Simultaneous local collision in a fixed finite-dimensional system. The
maps `L i` give the local equations. A polynomial degree bound suffices since
only finitely many grades of the local equations can contribute. -/
theorem local_limit [FiniteDimensional K V]
    (L : ι → V →ₗ[K] MvPolynomial (Fin 2) K) (hL : ∀ i x, (L i x).totalDegree ≤ d)
    (Q : ι → κ → Plane K) (w : κ → ℕ) (F : V →ₗ[K] Y)
    (A : Submodule K V) (hA : ∀ x : V, F x = 0 →
      (∀ i k, grade K k (L i x) ∈ topSystem (Q i) w k) → x ∈ A) :
    ∀ᶠ z : K in cofinite, ∀ B : Submodule K V,
      (∀ x ∈ B, F x = 0 ∧ ∀ i j, Vanishes (z • Q i j) (w j) (L i x)) →
      finrank K B ≤ finrank K A := by
  let E := componentJets L Q w
  let S := lowerBlocks Q w
  have hS (k j : ℕ) (hj : j < k) : LinearMap.range (E j) ≤ S k := by
    rintro _ ⟨x, rfl⟩
    exact mem_lowerBlocks.mpr fun i => mem_lowerJets_of_lt _ _ hj (L i x)
  have hgrade (x : V) (hf : F x = 0) (he : ∀ k, k ≤ d → E k x ∈ S k) : x ∈ A := by
    apply hA x hf
    intro i k
    rcases le_or_gt k d with hk | hk
    · exact (mem_lowerJets_iff _ _ _ _).mp (mem_lowerBlocks.mp (he k hk) i)
    · have hz : grade K k (L i x) = 0 :=
        Subtype.ext (homogeneousComponent_eq_zero _ _ ((hL i x).trans_lt hk))
      rw [hz]
      exact Submodule.zero_mem _
  filter_upwards [filtered_limit E S d hS F A hgrade] with z hz
  intro B hB
  refine le_trans (Submodule.finrank_mono ?_) hz
  intro x hx
  obtain ⟨hf, h⟩ := hB x hx
  refine ⟨LinearMap.mem_ker.mpr hf, LinearMap.mem_ker.mpr ?_⟩
  funext i
  rw [componentJets_sum L hL, Pi.zero_apply, evalJets_eq_zero]
  intro j
  exact Vanishes.rescale (a := fun _ => z) (h i j)

end Collision

/-- Simultaneous collision at plane centres, valid for all but finitely many
parameters. No genericity of either the centres or the vectors is required. -/
theorem collision_cofinite (F : Forms K d →ₗ[K] Y) (P : ι → Plane K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) :
    ∀ᶠ z : K in cofinite, finrank K ↥(LinearMap.ker F ⊓
      LinearMap.ker (jets (fun ij : ι × κ => P ij.1 + z • Q ij.1 ij.2) (fun ij => w ij.2) d))
      ≤ finrank K (collisionSystem F P Q w) := by
  let L (i : ι) := (taylor (P i)).toLinearMap.comp (restrictTotalDegree (Fin 2) K d).subtype
  have hL (i : ι) (x : Forms K d) : (L i x).totalDegree ≤ d :=
    (totalDegree_taylor_le _ x.val).trans ((mem_restrictTotalDegree _ _ _).mp x.property)
  have h := Collision.local_limit L hL Q w F (collisionSystem F P Q w)
    (fun _ hf he => mem_collisionSystem.mpr ⟨hf, he⟩)
  filter_upwards [h] with z hz
  apply hz
  intro f hf
  refine ⟨LinearMap.mem_ker.mp hf.1, ?_⟩
  intro i j α ha
  change (taylor _ (taylor _ f.val)).coeff α = 0
  rw [taylor_taylor, add_comm]
  exact mem_system.mp hf.2 (i, j) α ha

/-- Evaluate each homogeneous Taylor component modulo jets of all strictly
lower degrees. The components above `d` vanish identically. -/
def gradedJets (P : ι → Plane K) (Q : ι → κ → Plane K) (w : κ → ℕ) (d : ℕ) :
    Forms K d →ₗ[K] ((i : ι) → (k : Fin (d + 1)) →
      (Rows w → K) ⧸ Collision.lowerJets (Q i) w k) :=
  LinearMap.pi fun i => LinearMap.pi fun k =>
    (Collision.lowerJets (Q i) w k).mkQ.comp ((Collision.evalJets (Q i) w).comp
      ((homogeneousSubmodule (Fin 2) K k).subtype.comp (taylorGrade (P i) d k)))

theorem ker_gradedJets (F : Forms K d →ₗ[K] Y) (P : ι → Plane K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) :
    LinearMap.ker (F.prod (gradedJets P Q w d)) = collisionSystem F P Q w := by
  rw [LinearMap.ker_prod]
  ext f
  rw [mem_collisionSystem, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  have h (i : ι) (k : Fin (d + 1)) : gradedJets P Q w d f i k = 0 ↔
      grade K k (taylor (P i) f.val) ∈ topSystem (Q i) w k :=
    (Submodule.Quotient.mk_eq_zero _).trans (Collision.mem_lowerJets_iff _ _ _ _)
  constructor
  · intro hg i k
    rcases le_or_gt k d with hk | hk
    · exact (h i ⟨k, Nat.lt_succ_of_le hk⟩).mp (congrFun (congrFun hg i) _)
    have ht := (totalDegree_taylor_le (P i) f.val).trans
      ((mem_restrictTotalDegree _ _ _).1 f.property)
    have hz : grade K k (taylor (P i) f.val) = 0 :=
      Subtype.ext (homogeneousComponent_eq_zero _ _ (ht.trans_lt hk))
    rw [hz]
    exact Submodule.zero_mem _
  · intro hg
    exact funext fun i => funext fun k => (h i k).mpr (hg i k)

/-- In rank form, collision bounds moving jets below by the graded map
together with the same fixed linear conditions. -/
theorem collision_rank (F : Forms K d →ₗ[K] Y) (P : ι → Plane K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) :
    ∀ᶠ z : K in cofinite,
      finrank K (LinearMap.range (F.prod (gradedJets P Q w d))) ≤
      finrank K (LinearMap.range (F.prod
        (jets (fun ij : ι × κ => P ij.1 + z • Q ij.1 ij.2) (fun ij => w ij.2) d))) := by
  filter_upwards [collision_cofinite F P Q w] with z hz
  rw [← LinearMap.ker_prod, ← ker_gradedJets] at hz
  have := (F.prod (gradedJets P Q w d)).finrank_range_add_finrank_ker
  have := (F.prod (jets (fun ij : ι × κ => P ij.1 + z • Q ij.1 ij.2)
    (fun ij => w ij.2) d)).finrank_range_add_finrank_ker
  omega

/-- A nonzero parameter realizing the collision bound. -/
theorem collision [Infinite K] (F : Forms K d →ₗ[K] Y) (P : ι → Plane K)
    (Q : ι → κ → Plane K) (w : κ → ℕ) :
    ∃ z : K, z ≠ 0 ∧ finrank K ↥(LinearMap.ker F ⊓
      LinearMap.ker (jets (fun ij : ι × κ => P ij.1 + z • Q ij.1 ij.2) (fun ij => w ij.2) d))
      ≤ finrank K (collisionSystem F P Q w) :=
  ((eventually_cofinite_ne (0 : K)).and (collision_cofinite F P Q w)).exists

/-- Any configuration gives an upper bound on the dimension for a very
general tuple. -/
theorem VeryGeneral.hilbert_le [Finite ι] {T : ι → Plane ℂ} (hT : VeryGeneral T)
    (U : ι → Plane ℂ) (d m : ℕ) : Hilbert T d m ≤ Hilbert U d m := by
  have hr := hT.rank_ge U (fun _ => m) d
  unfold jetRank at hr
  unfold Hilbert eqJets
  have := (jets T (fun _ => m) d).finrank_range_add_finrank_ker
  have := (jets U (fun _ => m) d).finrank_range_add_finrank_ker
  omega

/-- Replace each centre in the left summand by a cluster, keeping all points
in the right summand fixed. The given equivalence labels the resulting tuple. -/
theorem VeryGeneral.hilbert_le_collision {n : ℕ} {T : Fin n → Plane ℂ}
    (hT : VeryGeneral T) (e : ((ι × κ) ⊕ ρ) ≃ Fin n) (P : ι ⊕ ρ → Plane ℂ)
    (Q : ι → κ → Plane ℂ) (d m : ℕ) :
    Hilbert T d m ≤ finrank ℂ
      (collisionSystem (eqJets (P ∘ Sum.inr) d m) (P ∘ Sum.inl) Q (fun _ => m)) := by
  let _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨z, _, hz⟩ :=
    collision (eqJets (P ∘ Sum.inr) d m) (P ∘ Sum.inl) Q (fun _ => m)
  let U : ((ι × κ) ⊕ ρ) → Plane ℂ :=
    Sum.elim (fun ij => P (.inl ij.1) + z • Q ij.1 ij.2) (P ∘ Sum.inr)
  refine (hT.hilbert_le (U ∘ e.symm) d m).trans (le_trans (Submodule.finrank_mono ?_) hz)
  intro f hf
  have h (x : (ι × κ) ⊕ ρ) : Vanishes (U x) m f.val := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using mem_system.mp hf (e x)
  exact ⟨mem_system.mpr fun r => h (.inr r), mem_system.mpr fun ij => h (.inl ij)⟩

end
end SHGH36
