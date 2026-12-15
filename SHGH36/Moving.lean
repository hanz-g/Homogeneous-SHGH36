module

public import SHGH36.CollisionRank
public import SHGH36.Generic
public import SHGH36.Order
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Moving one point of an interpolation system

The jet map at a very general tuple has maximal rank among all tuples.
Consequently its first variation on any section belongs to the image of
the original map. Move one point in a coordinate direction that lowers
the order of the section by one. A preimage of this variation retains
every other prescribed order and loses exactly one at the moving point.
-/

namespace SHGH36

open Module MvPolynomial
noncomputable section

namespace Moving

variable {ι K : Type*} [Field K] {d : ℕ}

theorem totalDegree_hasseDeriv_le (α : Exp2) (f : MvPolynomial (Fin 2) K) :
    (hasseDeriv α f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun β hβ => ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hβ
  have h := le_totalDegree (mem_support_iff.mpr (right_ne_zero_of_mul hβ))
  change (β + α).degree ≤ _ at h
  rw [map_add] at h
  exact (Nat.le_add_right _ _).trans h

theorem hasseDeriv_comm (α β : Exp2) (f : MvPolynomial (Fin 2) K) :
    hasseDeriv α (hasseDeriv β f) = hasseDeriv β (hasseDeriv α f) := by
  have h : (α.prod fun i n => (n + β i).choose n) =
      β.prod fun i n => (n + α i).choose n := by
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.choose_symm_add, add_comm]
  rw [← LinearMap.comp_apply, hasseDeriv_comp, ← LinearMap.comp_apply (hasseDeriv β),
    hasseDeriv_comp, h, add_comm α β]

theorem pderiv_hasseDeriv (k : Fin 2) (α : Exp2) (f : MvPolynomial (Fin 2) K) :
    pderiv k (hasseDeriv α f) = hasseDeriv α (pderiv k f) := by
  have h (g : MvPolynomial (Fin 2) K) : hasseDeriv (Finsupp.single k 1) g = pderiv k g := by
    simpa using factorial_smul_hasseDeriv_single k 1 g
  rw [← h, hasseDeriv_comm, h]

/-- Coefficient of `z^n` in all jets at the moving points `P + zQ`. -/
def jetCoeff (P Q : ι → Plane K) (a : ι → ℕ) (d n : ℕ) :
    Forms K d →ₗ[K] Rows a → K :=
  LinearMap.pi fun j => (aeval (Q j.1)).toLinearMap.comp
    ((homogeneousComponent n).comp ((taylor (P j.1)).toLinearMap.comp
      ((hasseDeriv j.2.val).comp (restrictTotalDegree (Fin 2) K d).subtype)))

theorem jetCoeff_apply (P Q : ι → Plane K) (a : ι → ℕ) (n : ℕ)
    (f : Forms K d) (j : Rows a) :
    jetCoeff P Q a d n f j =
      eval (Q j.1) (homogeneousComponent n (taylor (P j.1) (hasseDeriv j.2.val f.val))) := by
  simp [jetCoeff]

theorem jetCoeff_zero (P Q : ι → Plane K) (a : ι → ℕ) (d : ℕ) :
    jetCoeff P Q a d 0 = jets P a d := by
  apply LinearMap.ext
  intro f
  funext j
  simp [jetCoeff_apply, homogeneousComponent_zero, coeff_taylor]

/-- The first variation at one moving point is the jet of the corresponding
partial derivative there and zero in all other blocks. -/
theorem jetCoeff_one [DecidableEq ι] (P : ι → Plane K) (a : ι → ℕ)
    (i : ι) (k : Fin 2) (f : Forms K d) (j : Rows a) :
    jetCoeff P (Pi.single i (Pi.single k 1)) a d 1 f j =
      if j.1 = i then (taylor (P j.1) (pderiv k f.val)).coeff j.2.val else 0 := by
  rw [jetCoeff_apply, homogeneousComponent_one_taylor, map_sum, coeff_taylor]
  split_ifs with h
  · simp [Pi.single_apply, h, smul_eval, pderiv_hasseDeriv]
  · simp [h]

theorem eval_smul_sum (q : Plane K) (z : K) (f : MvPolynomial (Fin 2) K)
    {D : ℕ} (hf : f.totalDegree ≤ D) :
    ∑ n ∈ Finset.range (D+1), z ^ n * eval q (homogeneousComponent n f) =
      eval (z • q) f := by
  have he : ∑ n ∈ Finset.range (D+1), homogeneousComponent n f = f := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hf)) (by
      intro k _ hk
      rw [Finset.mem_range] at hk
      exact homogeneousComponent_eq_zero _ _ (by omega))]
    exact sum_homogeneousComponent f
  conv_rhs => rw [← he, map_sum]
  exact Finset.sum_congr rfl fun n _ => ((homogeneousComponent_isHomogeneous n f).eval_smul z q).symm

theorem jetCoeff_sum (P Q : ι → Plane K) (a : ι → ℕ) (d : ℕ) (z : K) :
    (∑ n ∈ Finset.range (d+1+1), z ^ n • jetCoeff P Q a d n) =
      jets (fun j => z • Q j + P j) a d := by
  apply LinearMap.ext
  intro f
  funext j
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, jetCoeff_apply, jets_apply]
  rw [← eval_taylor]
  apply eval_smul_sum
  exact (totalDegree_taylor_le _ _).trans ((totalDegree_hasseDeriv_le _ _).trans
    (((mem_restrictTotalDegree _ _ _).mp f.property).trans (Nat.le_succ _)))

/-- A polynomial of positive finite order has some first derivative of
order exactly one less in characteristic zero. -/
theorem exists_pderiv [IsAddTorsionFree K] {p : Plane K} {f : MvPolynomial (Fin 2) K}
    {n : ℕ} (h : f.orderAt p = (n : ℕ∞)) (hn : 0 < n) :
    ∃ k, Vanishes p (n-1) (pderiv k f) ∧ ¬Vanishes p n (pderiv k f) := by
  have hlow : ((n-1 : ℕ) : ℕ∞) + 1 ≤ f.orderAt p := by
    rw [h, ← ENat.natCast_one, ← ENat.natCast_add, Nat.sub_add_cancel hn]
  obtain ⟨hz, hl⟩ := succ_le_orderAt_iff.mp hlow
  have hhigh : ¬∀ k, (n : ℕ∞) ≤ (pderiv k f).orderAt p := by
    intro hh
    have he := succ_le_orderAt_iff.mpr ⟨hz, hh⟩
    rw [h, ENat.add_one_le_iff (ENat.natCast_lt_top n).ne] at he
    exact lt_irrefl _ he
  obtain ⟨k,hk⟩ := not_forall.mp hhigh
  exact ⟨k, vanishes_iff_orderAt.mpr (hl k), fun hv => hk (vanishes_iff_orderAt.mp hv)⟩

end Moving

variable {ι : Type*} [Fintype ι] {P : ι → Plane ℂ}

/-- A prescribed first variation in one coordinate of one point is realized
by another polynomial of the same degree bound. -/
theorem VeryGeneral.directional_jets (hp : VeryGeneral P) (a : ι → ℕ)
    {d : ℕ} (f : Forms ℂ d) (hf : f ∈ LinearMap.ker (jets P a d)) (i : ι) (k : Fin 2) :
    ∃ g : Forms ℂ d, (∀ α : Exp2, α.degree < a i →
      (taylor (P i) g.val).coeff α = (taylor (P i) (pderiv k f.val)).coeff α) ∧
      ∀ j, j ≠ i → Vanishes (P j) (a j) g.val := by
  classical
  let Q : ι → Plane ℂ := Pi.single i (Pi.single k 1)
  let E := Moving.jetCoeff P Q a d
  have hr (z : ℂ) : finrank ℂ (LinearMap.range
      (∑ n ∈ Finset.range (d+1+1), z ^ n • E n)) ≤ finrank ℂ (LinearMap.range (E 0)) := by
    unfold E
    rw [Moving.jetCoeff_sum, Moving.jetCoeff_zero]
    exact hp.rank_ge _ _ _
  obtain ⟨g,hg⟩ := first_order_mem_range E (d+1) (Nat.succ_pos _) hr f
    (by rw [show E 0 = jets P a d from Moving.jetCoeff_zero _ _ _ _]; exact hf)
  unfold E Q at hg
  rw [Moving.jetCoeff_zero] at hg
  refine ⟨g, fun α hα => ?_, fun j hj α hα => ?_⟩
  · have he := congrFun hg (⟨i,α,hα⟩ : Rows a)
    simpa [Moving.jetCoeff_one, coeff_taylor] using he
  · have he := congrFun hg (⟨j,α,hα⟩ : Rows a)
    simpa [Moving.jetCoeff_one, hj, coeff_taylor] using he

/-- A moving-point witness for the Xu inequality. At a chosen point of
positive multiplicity, the witness loses precisely one order and is
relatively prime to the original irreducible polynomial. -/
theorem moving_witness (hp : VeryGeneral P) {f : MvPolynomial (Fin 2) ℂ}
    (hir : Irreducible f) (a : ι → ℕ) (ha : ∀ i, f.orderAt (P i) = (a i : ℕ∞))
    (i : ι) (hi : 0 < a i) :
    ∃ g : MvPolynomial (Fin 2) ℂ, g ≠ 0 ∧ IsRelPrime f g ∧ g.totalDegree ≤ f.totalDegree ∧
      Vanishes (P i) (a i - 1) g ∧ ∀ j, j ≠ i → Vanishes (P j) (a j) g := by
  obtain ⟨k,hl,hh⟩ := Moving.exists_pderiv (ha i) hi
  let F : Forms ℂ f.totalDegree := ⟨f, (mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  have hf : F ∈ LinearMap.ker (jets P a f.totalDegree) :=
    mem_system.mpr fun j => vanishes_iff_orderAt.mpr (ha j).ge
  obtain ⟨g,hg,ho⟩ := hp.directional_jets a F hf i k
  have hnot : ¬ Vanishes (P i) (a i) g.val := by
    intro h
    exact hh fun α hα => (hg α hα).symm.trans (h α hα)
  have hnd : ¬ f ∣ g.val := by
    rintro ⟨q,hq⟩
    apply hnot
    rw [vanishes_iff_orderAt, hq, orderAt_mul, ha i]
    exact le_self_add
  refine ⟨g.val, fun h => hnd (h ▸ dvd_zero _), hir.isRelPrime_iff_not_dvd.mpr hnd,
    (mem_restrictTotalDegree _ _ _).mp g.property, ?_, ho⟩
  exact fun α hα => (hg α (by omega)).trans (hl α hα)

end
end SHGH36
