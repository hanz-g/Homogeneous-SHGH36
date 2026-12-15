module

public import TauCeti.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Rank in a one-parameter degeneration. Project the target to each filtered
quotient and cancel the known powers of the parameter. Only finitely many
values can lose a minor which is nonzero at zero. -/

namespace SHGH36
open Module Polynomial Filter
noncomputable section

variable {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]

private theorem rank_polynomial_matrix {m n : Type*} [Finite m] [Finite n]
    (A : K → Matrix m n K)
    (hA : ∀ i j, ∃ p : K[X], ∀ z, A z i j = p.eval z) :
    ∀ᶠ z : K in cofinite, (A 0).rank ≤ (A z).rank := by
  choose P hP using hA
  have h (z : K) : A z = (Matrix.of P).map (evalRingHom z) := by
    ext i j
    exact hP i j z
  obtain ⟨r, c, hrc⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
    (le_refl (A 0).rank)
  let p := ((Matrix.of P).submatrix r c).det
  have he (z : K) : p.eval z = ((A z).submatrix r c).det := by
    rw [h z, Matrix.submatrix_map]
    exact (evalRingHom z).map_det _
  have hp : p ≠ 0 := by
    intro hp0
    rw [← he, hp0, eval_zero] at hrc
    exact hrc rfl
  filter_upwards [eventually_eval_ne_zero_cofinite hp] with z hz
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, he z ▸ hz⟩

/-- A polynomial family of linear maps from a finite-dimensional source has
kernel no larger than the special kernel for all but finitely many parameters.
The target may be infinite-dimensional. -/
theorem polynomial_limit (F : K → V →ₗ[K] W)
    (hF : ∀ (x : V) (l : W →ₗ[K] K), ∃ p : K[X], ∀ z, l (F z x) = p.eval z) :
    ∀ᶠ z : K in cofinite, finrank K (LinearMap.ker (F z)) ≤ finrank K (LinearMap.ker (F 0)) := by
  -- Project to the finite-dimensional image at zero. This preserves the special kernel.
  let R := LinearMap.range (F 0)
  obtain ⟨π, hπ⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let G (z : K) := π.comp (F z)
  have h0 : G 0 = (F 0).rangeRestrict := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hπ ((F 0).rangeRestrict x)
  let b := Module.finBasis K V
  let c := Module.finBasis K R
  have hmat := rank_polynomial_matrix (fun z => LinearMap.toMatrix b c (G z))
    (fun i j => by
      simpa only [LinearMap.toMatrix_apply, G, LinearMap.comp_apply, Basis.coord_apply]
        using hF (b j) ((c.coord i).comp π))
  filter_upwards [hmat] with z hz
  refine (Submodule.finrank_mono (LinearMap.ker_le_ker_comp (F z) π)).trans ?_
  change finrank K (LinearMap.ker (G z)) ≤ _
  rw [LinearMap.rank_toMatrix, LinearMap.rank_toMatrix] at hz
  have h1 := (G 0).finrank_range_add_finrank_ker
  have h2 := (G z).finrank_range_add_finrank_ker
  rw [← LinearMap.ker_rangeRestrict (F 0), ← h0]
  omega


/-- The same estimate for a finite sum of powers times linear maps,
with a further fixed linear condition. -/
theorem polynomial_limit_sum (E : ℕ → V →ₗ[K] W) (D : ℕ) (F : V →ₗ[K] Y) :
    ∀ᶠ z : K in cofinite,
      finrank K ↥(LinearMap.ker F ⊓
        LinearMap.ker (∑ j ∈ Finset.range (D + 1), (z ^ j) • E j)) ≤
      finrank K ↥(LinearMap.ker F ⊓ LinearMap.ker (E 0)) := by
  let G (z : K) := F.prod (∑ j ∈ Finset.range (D + 1), (z ^ j) • E j)
  have h0 : G 0 = F.prod (E 0) := by
    unfold G
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos D))]
    · simp
    · intro j _ hj
      rw [zero_pow hj, zero_smul]
  have hG (x : V) (l : Y × W →ₗ[K] K) : ∃ p : K[X], ∀ z, l (G z x) = p.eval z := by
    refine ⟨C (l (F x, 0)) + ∑ j ∈ Finset.range (D + 1), X ^ j * C (l (0, E j x)), ?_⟩
    intro z
    have hsplit : G z x = (F x, (0 : W)) +
        ∑ j ∈ Finset.range (D + 1), z ^ j • ((0 : Y), E j x) := by
      ext <;> simp [G, Prod.fst_sum, Prod.snd_sum]
    rw [hsplit]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  have h := polynomial_limit G hG
  rw [h0] at h
  filter_upwards [h] with z hz
  unfold G at hz
  rw [LinearMap.ker_prod, LinearMap.ker_prod] at hz
  exact hz

/-- If all terms of degrees below `i` vanish, the sum can be divided by `z ^ i`
polynomially. Pad the quotient with zero coefficients to keep a common bound. -/
private theorem cancel_initial_powers (u : ℕ → W) {i D : ℕ} (hi : i ≤ D)
    (hu : ∀ j, j < i → u j = 0) (z : K) :
    ∑ j ∈ Finset.range (D + 1), z ^ j • u j =
      z ^ i • ∑ j ∈ Finset.range (D + 1),
        z ^ j • (if i + j ≤ D then u (i + j) else 0) := by
  have hzero : ∑ j ∈ Finset.range i, z ^ j • u j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hu _ (Finset.mem_range.mp hj), smul_zero]
  conv_lhs =>
    arg 1
    rw [← Nat.add_sub_of_le (show i ≤ D + 1 by omega)]
  rw [Finset.sum_range_add, hzero, zero_add, Finset.smul_sum]
  have hsub : Finset.range (D + 1 - i) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.sub_le _ _)
  rw [← Finset.sum_subset hsub (f := fun j =>
      z ^ i • z ^ j • (if i + j ≤ D then u (i + j) else 0)) (by
        intro j _ hj
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), smul_zero, smul_zero])]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_left (by omega), pow_add, mul_smul]

/-- For a polynomial family `∑ z^i E_i`, take the `i`-th row block modulo
a subspace containing all earlier images. The simultaneous limiting conditions
are `E_i x ∈ S_i`. Any additional fixed linear map may be retained. -/
theorem filtered_limit (E : ℕ → V →ₗ[K] W) (S : ℕ → Submodule K W) (D : ℕ)
    (hS : ∀ i j, j < i → LinearMap.range (E j) ≤ S i)
    (F : V →ₗ[K] Y) (A : Submodule K V)
    (hA : ∀ x : V, F x = 0 → (∀ i, i ≤ D → E i x ∈ S i) → x ∈ A) :
    ∀ᶠ z : K in cofinite,
      finrank K ↥(LinearMap.ker F ⊓
        LinearMap.ker (∑ j ∈ Finset.range (D + 1), (z ^ j) • E j)) ≤ finrank K A := by
  let G (j : ℕ) : V →ₗ[K] ((i : Fin (D + 1)) → W ⧸ S i) :=
    LinearMap.pi fun i =>
      if i.val + j ≤ D then (S i).mkQ.comp (E (i.val + j)) else 0
  have h0 : LinearMap.ker F ⊓ LinearMap.ker (G 0) ≤ A := by
    intro x hx
    apply hA x (LinearMap.mem_ker.mp hx.1)
    intro i hi
    have hh := congrFun (LinearMap.mem_ker.mp hx.2) (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (D + 1))
    simpa only [G, LinearMap.pi_apply, Nat.add_zero, ite_eq_left hi, LinearMap.comp_apply,
      Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] using hh
  filter_upwards [polynomial_limit_sum G D F, eventually_cofinite_ne (0 : K)] with z hz hz0
  refine le_trans (Submodule.finrank_mono ?_) (hz.trans (Submodule.finrank_mono h0))
  refine inf_le_inf_left _ ?_
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sum_apply] at hx ⊢
  funext i
  let p := (S i).mkQ
  have hp (j : ℕ) (hj : j < i.val) : p (E j x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hS i j hj (LinearMap.mem_range_self _ _))
  have hh := congrArg p hx
  simp only [map_sum, LinearMap.smul_apply, map_smul, map_zero] at hh
  rw [cancel_initial_powers (fun j => p (E j x)) (Nat.le_of_lt_succ i.isLt) hp z] at hh
  have hh' := (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hz0)
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hh'
  simp only [LinearMap.smul_apply, Pi.smul_apply, G, LinearMap.pi_apply, p]
  split <;> rfl

/-- If nonzero solutions exist for infinitely many parameters then a single
nonzero vector satisfies all graded limiting conditions simultaneously. -/
theorem filtered_limit_nonzero (E : ℕ → V →ₗ[K] W) (S : ℕ → Submodule K W) (D : ℕ)
    (hS : ∀ i j, j < i → LinearMap.range (E j) ≤ S i)
    (hF : {z : K | ¬ Function.Injective (∑ j ∈ Finset.range (D + 1), (z ^ j) • E j : V →ₗ[K] W)}.Infinite) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, i ≤ D → E i x ∈ S i := by
  by_contra h
  have ha (x : V) (_ : (0 : V →ₗ[K] K) x = 0) (hx : ∀ i, i ≤ D → E i x ∈ S i) :
      x ∈ (⊥ : Submodule K V) := by
    rw [Submodule.mem_bot]
    exact of_not_not fun hx0 => h ⟨x, hx0, hx⟩
  have hb := filtered_limit E S D hS 0 ⊥ ha
  obtain ⟨z, hz, hc⟩ := ((frequently_cofinite_iff_infinite.mpr hF).and_eventually hb).exists
  rw [LinearMap.ker_zero, top_inf_eq, finrank_bot] at hc
  exact hz (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hc)))

/-- First-order consequence of maximal rank at zero. The linear term of a
polynomial family sends every vector in the special kernel into the special
image. This argument works in arbitrary characteristic. -/
theorem first_order_mem_range [Infinite K] (E : ℕ → V →ₗ[K] W) (D : ℕ) (hD : 1 ≤ D)
    (hr : ∀ z : K, finrank K (LinearMap.range
        (∑ j ∈ Finset.range (D + 1), z ^ j • E j)) ≤ finrank K (LinearMap.range (E 0))) :
    ∀ x ∈ LinearMap.ker (E 0), E 1 x ∈ LinearMap.range (E 0) := by
  let S : ℕ → Submodule K W
    | 0 => ⊥
    | 1 => LinearMap.range (E 0)
    | _ => ⊤
  have hS (i j : ℕ) (hj : j < i) : LinearMap.range (E j) ≤ S i := by
    match i with
    | 0 => omega
    | 1 =>
      obtain rfl : j = 0 := by omega
      exact le_rfl
    | _ + 2 => exact le_top
  let A := LinearMap.ker (E 0) ⊓ (LinearMap.range (E 0)).comap (E 1)
  have hA (x : V) (_ : (0 : V →ₗ[K] K) x = 0) (hx : ∀ i, i ≤ D → E i x ∈ S i) :
      x ∈ A := ⟨LinearMap.mem_ker.mpr (hx 0 (Nat.zero_le _)), hx 1 hD⟩
  obtain ⟨z, hz⟩ := (filtered_limit E S D hS 0 A hA).exists
  rw [LinearMap.ker_zero, top_inf_eq] at hz
  have hdim : finrank K (LinearMap.ker (E 0)) ≤ finrank K A := by
    have := (E 0).finrank_range_add_finrank_ker
    have := (∑ j ∈ Finset.range (D + 1), z ^ j • E j).finrank_range_add_finrank_ker
    have := hr z
    omega
  have he : A = LinearMap.ker (E 0) := Submodule.eq_of_le_of_finrank_le inf_le_left hdim
  intro x hx
  exact (show x ∈ A by rwa [he]).2

end
end SHGH36
