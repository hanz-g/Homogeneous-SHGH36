module

public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial
public import TauCeti.RingTheory.Polynomial.HasseWronskian
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Simultaneous transversality of binary forms

We use two affine charts, one at each end of the monomial basis. The Hasse
Wronskian gives coordinates in which the low coefficients of a fixed subspace
are determined by the high coefficients. On translating and dilating a test
subspace, the resulting quotient equations have powers of the dilation
parameter as common factors. After division the equations specialize to the
first jets, so the Wronskian supplies a nonvanishing minor again. Both
nonvanishing conditions hold off finite sets of parameters.
-/

noncomputable section

namespace SHGH36

open Matrix Module Filter MvPolynomial MulOpposite
open scoped Polynomial

namespace Binary

/-- Binary forms of degree `j`. -/
abbrev Space (K : Type*) [Field K] (j : ℕ) := ↥(homogeneousSubmodule (Fin 2) K j)

variable {K : Type*} [Field K] {j d : ℕ}

/-- The polynomial in the chart `[X : 1]`. -/
def chart : Space K j →ₗ[K] K[X] :=
  (aeval ![Polynomial.X, 1]).toLinearMap.comp (homogeneousSubmodule (Fin 2) K j).subtype

/-- The polynomial in the chart `[1 : X]`. -/
def reverseChart : Space K j →ₗ[K] K[X] :=
  (aeval ![1, Polynomial.X]).toLinearMap.comp (homogeneousSubmodule (Fin 2) K j).subtype

theorem chart_coeff (p : Space K j) (i : Fin (j+1)) :
    (chart p).coeff i = (TauCeti.binaryFormMonomialBasis K j).repr p i := by
  have h : (Polynomial.lcoeff K i).comp chart =
      (TauCeti.binaryFormMonomialBasis K j).coord i := by
    apply (TauCeti.binaryFormMonomialBasis K j).ext
    intro k
    simp [chart, Polynomial.coeff_X_pow, Module.Basis.coord_apply,
      Finsupp.single_apply, Fin.ext_iff, eq_comm]
  exact LinearMap.congr_fun h p

theorem chart_injective : Function.Injective (chart (K := K) (j := j)) := by
  intro p q h
  apply (TauCeti.binaryFormMonomialBasis K j).ext_elem
  intro i
  rw [← chart_coeff, ← chart_coeff, h]

theorem reverseChart_coeff (p : Space K j) {i : ℕ} (hi : i ≤ j) :
    (reverseChart p).coeff i = (chart p).coeff (j-i) := by
  have h : (Polynomial.lcoeff K i).comp (reverseChart (j := j)) =
      (Polynomial.lcoeff K (j-i)).comp chart := by
    apply (TauCeti.binaryFormMonomialBasis K j).ext
    intro k
    simp [chart, reverseChart, Polynomial.coeff_X_pow]
    split_ifs <;> first | rfl | omega
  exact LinearMap.congr_fun h p

/-- The divided derivative at `a` of order `i` in the first chart. -/
def jet (a : K) (i : ℕ) : Space K j →ₗ[K] K :=
  (Polynomial.lcoeff K i).comp ((Polynomial.taylor a).comp chart)

theorem jet_apply (a : K) (i : ℕ) (p : Space K j) :
    jet a i p = (Polynomial.hasseDeriv i (chart p)).eval a :=
  Polynomial.taylor_coeff a (chart p) i

theorem eval_det (M : Fin d → Fin d → K[X]) (a : K) :
    (of M).det.eval a = (of fun i l => (M i l).eval a).det := by
  change Polynomial.evalRingHom a (of M).det = _
  rw [RingHom.map_det]
  congr 1

/-- The first `d` jets of independent binary forms are independent away
from finitely many points of the affine chart. -/
theorem eventually_jet_det [CharZero K] (v : Fin d → Space K j)
    (hv : LinearIndependent K v) :
    ∀ᶠ a in cofinite, (of fun i l : Fin d => jet a i (v l)).det ≠ 0 := by
  have h := Polynomial.hasseWronskian_ne_zero_of_linearIndependent
    (hv.map' chart (LinearMap.ker_eq_bot.mpr chart_injective))
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite h] with a ha
  simpa only [Polynomial.hasseWronskian_def, eval_det, Function.comp_apply, jet_apply] using ha

/-- Pullback by a matrix, with no invertibility required. -/
abbrev subst (M : Matrix (Fin 2) (Fin 2) K) : Space K j →ₗ[K] Space K j :=
  linearSubstRep (Fin 2) K j (op M)

/-- This sends the origin of the reversed chart to the point `[b : 1]`. -/
def pivot (b : K) : Matrix (Fin 2) (Fin 2) K := !![b, 1; 1, 0]

/-- Composing this matrix with `pivot b` gives the affine map `X ↦ t X + a`. -/
def changeMatrix (a b t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, t - a * b; 1, -b]

theorem changeMatrix_det (a b t : K) : (changeMatrix a b t).det = -t := by
  simp [changeMatrix, det_fin_two]
  ring

theorem changeMatrix_mul_pivot (a b t : K) :
    changeMatrix a b t * pivot b = !![t, a; 0, 1] := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [changeMatrix, pivot, Matrix.mul_apply, Fin.sum_univ_two]

theorem reverseChart_pivot (b : K) (p : Space K j) :
    reverseChart (subst (pivot b) p) = Polynomial.taylor b (chart p) := by
  simp only [reverseChart, chart, subst, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Submodule.subtype_apply, coe_linearSubstRep_apply, unop_op]
  rw [aeval_linearSubst, Polynomial.taylor_apply, Polynomial.comp_eq_aeval,
    MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp [pivot, mulVec, dotProduct, Fin.sum_univ_two, add_comm]

theorem coeff_comp_scale (p : K[X]) (t : K) (i : ℕ) :
    (p.comp (Polynomial.C t * Polynomial.X)).coeff i = t ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq,
      Polynomial.coeff_add, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← mul_assoc, ← Polynomial.C_pow,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs <;> simp_all [mul_comm]

theorem chart_scale (p : Space K j) (a t : K) :
    chart (subst !![t, a; 0, 1] p) =
      (Polynomial.taylor a (chart p)).comp (Polynomial.C t * Polynomial.X) := by
  simp only [chart, subst, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Submodule.subtype_apply, coe_linearSubstRep_apply, unop_op]
  rw [aeval_linearSubst, Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.comp_eq_aeval, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Coefficient in coordinates chosen using the point `b`. -/
def slot (b : K) (i : ℕ) : Space K j →ₗ[K] K :=
  (Polynomial.lcoeff K i).comp (chart.comp (subst (pivot b)))

theorem top_slot (b : K) (p : Space K j) {i : ℕ} (hi : i ≤ j) :
    slot b (j-i) p = jet b i p := by
  change (chart (subst (pivot b) p)).coeff (j-i) = (Polynomial.taylor b (chart p)).coeff i
  rw [← reverseChart_coeff _ hi, reverseChart_pivot]

theorem slot_changeMatrix (a b t : K) (p : Space K j) (i : ℕ) :
    slot b i (subst (changeMatrix a b t) p) = t ^ i * jet a i p := by
  have h : subst (pivot b) (subst (changeMatrix a b t) p) = subst !![t, a; 0, 1] p := by
    apply Subtype.ext
    simp only [subst, coe_linearSubstRep_apply, unop_op, ← linearSubst_mul_apply,
      changeMatrix_mul_pivot]
  change (chart (subst (pivot b) (subst (changeMatrix a b t) p))).coeff i = _
  rw [h, chart_scale, coeff_comp_scale]
  rfl

/-- If the last coordinates separate the elements of a finite-dimensional
subspace, all coordinates are linear combinations of those last ones. -/
theorem exists_coefficients {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Infinite K] (W : Submodule K E)
    (slot : K → ℕ → E →ₗ[K] K) (j : ℕ)
    (hd : ∀ v : Fin (finrank K W) → E, LinearIndependent K v →
      ∀ᶠ b in cofinite, (of fun i l : Fin (finrank K W) =>
        slot b (j-i.val) (v l)).det ≠ 0) :
    ∃ (b : K) (c : ℕ → Fin (finrank K W) → K), ∀ p ∈ W, ∀ i : ℕ,
      slot b i p = ∑ k, slot b (j-k.val) p * c i k := by
  let B := finBasis K W
  let v : Fin (finrank K W) → E := W.subtype ∘ B
  have hv : LinearIndependent K v := B.linearIndependent.map' W.subtype W.ker_subtype
  obtain ⟨b, hb⟩ := (hd v hv).exists
  let L : W →ₗ[K] Fin (finrank K W) → K :=
    LinearMap.pi fun k => (slot b (j-k.val)).comp W.subtype
  have hinj : Function.Injective L :=
    LinearMap.injective_of_linearIndependent B.span_eq
      (Matrix.linearIndependent_cols_of_det_ne_zero hb)
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let E := Pi.basisFun K (Fin (finrank K W))
  refine ⟨b, fun i k => slot b i (g (E k)).val, fun p hp i => ?_⟩
  let q : W := ⟨p,hp⟩
  have hq : g (L q) = q := LinearMap.congr_fun hg q
  have h : ∑ k, slot b (j-k.val) p • g (E k) = q := by
    have hslot (k : Fin (finrank K W)) :
        slot b (j-k.val) p = E.repr (L q) k := by
      exact (Pi.basisFun_repr K _ (L q) k).symm
    simp_rw [hslot, ← map_smul]
    rw [← map_sum, E.sum_repr, hq]
  have hc := congrArg ((slot b i).comp W.subtype) h.symm
  simpa only [LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, Submodule.subtype_apply]
    using hc

/-- In suitable coordinates, each coefficient of a form in `W` is a fixed
linear combination of its top `dim W` coefficients. -/
theorem exists_pivot [CharZero K] (W : Submodule K (Space K j)) :
    ∃ (b : K) (c : ℕ → Fin (finrank K W) → K), ∀ p ∈ W, ∀ i : ℕ,
      slot b i p = ∑ k, slot b (j-k.val) p * c i k := by
  let _ := CharZero.infinite K
  apply exists_coefficients W slot j
  intro v hv
  have hle := W.finrank_le
  rw [TauCeti.finrank_homogeneousSubmodule_fin_two] at hle
  have he (b : K) (i l : Fin (finrank K W)) :
      slot b (j-i.val) (v l) = jet b i (v l) := top_slot b (v l) (by omega)
  simp_rw [he]
  exact eventually_jet_det v hv

variable {r : ℕ}

/-- The first `d` quotient equations after dividing row `i` by `t^i`. -/
def test (c : ℕ → Fin r → K) (a t : K) : Space K j →ₗ[K] Fin d → K :=
  LinearMap.pi fun i => jet a i -
    ∑ k : Fin r, (t ^ (j-k.val-i.val) * c i k) • jet a (j-k.val)

theorem test_apply (c : ℕ → Fin r → K) (a t : K) (p : Space K j) (i : Fin d) :
    test c a t p i = jet a i p -
      ∑ k : Fin r, t ^ (j-k.val-i.val) * c i k * jet a (j-k.val) p := by
  simp [test, LinearMap.sum_apply]

theorem test_zero (c : ℕ → Fin r → K) (a : K) (p : Space K j)
    (hd : d ≤ j+1-r) (i : Fin d) :
    test c a 0 p i = jet a i p := by
  rw [test_apply, sub_eq_self]
  apply Finset.sum_eq_zero
  intro k _
  rw [zero_pow (by omega), zero_mul, zero_mul]

theorem test_vanish (c : ℕ → Fin r → K) (a b t : K) (ht : t ≠ 0)
    (p : Space K j) (hd : d ≤ j+1-r)
    (h : ∀ i : ℕ, slot b i (subst (changeMatrix a b t) p) =
      ∑ k : Fin r, slot b (j-k.val) (subst (changeMatrix a b t) p) * c i k) :
    (test (d := d) c a t) p = 0 := by
  funext i
  rw [Pi.zero_apply, test_apply, sub_eq_zero]
  apply mul_left_cancel₀ (pow_ne_zero i.val ht)
  specialize h i
  simp_rw [slot_changeMatrix] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  ring

/-- The divided minor is polynomial in the dilation parameter. Its value
at zero is the Wronskian evaluated at the chosen point. -/
theorem eventually_test [CharZero K] (c : ℕ → Fin r → K) (v : Fin d → Space K j)
    (hv : LinearIndependent K v) (hd : d ≤ j+1-r) :
    ∀ᶠ a in cofinite, ∀ᶠ t in cofinite,
      LinearIndependent K ((test (d := d) c a t) ∘ v) := by
  filter_upwards [eventually_jet_det v hv] with a ha
  let M : Fin d → Fin d → K[X] := fun i l =>
    Polynomial.C (jet a i (v l)) -
      ∑ k : Fin r, Polynomial.X ^ (j-k.val-i.val) * Polynomial.C (c i k) *
        Polynomial.C (jet a (j-k.val) (v l))
  have he (t : K) : (of M).det.eval t =
      (of fun i l : Fin d => test c a t (v l) i).det := by
    rw [eval_det]
    simp only [M, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, test_apply]
  have hn : (of M).det ≠ 0 := by
    intro h
    apply ha
    have hz := he 0
    simp only [test_zero c a _ hd, h, Polynomial.eval_zero] at hz
    exact hz.symm
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite hn] with t ht
  rw [he] at ht
  exact Matrix.linearIndependent_cols_of_det_ne_zero ht

section Dimension

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Choose the required number of columns from a basis. -/
theorem exists_columns (A : Submodule K E) (hd : d ≤ finrank K A) :
    ∃ v : Fin d → E, LinearIndependent K v ∧ ∀ i, v i ∈ A := by
  let B := finBasis K A
  refine ⟨A.subtype ∘ B ∘ Fin.castLE hd, ?_, fun i => (B (Fin.castLE hd i)).property⟩
  exact (B.linearIndependent.comp _ (Fin.castLE_injective hd)).map' A.subtype A.ker_subtype

/-- A set of independent tests vanishing whenever `f x ∈ W` gives the
desired dimension of the kernel on `A` if the number of tests matches
the smaller of the source and quotient dimensions. -/
theorem dim_inf_comap (A W : Submodule K E) (f : E →ₗ[K] E)
    (g : E →ₗ[K] Fin d → K) (v : Fin d → E)
    (hd : d = min (finrank K A) (finrank K E - finrank K W))
    (hA : ∀ i, v i ∈ A) (hg : LinearIndependent K (g ∘ v))
    (hf : W.comap f ≤ g.ker) :
    finrank K ↥(A ⊓ W.comap f) = finrank K A - (finrank K E - finrank K W) := by
  have hF := ((W.mkQ.comp f).comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq A, Submodule.map_comap_subtype] at hF
  have hF' := ((W.mkQ.comp f).comp A.subtype).range.finrank_le
  have hQ := W.finrank_quotient_add_finrank
  have hG := (g.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq A, Submodule.map_comap_subtype] at hG
  have hspan : Submodule.span K (Set.range (g ∘ v)) ≤ A.map g := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hA i, rfl⟩
  have hr := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hg, Fintype.card_fin] at hr
  have hker := Submodule.finrank_mono (inf_le_inf_left A hf)
  omega

end Dimension

/-- The same two-parameter family works for every test subspace `A`. For
each one the choices of both parameters exclude only finitely many values. -/
theorem eventually_transverse [CharZero K] (W : Submodule K (Space K j))
    (b : K) (c : ℕ → Fin (finrank K W) → K)
    (hc : ∀ p ∈ W, ∀ i : ℕ, slot b i p = ∑ k, slot b (j-k.val) p * c i k)
    (A : Submodule K (Space K j)) :
    ∀ᶠ a in cofinite, ∀ᶠ t in cofinite,
      finrank K ↥(A ⊓ W.comap (subst (changeMatrix a b t))) =
        finrank K A - (j+1 - finrank K W) := by
  let d := min (finrank K A) (j+1 - finrank K W)
  have hd : d ≤ j+1 - finrank K W := min_le_right _ _
  obtain ⟨v,hv,hA⟩ := exists_columns A (show d ≤ finrank K A from min_le_left _ _)
  filter_upwards [eventually_test c v hv hd] with a ha
  filter_upwards [ha, eventually_cofinite_ne 0] with t ht hne
  have hdim : finrank K (Space K j) = j+1 := TauCeti.finrank_homogeneousSubmodule_fin_two K j
  rw [← hdim]
  apply dim_inf_comap A W _ (test c a t) v _ hA ht
  · intro p hp
    exact test_vanish c a b t hne p hd (hc _ hp)
  · rw [hdim]

end Binary

/-- **Simultaneous binary transversality.** For any finite family `S` and
a fixed subspace `W`, a single invertible change of coordinates makes every
map `A → Bⱼ / W` obtained by substitution have maximal rank. -/
theorem exists_binary_transverse {K : Type*} [Field K] [CharZero K] {j : ℕ}
    (W : Submodule K (homogeneousSubmodule (Fin 2) K j))
    (S : Finset (Submodule K (homogeneousSubmodule (Fin 2) K j))) :
    ∃ t : GL (Fin 2) K, ∀ A ∈ S,
      finrank K ↥(A ⊓ W.comap (linearSubstRep (Fin 2) K j (op t.val))) =
        finrank K A - (j+1 - finrank K W) := by
  let _ := CharZero.infinite K
  obtain ⟨b,c,hc⟩ := Binary.exists_pivot W
  have h := (eventually_all_finset S).mpr fun A _ =>
    Binary.eventually_transverse W b c hc A
  obtain ⟨a,ha⟩ := h.exists
  obtain ⟨t,ht,hS⟩ := ((eventually_cofinite_ne (0 : K)).and
    ((eventually_all_finset S).mpr ha)).exists
  have hdet : (Binary.changeMatrix a b t).det ≠ 0 := by
    rw [Binary.changeMatrix_det]
    exact neg_ne_zero.mpr ht
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_⟩
  rw [GeneralLinearGroup.val_mkOfDetNeZero]
  exact hS

end SHGH36
