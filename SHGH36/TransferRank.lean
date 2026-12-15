module

public import SHGH36.CollisionTop
public import SHGH36.Critical
public import SHGH36.Reindex
public import SHGH36.Submod

@[expose] public section

/-!
# The lower jet kernel and the last grade in the four-point transfer

The jet order rises by one at precisely the centres in a chosen subset
when we impose vanishing of the corresponding next Taylor components.
Permuting the centres shows that the projection kernels on a very general
tuple have dimensions depending only on the cardinality of that subset.
-/

namespace SHGH36
open Module
noncomputable section

variable {K : Type*} [Field K] {b e d m n : ℕ}

/-- Raise the first order by one at just the centres in `J`. -/
def raisedOrders (u v : ℕ) (J : Finset (Fin b)) : Fin b ⊕ Fin e → ℕ :=
  Sum.elim (fun i => if i ∈ J then u + 1 else u) (fun _ => v)

theorem raisedOrders_univ (u v : ℕ) :
    raisedOrders (b := b) (e := e) u v Finset.univ = orders (u + 1) v := by
  funext i
  cases i <;> simp [raisedOrders, orders]

/-- Identify every partial projection kernel with an ordinary system of
fat points. -/
theorem ker_inf_coordKer (P : Fin b ⊕ Fin e → Plane K) (u v d : ℕ) (J : Finset (Fin b)) :
    LinearMap.ker (jets P (orders u v) d) ⊓
      coordKer (fun i => taylorGrade (P (.inl i)) d u) J =
      LinearMap.ker (jets P (raisedOrders u v J) d) := by
  ext f
  simp only [Submodule.mem_inf, mem_system, mem_coordKer, taylorGrade_apply]
  constructor
  · rintro ⟨hf, hg⟩ (i | j)
    · by_cases hi : i ∈ J
      · rw [raisedOrders, Sum.elim_inl, ite_eq_left hi, vanishes_succ_iff_grade]
        exact ⟨hf (.inl i), hg i hi⟩
      · rw [raisedOrders, Sum.elim_inl, ite_eq_right hi]
        exact hf (.inl i)
    · exact hf (.inr j)
  · intro hf
    constructor
    · rintro (i | j)
      · have hi := hf (.inl i)
        rw [raisedOrders, Sum.elim_inl] at hi
        split at hi
        · exact (vanishes_succ_iff_grade.mp hi).1
        · exact hi
      · exact hf (.inr j)
    · intro i hi
      have hfi := hf (.inl i)
      rw [raisedOrders, Sum.elim_inl, ite_eq_left hi, vanishes_succ_iff_grade] at hfi
      exact hfi.2

theorem VeryGeneral.raised_ker_dim_eq {P : Fin b ⊕ Fin e → Plane ℂ} (hP : VeryGeneral P)
    (u v d : ℕ) (I J : Finset (Fin b)) (hc : I.card = J.card) :
    finrank ℂ (LinearMap.ker (jets P (raisedOrders u v I) d)) =
      finrank ℂ (LinearMap.ker (jets P (raisedOrders u v J) d)) := by
  let σ : {i // i ∈ I} ≃ {i // i ∈ J} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  let τ := Equiv.sumCongr σ.extendSubtype (Equiv.refl (Fin e))
  have hw : raisedOrders u v J ∘ τ = raisedOrders u v I := by
    funext i
    cases i with
    | inl i =>
      change (if σ.extendSubtype i ∈ J then u + 1 else u) = if i ∈ I then u + 1 else u
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, ite_eq_left (σ.extendSubtype_mem i hi)]
      · rw [ite_eq_right hi, ite_eq_right (σ.extendSubtype_not_mem i hi)]
    | inr j => rfl
  have hk := ker_reindex P (raisedOrders u v J) d τ
  rw [hw] at hk
  rw [← hk]
  exact hP.ker_dim_eq (hP.reindex τ τ.injective) _ _

theorem dim_order_rows (K : Type*) [Field K] (b e u v : ℕ) :
    finrank K (Rows (orders (b := b) (e := e) u v) → K) = b * length u + e * length v := by
  rw [dim_rows, Fintype.sum_sum_type]
  simp [orders]

/-- After the lower jets, independent last-grade quotients of codimension
`m` cut out exactly the predicted kernel dimension for `4*b+e` points. -/
theorem exists_grade_quotients {T : Type*} {P : Fin b ⊕ Fin e → Plane ℂ}
    (hP : VeryGeneral P)
    (hlo : Function.Surjective (jets P (orders (2*m) m) d))
    (hhi : Function.Injective (jets P (orders (2*m+1) m) d))
    (W : T → Submodule ℂ (Grade ℂ (2*m)))
    (hgen : ∀ S : Finset (Submodule ℂ (Grade ℂ (2*m))), ∃ t, ∀ A ∈ S,
      finrank ℂ ↥(A ⊓ W t) = finrank ℂ A - m) :
    ∃ t : Fin b → T, finrank ℂ ↥(LinearMap.ker (jets P (orders (2*m) m) d) ⊓
      ⨅ i, (W (t i)).comap (taylorGrade (P (.inl i)) d (2*m))) =
        sections d - (4*b+e) * length m := by
  obtain ⟨t, ht⟩ := submod_glue (LinearMap.ker (jets P (orders (2*m) m) d))
    (fun i => taylorGrade (P (.inl i)) d (2*m)) (fun _ => W) m
    (by rw [ker_inf_coordKer, raisedOrders_univ, LinearMap.ker_eq_bot.mpr hhi])
    (by
      intro I J hIJ
      rw [ker_inf_coordKer, ker_inf_coordKer]
      exact hP.raised_ker_dim_eq _ _ _ _ _ hIJ)
    (fun _ => hgen)
  refine ⟨t, ht.trans ?_⟩
  have hr := (jets P (orders (2*m) m) d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hlo, finrank_top, dim_order_rows, dim_forms] at hr
  have hlen : (4*b+e) * length m = b * length (2*m) + e * length m + b*m := by
    calc
      _ = b * (4 * length m) + e * length m := by ring
      _ = _ := by rw [← four_length]; ring
  rw [Fintype.card_fin, hlen]
  omega

/-- A section satisfying all collision conditions satisfies the lower jets
and the single surviving grade. Higher grades need not be analysed. -/
theorem mem_glued_system {P : Fin b ⊕ Fin e → Plane K} {Z : Fin b → Fin 4 → Plane K}
    {f : Forms K d} (hinj : ∀ i k, k < 2*m → Function.Injective (eqJets (Z i) k m))
    (hfixed : eqJets (P ∘ Sum.inr) d m f = 0)
    (hgrade : ∀ i k, grade K k (MvPolynomial.taylor (P (.inl i)) f.val) ∈
      topSystem (Z i) (fun _ => m) k) :
    f ∈ LinearMap.ker (jets P (orders (2*m) m) d) ⊓
      ⨅ i, (topSystem (Z i) (fun _ => m) (2*m)).comap (taylorGrade (P (.inl i)) d (2*m)) := by
  constructor
  · apply mem_system.mpr
    rintro (i | j)
    · apply vanishes_iff_grade.mpr
      intro k hk
      have hg := hgrade i k
      rw [topSystem_eq_bot_of_injective (hinj i k hk) le_rfl, Submodule.mem_bot] at hg
      exact hg
    · exact mem_system.mp (LinearMap.mem_ker.mpr hfixed) j
  · exact (Submodule.mem_iInf _).mpr fun i => hgrade i (2*m)

theorem expected_of_hilbert_le {Q : Fin n → Plane K}
    (h : Hilbert Q d m ≤ sections d - n * length m) : Expected Q d m := by
  refine le_antisymm h ?_
  have hr := (eqJets Q d m).finrank_range_add_finrank_ker
  have ht := Submodule.finrank_le (LinearMap.range (eqJets Q d m))
  rw [dim_forms] at hr
  rw [dim_eqRows] at ht
  unfold Hilbert
  omega

end
end SHGH36
