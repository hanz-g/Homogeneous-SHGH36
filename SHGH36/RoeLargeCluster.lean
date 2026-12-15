module

public import SHGH36.Binary
public import SHGH36.Collision
public import SHGH36.Existence
public import SHGH36.Four
public import SHGH36.RoeLargeNine

@[expose] public section

/-! One cluster in the presence of other marked points. Keep nine centres
on the left, with order zero at the ones still to be used. The right
summand records the homogeneous points still to be grouped. -/

namespace SHGH36.Roe
open Module Matrix
noncomputable section

variable {a s d m k : ℕ}

/-- A configuration realizing the expected ranks in every degree. -/
def Regular (a m : ℕ) : Prop := ∃ Q : Fin a → Plane ℂ, ∀ j, Expected Q j m

def mixed (s : ℕ) (w : Fin 9 → ℕ) (m : ℕ) : Fin 9 ⊕ Fin s → ℕ :=
  Sum.elim w fun _ => m

/-- Mixed-order kernel with one vacant centre filled to order `k`. -/
theorem mem_fill {P : Fin 9 ⊕ Fin s → Plane ℂ} {w : Fin 9 → ℕ} {i : Fin 9}
    (hw : w i = 0) {f : Forms ℂ d} :
    f ∈ LinearMap.ker (jets P (mixed s (Function.update w i k) m) d) ↔
      f ∈ LinearMap.ker (jets P (mixed s w m) d) ∧ Vanishes (P (.inl i)) k f.val := by
  rw [mem_system, mem_system]
  constructor
  · intro h
    constructor
    · rintro (j | j)
      · by_cases hj : j = i
        · subst j
          simp [mixed, hw, Vanishes]
        · simpa only [mixed, Sum.elim_inl, Function.update_of_ne hj] using h (.inl j)
      · exact h (.inr j)
    · simpa only [mixed, Sum.elim_inl, Function.update_self] using h (.inl i)
  · rintro ⟨h, hi⟩ (j | j)
    · by_cases hj : j = i
      · subst j
        simpa only [mixed, Sum.elim_inl, Function.update_self] using hi
      · simpa only [mixed, Sum.elim_inl, Function.update_of_ne hj] using h (.inl j)
    · exact h (.inr j)

private theorem symbol_ker (P : Fin 9 ⊕ Fin s → Plane ℂ) (w : Fin 9 → ℕ) (i : Fin 9)
    (hw : w i = 0) (m k d : ℕ) :
    LinearMap.ker (jets P (mixed s (Function.update w i k) m) d) ⊓
      LinearMap.ker (taylorGrade (P (.inl i)) d k) =
    LinearMap.ker (jets P (mixed s (Function.update w i (k + 1)) m) d) := by
  ext f
  rw [Submodule.mem_inf, mem_fill hw, mem_fill hw, LinearMap.mem_ker (f := taylorGrade _ _ _),
    taylorGrade_apply, vanishes_succ_iff_grade, and_assoc]

private theorem collision_one {R : Fin 9 ⊕ Fin (a + s) → Plane ℂ} (hR : VeryGeneral R)
    (P : Fin 9 ⊕ Fin s → Plane ℂ) (w : Fin 9 → ℕ) (i : Fin 9) (m d : ℕ)
    (Z : Fin a → Plane ℂ) :
    nullity R (mixed (a + s) w m) d ≤
      finrank ℂ (collisionSystem (jets P (mixed s w m) d) (fun _ : Unit => P (.inl i))
        (fun _ => Z) (fun _ => m)) := by
  let _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨z, _, hz⟩ := collision (jets P (mixed s w m) d)
    (fun _ : Unit => P (.inl i)) (fun _ => Z) (fun _ => m)
  let T := Sum.elim (P ∘ Sum.inl)
    (Fin.append (fun j => P (.inl i) + z • Z j) (P ∘ Sum.inr))
  refine (nullity_le hR T _ _).trans ((Submodule.finrank_mono ?_).trans hz)
  intro f hf
  have h := mem_system.mp hf
  constructor
  · apply mem_system.mpr
    rintro (j | j)
    · exact h (.inl j)
    · simpa only [T, mixed, Sum.elim_inr, Fin.append_right, Function.comp_apply]
        using h (.inr (Fin.natAdd a j))
  · apply mem_system.mpr
    intro ij
    simpa only [T, mixed, Sum.elim_inr, Fin.append_left, Function.comp_apply]
      using h (.inr (Fin.castAdd s ij.2))

/-- A homogeneous cluster of size `a` whose transition is at degree `k`
can be treated as an order-`k` point with a transverse quotient of the
symbol space. Either it cuts by the remaining number of conditions or it
forces full order `k+1`. -/
theorem cluster {R : Fin 9 ⊕ Fin (a + s) → Plane ℂ} (hR : VeryGeneral R)
    (P : Fin 9 ⊕ Fin s → Plane ℂ) (w : Fin 9 → ℕ) (i : Fin 9) (hw : w i = 0)
    (hreg : Regular a m) (hk : length k ≤ a * length m)
    (hk' : a * length m < length (k + 1)) (d : ℕ) :
    nullity R (mixed (a + s) w m) d ≤
      max (nullity P (mixed s (Function.update w i k) m) d - (a * length m - length k))
        (nullity P (mixed s (Function.update w i (k + 1)) m) d) := by
  classical
  obtain ⟨Q, hQ⟩ := hreg
  let U := LinearMap.ker (jets P (mixed s (Function.update w i k) m) d)
  let H := taylorGrade (P (.inl i)) d k
  let A := U.map H
  let W := topSystem Q (fun _ => m) k
  obtain ⟨t, ht⟩ := exists_binary_transverse W {A}
  let Z := fun j => t.val *ᵥ Q j
  let W' := topSystem Z (fun _ => m) k
  have hdim : finrank ℂ ↥(A ⊓ W') = finrank ℂ A - (k + 1 - finrank ℂ W) := by
    have hW' : W' = _ := topSystem_mulVec t Q (fun _ => m) k
    rw [hW']
    exact ht A (Finset.mem_singleton_self A)
  have hinj (j : ℕ) (hj : j < k) : Function.Injective (eqJets Z j m) :=
    jets_injective_mulVec t ((hQ j).injective
      ((show sections j ≤ length k from Nat.choose_le_choose 2 (by omega)).trans hk))
  have hle : collisionSystem (jets P (mixed s w m) d) (fun _ : Unit => P (.inl i))
      (fun _ => Z) (fun _ => m) ≤ U ⊓ W'.comap H := by
    intro f hf
    obtain ⟨hf, hg⟩ := mem_collisionSystem.mp hf
    refine ⟨(mem_fill hw).mpr ⟨LinearMap.mem_ker.mpr hf, ?_⟩, hg () k⟩
    apply vanishes_iff_grade.mpr
    intro j hj
    have hv := hg () j
    rw [topSystem_eq_bot_of_injective (hinj j hj) le_rfl, Submodule.mem_bot] at hv
    exact hv
  have hcodim : a * length m - length k ≤ k + 1 - finrank ℂ W := by
    have hW : finrank ℂ W ≤ sections k - a * length m :=
      (Submodule.finrank_map_le _ _).trans_eq (hQ k)
    have he : sections k = length k + (k + 1) := length_succ k
    rw [length_succ] at hk'
    omega
  have he := finrank_inf_comap_of_transverse U H W' _ hdim
  have hu : U ⊓ LinearMap.ker H =
      LinearMap.ker (jets P (mixed s (Function.update w i (k + 1)) m) d) :=
    symbol_ker P w i hw m k d
  rw [hu] at he
  refine (collision_one hR P w i m d Z).trans ((Submodule.finrank_mono hle).trans ?_)
  rw [he]
  exact max_le_max (Nat.sub_le_sub_left hcodim _) le_rfl

end
end SHGH36.Roe
