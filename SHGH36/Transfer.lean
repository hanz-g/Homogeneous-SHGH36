module

public import SHGH36.Binary
public import SHGH36.Collision
public import SHGH36.Four
public import SHGH36.TransferRank

@[expose] public section

/-! Four-point transfer with arbitrary fixed residual points. -/

namespace SHGH36
open Matrix Module
noncomputable section

variable {b e d m n : ℕ}

/-- Given a family of local configurations with the required transverse
top parts, choose one configuration independently at each centre. -/
theorem exists_four_collision {T : Type*} {P : Fin b ⊕ Fin e → Plane ℂ}
    (hP : VeryGeneral P)
    (hlo : Function.Surjective (jets P (orders (2*m) m) d))
    (hhi : Function.Injective (jets P (orders (2*m+1) m) d))
    (Z : T → Fin 4 → Plane ℂ)
    (hinj : ∀ t k, k < 2*m → Function.Injective (eqJets (Z t) k m))
    (hgen : ∀ S : Finset (Submodule ℂ (Grade ℂ (2*m))), ∃ t, ∀ A ∈ S,
      finrank ℂ ↥(A ⊓ topSystem (Z t) (fun _ => m) (2*m)) = finrank ℂ A - m) :
    ∃ Q : Fin b → Fin 4 → Plane ℂ,
      finrank ℂ (collisionSystem (eqJets (P ∘ Sum.inr) d m) (P ∘ Sum.inl) Q (fun _ => m)) ≤
        sections d - (4*b+e) * length m := by
  obtain ⟨t, ht⟩ := exists_grade_quotients hP hlo hhi
    (fun t => topSystem (Z t) (fun _ => m) (2*m)) hgen
  refine ⟨Z ∘ t, (Submodule.finrank_mono ?_).trans_eq ht⟩
  intro f hf
  obtain ⟨hfixed, hgrade⟩ := mem_collisionSystem.mp hf
  exact mem_glued_system (P := P) (Z := Z ∘ t) (fun i => hinj (t i)) hfixed hgrade

/-- Moving the square gives a simultaneous family of transverse conditions
of codimension `m` in the space of binary forms of degree `2*m`. -/
theorem exists_movedGrid_transverse {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (S : Finset (Submodule K (Grade K (2*m)))) :
    ∃ t : GL (Fin 2) K, ∀ A ∈ S,
      finrank K ↥(A ⊓ topSystem (movedGrid t) (fun _ => m) (2*m)) = finrank K A - m := by
  obtain ⟨t, ht⟩ := exists_binary_transverse (topSystem (fourGrid K) (fun _ => m) (2*m)) S
  refine ⟨t, fun A hA => ?_⟩
  rw [topSystem_movedGrid, ht A hA, finrank_topSystem_fourGrid,
    show 2*m + 1 - (m+1) = m by omega]

/-- **Four-point transfer with residual points.** At the outer centres the
lower jets are onto, and raising all first-block orders once gives an
injective map. Then homogeneous interpolation has maximal rank at
`4*b + e` very general points. -/
theorem transfer (hbe : n = 4*b+e) (hm : 0 < m)
    (P : Fin b ⊕ Fin e → Plane ℂ) (hP : VeryGeneral P)
    (hlo : Function.Surjective (jets P (orders (2*m) m) d))
    (hhi : Function.Injective (jets P (orders (2*m+1) m) d))
    (Q : Fin n → Plane ℂ) (hQ : VeryGeneral Q) : Expected Q d m := by
  obtain ⟨Z, hZ⟩ := exists_four_collision hP hlo hhi movedGrid
    (fun t _ hk => injective_down (movedGrid_injective t hm) (by omega))
    (exists_movedGrid_transverse m)
  let σ : ((Fin b × Fin 4) ⊕ Fin e) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [hbe, Nat.mul_comm])
  apply expected_of_hilbert_le
  refine (hQ.hilbert_le_collision σ P Z d m).trans ?_
  rwa [hbe]

end
end SHGH36
