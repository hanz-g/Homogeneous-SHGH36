module

public import SHGH36.Generic
public import TauCeti.RingTheory.MvPolynomial.Evaluation.SimplexLattice

@[expose] public section

/-! Simple points in every degree, and injectivity with sufficiently many
positive-multiplicity points, from the simplex lattice. -/

namespace SHGH36
open MvPolynomial Function
noncomputable section

def zeroPart (m : ℕ) (hm : 0 < m) : Part m := ⟨0,by simpa using hm⟩

theorem simple_part (a : Part 1) : a = zeroPart 1 (by decide) := by
  exact Subtype.ext ((Finsupp.degree_eq_zero_iff _).mp (Nat.lt_one_iff.mp a.property))

variable {n d : ℕ} {P : Fin n → Plane ℂ}

def simplex (d : ℕ) (s : Mon d) : Plane ℂ := fun i => (s.val i : ℂ)

theorem simplex_bijective (d : ℕ) :
    Bijective (fun f : Forms ℂ d => fun s : Mon d => eval (simplex d s) f.val) :=
  eval_simplex_lattice_bijective d (fun _ : Fin 2 => fun k : ℕ => (k:ℂ))
    (fun _ => Nat.cast_injective.injOn)

theorem VeryGeneral.many (hp : VeryGeneral P) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (h : sections d ≤ n) : Injective (jets P w d) := by
  let _ := Fintype.ofFinite (Mon d)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Mon d) (β := Fin n)
    (by rwa [← Nat.card_eq_fintype_card,card_mon,Fintype.card_fin])
  let Q : Fin n → Plane ℂ := extend e (simplex d) 0
  apply hp.injective (Q := Q)
  intro f g he
  apply (simplex_bijective d).1
  funext s
  have hx := congrFun he (⟨e s, zeroPart _ (hw (e s))⟩ : Rows w)
  simpa only [jets_apply, Q, zeroPart, hasseDeriv_zero, LinearMap.id_apply,
    e.injective.extend_apply] using hx

theorem VeryGeneral.few (hp : VeryGeneral P) (h : n ≤ sections d) :
    Surjective (eqJets P d 1) := by
  let _ := Fintype.ofFinite (Mon d)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Mon d)
    (by rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,card_mon])
  apply hp.surjective (Q := simplex d ∘ e)
  intro y
  let z : Fin n → ℂ := fun i => y ⟨i,zeroPart 1 (by decide)⟩
  obtain ⟨f,hf⟩ := (simplex_bijective d).2 (extend e z 0)
  refine ⟨f,?_⟩
  funext ⟨i,a⟩
  rw [simple_part a]
  simpa only [jets_apply, comp_apply, zeroPart, hasseDeriv_zero, LinearMap.id_apply,
    e.injective.extend_apply, z] using congrFun hf (e i)

theorem expected_one (hp : VeryGeneral P) (d : ℕ) : Expected P d 1 := by
  rcases le_total n (sections d) with h | h
  · exact expected_of_surjective (hp.few h)
  · exact expected_of_injective (hp.many _ (by intros; decide) h)

end
end SHGH36
