module

public import SHGH36.Adjoint
public import SHGH36.Rays
public import SHGH36.Existence
public import SHGH36.Transfer
public import SHGH36.Simple

@[expose] public section

/-! Passage from the two plane intersection tests to homogeneous interpolation
at all degrees. The interface here concerns only outer systems. -/

namespace SHGH36
open MvPolynomial
noncomputable section

variable {n b e m d r : ℕ}

theorem expected_of_good (hv : PlaneValuations)
    (hn : 36 ≤ n) (hm : 0 < m) (hbe : n = 4*b+e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hg : Outer.Good b e m d) (hd : (d:ℝ)*(d+1) ≤ (n:ℝ)*m*(m+1))
    (Q : Fin n → Plane ℂ) (hq : VeryGeneral Q) : Expected Q d m := by
  subst n
  obtain ⟨P,hp⟩ := exists_veryGeneral (Fin b ⊕ Fin e)
  have hlo := adjoint_surjective P hp.distinct (orders (2*m) m) d (adjoint_square hg)
    (adjoint_intersection hv hn he hp hg)
  exact transfer rfl hm P hp hlo (upper_injective hv hn he hp hd) Q hq

theorem large_order_of_valuations (hv : PlaneValuations)
    (hn : 36 ≤ n) (hlarge : n < 4*m^2)
    (Q : Fin n → Plane ℂ) (hq : VeryGeneral Q) (d : ℕ) : Expected Q d m := by
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hlarge
    simp at hlarge
  obtain ⟨b,e,hbe,_,_,he⟩ := Outer.decompose hn
  obtain ⟨r,hr⟩ := exists_critical (n := n) (by omega) hm
  obtain ⟨hu,hl⟩ := Outer.critical_good hn hm hlarge hbe he hr
  have hh := expected_of_good hv hn hm hbe he hu (hr.window (Or.inr rfl)).1 Q hq
  apply of_critical hr _ hh
  rcases hl with hl | hl
  · exact expected_of_good hv hn hm hbe he hl (hr.window (Or.inl rfl)).1 Q hq
  · exact expected_of_injective (lower_of_small_upper hh hl)

theorem reduction (hv : PlaneValuations)
    (hn : 36 ≤ n) (hsmall : ∀ m, 2 ≤ m → 4*m^2 ≤ n →
      ∀ Q : Fin n → Plane ℂ, VeryGeneral Q → ∀ d, Expected Q d m) :
    HomogeneousSHGH n := by
  intro Q hq d m
  rcases le_or_gt (4*m^2) n with hm | hm
  · match m with
    | 0 => exact expected_zero Q d
    | 1 => exact expected_one hq d
    | m+2 => exact hsmall _ (by omega) hm Q hq d
  · exact large_order_of_valuations hv hn hm Q hq d

end
end SHGH36
