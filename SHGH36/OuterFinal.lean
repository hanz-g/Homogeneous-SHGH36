module

public import SHGH36.OuterBox
public import SHGH36.OuterXuNef
public import SHGH36.Ten

@[expose] public section

/-!
The numerical input to lower-jet surjectivity. The two critical degrees are
handled together because in the small-kernel case the upper result alone
implies injectivity at the lower degree.
-/

namespace SHGH36.Outer

open scoped Real

/-- Positive square of the adjoint and its intersection bound against all
positive-degree curves satisfying the volume and moving-point tests. -/
def Good (b e m d : ℕ) : Prop :=
  (b:ℝ)*(2*(m:ℝ)+1)^2 + e*((m:ℝ)+1)^2 < ((d:ℝ)+3)^2 ∧
  ∀ (l : ℕ), 0 < l → ∀ (a : Fin b → ℕ) (c : Fin e → ℕ),
    2*(total a:ℝ)+total c ≤ √((4*b+e:ℕ):ℝ)*l →
    (e ≠ 0 → 2*(total a:ℝ)+total c < √((4*b+e:ℕ):ℝ)*l) →
    (total a:ℝ)+total c ≤ √((b+e:ℕ):ℝ)*l →
    Xu l a c →
    (2*(m:ℝ)+1)*total a + (m+1)*total c ≤ ((d:ℝ)+3)*l

variable {n b e m d r : ℕ}

lemma good_of_residual (hb : 0 < b) (he : 0 < e) (hm : 0 < m)
    (hbe : n = 4*b+e) (hres : (m:ℝ)*√(n:ℝ) + √((b+e:ℕ):ℝ) ≤ (d:ℝ)+3) :
    Good b e m d := by
  subst n
  refine ⟨big_of_residual hb he hm rfl hres, ?_⟩
  intro l _ a c hs _ hu _
  exact nef_of_residual hres a c hs hu

lemma good_of_three (hn : 36 ≤ n) (hx : √(n:ℝ) < 2*m) (hbe : n = 4*b+e)
    (hthree : 3*(e:ℝ) ≤ √(n:ℝ)) (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) :
    Good b e m d := by
  subst n
  refine ⟨big_of_three hn hx rfl hthree hd, ?_⟩
  intro l _ a c hs _ hu _
  exact nef_of_three hn hx rfl hthree hd a c hs hu

lemma good_large (hn : 36 ≤ n) (hm : 43 ≤ m) (hx : √(n:ℝ) < 2*m)
    (hbe : n = 4*b+e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hd : (n:ℝ)*m*(m+1) < ((d:ℝ)+2)*(d+3)) : Good b e m d := by
  subst n
  refine ⟨big hn hm hx rfl he hd, ?_⟩
  intro l hl a c hs hs' hu hX
  exact nef_of_xu hn hm hx rfl he hd hl a c hs hs' hu hX

/-- Reduction of all the required numerical tests to the ten entries in
the finite exception list. -/
theorem critical_good_of_ten (hTen : ∀ b m r : ℕ, Ten b m (r+3) → Good b 5 m r)
    (hn : 36 ≤ n) (hm : 0 < m) (hmn : n < 4*m^2) (hbe : n = 4*b+e)
    (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5) (hr : Critical n m r) :
    Good b e m (r+1) ∧ (Good b e m r ∨ sections (r+1) ≤ n*length m + 2) := by
  have hx : √(n:ℝ) < 2*m := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    linarith only [show (n:ℝ) < 4*(m:ℝ)^2 by exact_mod_cast hmn]
  by_cases h : 3*(e:ℝ) ≤ √(n:ℝ) ∨ 43 ≤ m
  · have both (d : ℕ) (hd : d = r ∨ d = r+1) : Good b e m d := by
      have hw := (hr.window hd).2
      rcases h with hthree | hlarge
      · exact good_of_three hn hx hbe hthree hw
      · exact good_large hn hlarge hx hbe he hw
    exact ⟨both _ (Or.inr rfl), Or.inl (both _ (Or.inl rfl))⟩
  obtain ⟨hx₁, hm'⟩ := not_or.mp h
  have he' : 0 < e := by
    by_contra! h₀
    have hz : e = 0 := by omega
    simp only [hz, Nat.cast_zero, mul_zero] at hx₁
    exact hx₁ (Real.sqrt_nonneg _)
  have hn' : n < 225 := by
    have h₁ : √(n:ℝ) < 15 := by
      linarith only [hx₁, show (e:ℝ) ≤ 5 by exact_mod_cast (show e ≤ 5 by omega)]
    have h₂ : (n:ℝ) < 225 := by linarith only [Real.lt_sq_of_sqrt_lt h₁]
    exact_mod_cast h₂
  have hb : 0 < b := by omega
  obtain ⟨hu, hlo⟩ := box hn hn' hm (by omega) hmn hbe (by omega) hr
  refine ⟨good_of_residual hb he' hm hbe hu, ?_⟩
  rcases hlo with hres | hsmall | ⟨rfl, ht⟩
  · exact Or.inl (good_of_residual hb he' hm hbe hres)
  · exact Or.inr hsmall
  · exact Or.inl (hTen b m r ht)

/-- The ten low-order residual adjoints pass both numerical tests. -/
lemma good_of_ten (ht : Ten b m (r+3)) : Good b 5 m r := by
  constructor
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using TenCheck.big ht
  · intro l hl a c _ hs' _ hX
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      TenCheck.nef ht hl a c (hs' (by decide)) hX

/-- For the upper critical degree the adjoint always passes both tests.
At the lower degree the only alternative has upper kernel dimension at
most two once the upper jet map is surjective. -/
theorem critical_good (hn : 36 ≤ n) (hm : 0 < m) (hmn : n < 4*m^2)
    (hbe : n = 4*b+e) (he : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 5)
    (hr : Critical n m r) :
    Good b e m (r+1) ∧ (Good b e m r ∨ sections (r+1) ≤ n*length m + 2) :=
  critical_good_of_ten (fun _ _ _ => good_of_ten) hn hm hmn hbe he hr

end SHGH36.Outer
