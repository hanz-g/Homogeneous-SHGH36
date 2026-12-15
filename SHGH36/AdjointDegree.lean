module

public import SHGH36.AdjointPair

@[expose] public section

/-!
# Global lower bounds on the rank of a relation on jets

Write `t` for the smallest degree of an equation annihilating the
functional. Pairing ranks in degrees summing to `d` add up to at most
the full rank. This bounds `t` by half the adjoint degree. Once we know
that all equations through degree `d+1-t` are multiples of a fixed
minimal one, the split `d = (t-1) + (d+1-t)` gives the required lower
bound `t * (d+3-t)`.
-/

namespace SHGH36.Adjoint
open Module MvPolynomial
noncomputable section

variable {K ι : Type*} [Field K] {P : ι → Plane K} {w : ι → ℕ} {d D s r t : ℕ}
  {f : Poly K}

def momentRank (L : Poly K →ₗ[K] K) (s D : ℕ) :=
  finrank K (LinearMap.range (moment L s D))

theorem momentRank_le (L : Poly K →ₗ[K] K) (hs : s ≤ D) :
    momentRank L s D ≤ momentRank L D D := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨Submodule.inclusion (forms_mono K hs) x, rfl⟩

namespace Obstruction

theorem rank_add_le (o : Obstruction P w d) (hD : d ≤ D) (hsr : s + r ≤ d) :
    momentRank o.L s D + momentRank o.L r D ≤ momentRank o.L D D := by
  let p := Submodule.inclusion (forms_mono K (show s ≤ D by omega))
  let q := Submodule.inclusion (forms_mono K (show r ≤ D by omega))
  apply rank_orthogonal (moment o.L D D) (moment_symm _ _) p q
  intro x y
  exact o.low (x.val*y.val) ((totalDegree_mul _ _).trans
    ((Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp x.property)
      ((mem_restrictTotalDegree _ _ _).mp y.property)).trans hsr))

theorem rank_of_lt (o : Obstruction P w d) (hs : Function.Surjective (jets P w D))
    (hmin : ∀ g, g ≠ 0 → Kills o.L g → t ≤ g.totalDegree) (hlt : s < t) :
    momentRank o.L s D = sections s := by
  have hinj : Function.Injective (moment o.L s D) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hne
    have hle := hmin x.val hne ((o.mem_ker hs).mp hx)
    exact hlt.not_ge (hle.trans ((mem_restrictTotalDegree _ _ _).mp x.property))
  rw [momentRank, LinearMap.finrank_range_of_inj hinj, dim_forms]

private theorem half_lower (s r : ℕ) (h : r < s) :
    (s+r+3)^2 ≤ 4 * (sections s + sections r) := by
  obtain ⟨u, hu⟩ : ∃ u, s = r + 1 + u := Nat.exists_eq_add_of_le h
  rw [hu]
  nlinarith only [two_sections (r+1+u), two_sections r, Nat.zero_le u, Nat.zero_le (u^2)]

/-- If the pairing has rank strictly below a quarter of the adjoint
square, its annihilator contains an equation of at most half that degree. -/
theorem half_degree (o : Obstruction P w d) (hs : Function.Surjective (jets P w D))
    (hD : d+1 ≤ D) (hmin : ∀ g, g ≠ 0 → Kills o.L g → t ≤ g.totalDegree)
    (hsmall : 4 * momentRank o.L D D < (d+3)^2) : 2*t ≤ d+3 := by
  by_contra! ht
  let s := (d+2)/2
  have h₁ := o.rank_of_lt hs hmin (show s < t by unfold s; omega)
  by_cases hd : d = 0
  · subst d
    have hle := momentRank_le o.L (show s ≤ D by unfold s; omega)
    rw [h₁, show sections s = 3 by rfl] at hle
    omega
  let r := d-s
  have hsr : s+r = d := by unfold r s; omega
  have hrs : r < s := by unfold r s; omega
  have h₂ := o.rank_of_lt hs hmin (show r < t by omega)
  have hle := o.rank_add_le (show d ≤ D by omega) hsr.le
  rw [h₁, h₂] at hle
  have hbound := half_lower _ _ hrs
  rw [hsr] at hbound
  omega

theorem rank_of_multiples (o : Obstruction P w d) (hs : Function.Surjective (jets P w D))
    (hf : f ≠ 0) (hk : Kills o.L f) (ht : f.totalDegree ≤ s)
    (hdiv : ∀ g, g.totalDegree ≤ s → Kills o.L g → f ∣ g) :
    momentRank o.L s D + sections (s - f.totalDegree) = sections s := by
  have he : LinearMap.ker (moment o.L s D) = Bezout.multiples f s := by
    refine le_antisymm ?_ (multiples_le_ker hk _ _)
    intro x hx
    exact (Bezout.mem_multiples).mpr
      (hdiv _ ((mem_restrictTotalDegree _ _ _).mp x.property) ((o.mem_ker hs).mp hx))
  have hr := (moment o.L s D).finrank_range_add_finrank_ker
  rw [he, Bezout.dim_multiples hf (Nat.add_sub_of_le ht), dim_forms] at hr
  exact hr

private theorem split_eq (ht : 0 < t) (h : 2*t ≤ d+3) :
    sections (t-1) + sections (d+1-t) = t * (d+3-t) +
      if t ≤ d+1-t then sections (d+1-t-t) else 0 := by
  split
  · obtain ⟨u, hu⟩ : ∃ u, d+1-t = t+u := Nat.exists_eq_add_of_le (by omega)
    rw [hu, Nat.add_sub_cancel_left, show d+3-t = t+u+2 by omega]
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 1+v-1 = v by omega]
    nlinarith only [two_sections v, two_sections (1+v+u), two_sections u]
  · rcases show d+3 = 2*t ∨ d+3 = 2*t+1 by omega with h₁ | h₁
    · obtain ⟨v, rfl⟩ : ∃ v, t = 2+v := Nat.exists_eq_add_of_le (by omega)
      rw [show 2+v-1 = v+1 by omega, show d+1-(2+v) = v by omega,
        show d+3-(2+v) = 2+v by omega]
      nlinarith only [two_sections (v+1), two_sections v]
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [show 1+v-1 = v by omega, show d+1-(1+v) = v by omega,
        show d+3-(1+v) = 2+v by omega]
      nlinarith only [two_sections v]

/-- The complete intersection bound needed for the adjoint argument.
The divisibility hypothesis follows by removing the common factor from
two annihilating equations and applying plane complete intersection
regularity to the resulting functional. -/
theorem rank_lower (o : Obstruction P w d) (hs : Function.Surjective (jets P w D))
    (hD : d+1 ≤ D) (hf : f ≠ 0) (hk : Kills o.L f)
    (hmin : ∀ g, g ≠ 0 → Kills o.L g → f.totalDegree ≤ g.totalDegree)
    (ht : 2*f.totalDegree ≤ d+3)
    (hdiv : ∀ g, g.totalDegree ≤ d+1-f.totalDegree → Kills o.L g → f ∣ g) :
    f.totalDegree * (d+3-f.totalDegree) ≤ momentRank o.L D D := by
  have hpos := hk.pos o.ne hf
  have h₁ := o.rank_of_lt hs hmin (show f.totalDegree - 1 < f.totalDegree by omega)
  have hr := o.rank_add_le (show d ≤ D by omega)
    (show f.totalDegree - 1 + (d+1-f.totalDegree) ≤ d by omega)
  rw [h₁] at hr
  have he := split_eq hpos ht
  split at he
  · have h₂ := o.rank_of_multiples hs hf hk (by assumption) hdiv
    omega
  · have h₂ := o.rank_of_lt hs hmin (show d+1-f.totalDegree < f.totalDegree by omega)
    omega

end Obstruction
end
end SHGH36.Adjoint
