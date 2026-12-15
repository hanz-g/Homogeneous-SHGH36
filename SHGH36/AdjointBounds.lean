module

public import SHGH36.AdjointDegree
public import SHGH36.AdjointLocal
public import SHGH36.AdjointNef
public import SHGH36.AdjointNumerical

@[expose] public section

/-!
# Local versus global rank for the adjoint pairing

At the marked points split the prescribed orders into the two vectors
`a` and `w-a`, with `a` the orders of a minimal equation truncated at
half the adjoint multiplicity. Products of the two systems vanish to order
`w`, so the spaces are orthogonal. Intersecting the resulting dimension
bound with the estimate for multiples of the equation bounds the entire
rank, without any choice of local coordinates.
-/

namespace SHGH36.Adjoint.Obstruction
open Module MvPolynomial
noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] {P : ι → Plane K}
  {w : ι → ℕ} {d r D : ℕ} {f : Poly K}

/-- The sum of local bounds controls the rank of the product pairing. -/
theorem rank_upper (o : Obstruction P w d) (hf : f ≠ 0) (hk : Kills o.L f)
    (c a : ι → ℕ) (hc : ∀ i, f.orderAt (P i) = (c i : ℕ∞))
    (ha : ∀ i, a i = min (c i) ((w i+1)/2))
    (hd : f.totalDegree + r = D) (hs : Function.Surjective (jets P (w-a-a) r)) :
    momentRank o.L D D ≤ ∑ i, a i * (w i + 1 - a i) := by
  let B := moment o.L D D
  let U := LinearMap.ker (jets P a D)
  let W := LinearMap.ker (jets P (w-a) D)
  have horth : ∀ x ∈ U, ∀ y ∈ W, B x y = 0 := by
    intro x hx y hy
    apply o.support
    intro i
    have h := (mem_system.mp hx i).mul (mem_system.mp hy i)
    have hai := ha i
    exact h.mono (by rw [Pi.sub_apply]; omega)
  have h₁ := dim_orthogonal_sup B (moment_symm _ _) U W horth
  have h₂ := adjoint_local hf w c a hc ha hd hs B.ker (multiples_le_ker hk _ _)
  have h₃ := B.finrank_range_add_finrank_ker
  rw [dim_forms] at h₁ h₃
  unfold U W at h₁
  change finrank K B.range ≤ _
  omega

/-- Under the big and nef inequalities, the local and global bounds are
incompatible for an equation dividing all sufficiently low equations. -/
theorem contradiction (o : Obstruction P w d) (hP : Function.Injective P)
    (hbig : ∑ i, ((w i : ℝ)+1)^2 < ((d:ℝ)+3)^2)
    (hnef : ∀ f : Poly K, Irreducible f → ∀ a : ι → ℕ,
      (∀ i, f.orderAt (P i) = (a i : ℕ∞)) →
      ∑ i, ((w i:ℝ)+1)*a i ≤ ((d:ℝ)+3)*f.totalDegree)
    (hf : f ≠ 0) (hk : Kills o.L f)
    (hmin : ∀ g, g ≠ 0 → Kills o.L g → f.totalDegree ≤ g.totalDegree)
    (hdiv : ∀ g, g.totalDegree ≤ d+1-f.totalDegree → Kills o.L g → f ∣ g) : False := by
  obtain ⟨c, hc⟩ := exists_actual_orders P hf
  let a (i : ι) := min (c i) ((w i + 1)/2)
  have ha (i : ι) : a i ≤ w i + 1 := by unfold a; omega
  have hvan (i : ι) : Vanishes (P i) (a i) f := by
    rw [vanishes_iff_orderAt, hc, Nat.cast_le]
    exact min_le_left _ _
  obtain ⟨r₀, hr₀⟩ := exists_surjective_jets hP (w-a-a)
  obtain ⟨D₀, hD₀⟩ := exists_surjective_jets hP w
  let r := r₀ + D₀ + d + 1
  let D := f.totalDegree + r
  have hs : Function.Surjective (jets P w D) :=
    surjective_up hD₀ (by unfold D r; omega)
  have hD : d+1 ≤ D := by unfold D r; omega
  have hu := o.rank_upper hf hk c a hc (fun _ => rfl)
    (show f.totalDegree + r = D from rfl) (surjective_up hr₀ (by unfold r; omega))
  have hbig' : ∑ i, ((w i : ℝ)+1)^2 < ((↑(d+3) : ℝ))^2 := by
    push_cast
    exact hbig
  have hsmall := (Nat.mul_le_mul_left 4 hu).trans_lt (adjoint_quarter w a (d+3) ha hbig')
  have ht := o.half_degree hs hD hmin hsmall
  have hl := o.rank_lower hs hD hf hk hmin ht hdiv
  have hnef' := adjoint_nef P w d hnef hf a hvan
  have hstrict := adjoint_strict w a (d+3) f.totalDegree (hk.pos o.ne hf) ht ha hbig' (by
    push_cast
    exact hnef')
  exact hstrict.not_ge (hl.trans hu)

end
end SHGH36.Adjoint.Obstruction
