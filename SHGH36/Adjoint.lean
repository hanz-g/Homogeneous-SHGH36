module

public import SHGH36.AdjointBounds
public import SHGH36.CompleteIntersection

@[expose] public section

/-!
# Adjoint interpolation in the plane

This proves the big and nef vanishing criterion for the required jet maps
directly by polynomial algebra. A relation on the jets gives a product
pairing. A least-degree equation of its annihilator divides every other
low-degree equation by complete intersection regularity. The resulting
global lower bound on the rank contradicts the local upper bound.
-/

namespace SHGH36
open MvPolynomial
noncomputable section

variable {K ι : Type*} [Field K] [Infinite K]

namespace Adjoint.Obstruction

/-- Two low-degree equations in the annihilator have their gcd there too.
For a minimal first equation, the quotient by that gcd must be a unit. -/
theorem divides {P : ι → Plane K} {w : ι → ℕ} {d : ℕ} (o : Obstruction P w d)
    {f : Poly K} (hf : f ≠ 0) (hk : Kills o.L f)
    (hmin : ∀ g, g ≠ 0 → Kills o.L g → f.totalDegree ≤ g.totalDegree)
    (g : Poly K) (hd : g.totalDegree ≤ d+1-f.totalDegree) (hgk : Kills o.L g) : f ∣ g := by
  by_cases hg : g = 0
  · rw [hg]
    exact dvd_zero _
  have hle := hmin g hg hgk
  let _ : NormalizedGCDMonoid (Poly K) := Classical.arbitrary _
  obtain ⟨p, q, hp, hq, hu⟩ := extract_gcd f g
  let c := gcd f g
  have hcp : c*p ≠ 0 := hp ▸ hf
  have hcq : c*q ≠ 0 := hq ▸ hg
  have hc := left_ne_zero_of_mul hcp
  have hp₀ := right_ne_zero_of_mul hcp
  have hq₀ := right_ne_zero_of_mul hcq
  have hfp : f.totalDegree = c.totalDegree + p.totalDegree :=
    (congrArg totalDegree hp).trans (totalDegree_mul_of_isDomain hc hp₀)
  have hgq : g.totalDegree = c.totalDegree + q.totalDegree :=
    (congrArg totalDegree hq).trans (totalDegree_mul_of_isDomain hc hq₀)
  let M := o.L.comp (LinearMap.mulLeft K c)
  have hzero : M = 0 := by
    apply annihilator_eq_zero_of_isRelPrime hp₀ hq₀ (gcd_isUnit_iff_isRelPrime.mp hu)
    · intro x
      change o.L (c * (p*x)) = 0
      rw [← mul_assoc, show c*p = f from hp.symm]
      exact hk x
    · intro x
      change o.L (c * (q*x)) = 0
      rw [← mul_assoc, show c*q = g from hq.symm]
      exact hgk x
    · intro x hx
      exact o.low (c*x) ((totalDegree_mul _ _).trans (by omega))
  have hkill : Kills o.L c := fun x => LinearMap.congr_fun hzero x
  have hdeg := hmin c hc hkill
  have hpu := unit_of_totalDegree_zero hp₀ (by omega)
  exact (dvd_of_eq hp).trans ((mul_dvd_mul_left c hpu.dvd).trans (dvd_of_eq hq.symm))

end Adjoint.Obstruction

/-- The adjoint criterion holds over any infinite field. -/
theorem adjoint_surjective_of_infinite [Fintype ι]
    (P : ι → Plane K) (hP : Function.Injective P) (w : ι → ℕ) (d : ℕ)
    (hbig : ∑ i, ((w i : ℝ)+1)^2 < ((d:ℝ)+3)^2)
    (hnef : ∀ f : MvPolynomial (Fin 2) K, Irreducible f → ∀ a : ι → ℕ,
      (∀ i, f.orderAt (P i) = (a i : ℕ∞)) →
      ∑ i, ((w i:ℝ)+1)*a i ≤ ((d:ℝ)+3)*f.totalDegree) :
    Function.Surjective (jets P w d) := by
  by_contra hn
  obtain ⟨o⟩ := Adjoint.exists_obstruction hP hn
  obtain ⟨f, hf, hk, hmin⟩ := o.exists_minimal
  exact o.contradiction hP hbig hnef hf hk hmin (o.divides hf hk hmin)

/-- **Adjoint vanishing for plane jets.** The adjoint class has positive
square and nonnegative intersection with every irreducible curve.
Then arbitrary jets of the prescribed orders are realized in degree `d`. -/
theorem adjoint_surjective [Fintype ι] (P : ι → Plane ℂ) (hP : Function.Injective P)
    (w : ι → ℕ) (d : ℕ)
    (hbig : ∑ i, ((w i : ℝ)+1)^2 < ((d:ℝ)+3)^2)
    (hnef : ∀ f : MvPolynomial (Fin 2) ℂ, Irreducible f → ∀ a : ι → ℕ,
      (∀ i, f.orderAt (P i) = (a i : ℕ∞)) →
      ∑ i, ((w i:ℝ)+1)*a i ≤ ((d:ℝ)+3)*f.totalDegree) :
    Function.Surjective (jets P w d) := by
  let _ : Infinite ℂ := CharZero.infinite ℂ
  exact adjoint_surjective_of_infinite P hP w d hbig hnef

end
end SHGH36
