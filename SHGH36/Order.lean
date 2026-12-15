module

public import SHGH36.Jets
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

/-! Relate the jet kernel to the actual powers of point ideals. -/
namespace SHGH36
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {p : Plane K} {m : ℕ} {f : MvPolynomial (Fin 2) K}

theorem vanishes_iff_orderAt :
    Vanishes p m f ↔ (m : ℕ∞) ≤ f.orderAt p := by
  simp only [Vanishes, le_orderAt_iff, Nat.cast_lt]

/-- Translation sends a point ideal to the ideal of the variables.
The monomials in its m-th power have degree at least m. -/
theorem vanishes_iff_mem_pow :
    Vanishes p m f ↔ f ∈ vanishingIdeal K {p} ^ m := by
  let φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K := taylor p
  have he : Function.Bijective φ := by simpa [φ] using (taylorEquiv p).bijective
  have h₁ : vanishingIdeal K {p} = Ideal.comap φ (idealOfVars (Fin 2) K) := by
    ext g
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff']
    simp only [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff, forall_eq,
      ← constantCoeff_eq, φ, RingHom.coe_coe, constantCoeff_taylor,
      mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  rw [← Ideal.comap_map_of_bijective φ he (I := vanishingIdeal K {p} ^ m),
    Ideal.mem_comap, Ideal.map_pow, h₁, Ideal.map_comap_of_surjective φ he.2,
    mem_pow_idealOfVars_iff']
  rfl

theorem Vanishes.mono {k : ℕ} (h : Vanishes p m f) (hk : k ≤ m) : Vanishes p k f :=
  fun i hi => h i (hi.trans_le hk)

theorem Vanishes.le_totalDegree (h : Vanishes p m f) (hf : f ≠ 0) : m ≤ f.totalDegree := by
  exact_mod_cast (vanishes_iff_orderAt.mp h).trans (orderAt_le_totalDegree hf p)

variable {ι : Type*} {P : ι → Plane K} {w : ι → ℕ} {d : ℕ}

def fatIdeal (P : ι → Plane K) (w : ι → ℕ) : Ideal (MvPolynomial (Fin 2) K) :=
  ⨅ i, vanishingIdeal K {P i} ^ (w i)

theorem mem_system_iff_ideal {g : Forms K d} :
    g ∈ LinearMap.ker (jets P w d) ↔ g.val ∈ fatIdeal P w := by
  simp only [mem_system, fatIdeal, Ideal.mem_iInf, vanishes_iff_mem_pow]

theorem jets_injective_of_lt_order (i : ι) (h : d < w i) : Function.Injective (jets P w d) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  apply Subtype.ext
  by_contra hn
  have ha : w i ≤ g.val.totalDegree :=
    (mem_system.mp (LinearMap.mem_ker.mpr hg) i).le_totalDegree hn
  exact h.not_ge (ha.trans ((mem_restrictTotalDegree _ _ _).mp g.property))

end
end SHGH36
