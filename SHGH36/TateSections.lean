module

public import SHGH36.TateGradient
public import SHGH36.TateGeneration
public import SHGH36.TateRank

@[expose] public section

/-! Normalized columns of the plane restriction system. Each of the 9e
vectors at distance e from the vertex is furnished by level 3e. At the
vertex the constant polynomial accounts for the single missing column. -/

namespace SHGH36.Tate
open MvPolynomial
noncomputable section

variable {D R h K : ℕ}

/-- The power of the chosen denominator cancels the normal scaling. -/
theorem clear_germ {Z W : Series} (hw : Z*W = 1) (i : Triangle.Col h) (f : Series) :
    Z^(3*h)*f*(W^3)^(Triangle.j i) = Z^(3*i.1.val)*f := by
  have he : 3*h = 3*i.1.val + 3*Triangle.j i := by
    unfold Triangle.j
    have := i.1.isLt
    omega
  rw [he,pow_add, ← pow_mul]
  calc
    _ = Z^(3*i.1.val)*f * (Z*W)^(3*Triangle.j i) := by rw [mul_pow]; ring
    _ = _ := by rw [hw,one_pow,mul_one]

theorem make_column (hD : 0 < D)
    (hg : ∀ r, 1 ≤ r → r ≤ 3*h → 0 < gap D R r ∧ gap D R r < D)
    (hfirst : ∀ e, 1 ≤ e → e ≤ h → first D R (3*e) = Triangle.first 4 K h e)
    (X : Fin 2 → Series) (Z W : Series) (hz : Z*W = 1)
    (h₀ : Z = germ (theta D R 1 0)) (h₁ : Z * X 0 = germ (theta D R 1 1))
    (h₂ : Z * X 1 = germ (theta D R 1 2)) (i : Triangle.Col h) :
    ∃ (Q : Fourier) (f : Forms Scal (3*i.1.val)),
      PowerSeries.constantCoeff Q = LaurentPolynomial.T (Triangle.k 4 K i:ℤ) ∧
      Z^(3*h)*aeval X f.val*(W^3)^(Triangle.j i) = germ Q := by
  have he : i.1.val ≤ h := Nat.le_of_lt_succ i.1.isLt
  rcases Nat.eq_zero_or_pos i.1.val with hi | hi
  · refine ⟨1,⟨1,(mem_restrictTotalDegree _ _ _).mpr (by simp)⟩,?_,?_⟩
    · rw [Triangle.k_vertex 4 K i hi]
      simp
    · rw [clear_germ hz,hi]
      simp
  have hx : i.2.val < 9*i.1.val := i.2.isLt.trans_eq (ite_eq_right hi.ne')
  have hy : i.2.val < 3*(3*i.1.val) := by omega
  obtain ⟨f,hf⟩ := generate hD (by omega : 0 < 3*i.1.val)
    (fun s hs ht => hg s hs (by omega)) X Z h₀ h₁ h₂ i.2.val hy
  refine ⟨theta D R (3*i.1.val) i.2.val,f,?_,?_⟩
  · rw [constantCoeff_theta (hg _ (by omega) (by omega)) hy,
      hfirst _ hi he, Triangle.k, Nat.cast_add]
  · rw [clear_germ hz, hf]

end
end SHGH36.Tate
