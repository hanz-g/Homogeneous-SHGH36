module

public import SHGH36.TriangleCol

@[expose] public section

/-!
A rational perturbation for the theta basis. All columns through level
`3*h` have nonintegral endpoints, and the columns with index divisible
by three begin at exactly the heights prescribed by the half-open triangle.
-/

namespace SHGH36.Tate

/-- First integer strictly above `R*r/D`. -/
def first (D R r : ℕ) := R*r/D + 1

/-- Distance to the first integer, measured in units of `1/D`. -/
def gap (D R r : ℕ) := D * first D R r - R*r

variable {D R r k : ℕ}

theorem first_bounds (hD : 0 < D) :
    R*r < D*first D R r ∧ D*first D R r ≤ R*r+D := by
  have h := Nat.lt_div_mul_add (a := R*r) hD
  rw [Nat.mul_comm _ D] at h
  rw [first, Nat.mul_succ]
  exact ⟨h, Nat.add_le_add_right (Nat.mul_div_le _ _) _⟩

theorem first_eq (hD : 0 < D) (hl : R*r < D*k) (hu : D*k ≤ R*r+D) :
    first D R r = k := by
  obtain ⟨h₁, h₂⟩ := first_bounds (R := R) (r := r) hD
  rcases lt_trichotomy (first D R r) k with h | h | h
  · have hh := Nat.mul_le_mul_left D (show first D R r + 1 ≤ k from h)
    rw [Nat.mul_succ] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left D (show k + 1 ≤ first D R r from h)
    rw [Nat.mul_succ] at hh
    omega

theorem gap_eq (hD : 0 < D) : D*first D R r = R*r + gap D R r := by
  exact (Nat.add_sub_of_le (first_bounds (R := R) (r := r) hD).1.le).symm

/-- The first exponents add with at most one carry. A gap sum equal to
the denominator would make the next endpoint integral. -/
theorem first_add (hD : 0 < D)
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D)
    (hs : 0 < gap D R (r+1) ∧ gap D R (r+1) < D) :
    first D R 1 + first D R r = first D R (r+1) ∧ gap D R 1 + gap D R r < D ∨
    first D R 1 + first D R r = first D R (r+1) + 1 ∧ D < gap D R 1 + gap D R r := by
  have hsum : D*(first D R 1 + first D R r) = R*(r+1) + (gap D R 1 + gap D R r) := by
    rw [Nat.mul_add, gap_eq hD, gap_eq hD]
    ring
  have hn := gap_eq (R := R) (r := r+1) hD
  have hl : first D R (r+1) ≤ first D R 1 + first D R r := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [Nat.mul_succ]
    omega
  have hu : first D R 1 + first D R r ≤ first D R (r+1) + 1 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [Nat.mul_succ, Nat.mul_succ]
    omega
  rcases (show first D R 1 + first D R r = first D R (r+1) ∨
      first D R 1 + first D R r = first D R (r+1) + 1 by omega) with he | he
  · rw [he] at hsum
    exact Or.inl ⟨he, by omega⟩
  · rw [he, Nat.mul_succ] at hsum
    exact Or.inr ⟨he, by omega⟩

/-- Replacing `B/A` by `(B*T-1)/(A*T)` moves a column `r<T` by less
than a single unit of the original denominator. -/
private lemma perturb {A B T : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hrt : r < T) (hl : B*r ≤ A*k) (hu : A*k < B*r+A) :
    first (A*T) (B*T-1) r = k ∧
    0 < gap (A*T) (B*T-1) r ∧ gap (A*T) (B*T-1) r < A*T := by
  have hT := hr.trans hrt
  have hD := Nat.mul_pos hA hT
  have he : (B*T-1)*r+r = B*r*T := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos hB hT)]
    ring
  have hl' : B*r*T ≤ A*T*k := by linarith only [Nat.mul_le_mul_right T hl]
  have hu' : A*T*k+T ≤ B*r*T + A*T := by
    linarith only [Nat.mul_le_mul_right T (show A*k+1 ≤ B*r+A from hu)]
  have h₁ : (B*T-1)*r < A*T*k := by omega
  have h₂ : A*T*k < (B*T-1)*r + A*T := by omega
  have hf := first_eq hD h₁ h₂.le
  have hg := gap_eq (R := B*T-1) (r := r) hD
  rw [hf] at hg
  exact ⟨hf, by omega, by omega⟩

/-- Parameters for all theta levels at once, including the half-open
triangle heights in the levels divisible by three. -/
theorem parameters {p q h K : ℕ} (hp : 0 < p) (hh : 0 < h) (hq : 9*p < q)
    (hK : 9*h^2*p*q ≤ K^2) :
    ∃ D R : ℕ, 0 < D ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 3*h → 0 < gap D R r ∧ gap D R r < D) ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ h → first D R (3*e) = Triangle.first p K h e) := by
  let A := 3*(p*h)
  let B := K-9*p*h
  let T := 3*h+1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := Nat.sub_pos_of_lt (Triangle.slope_pos hp hh hq hK)
  refine ⟨A*T, B*T-1, Nat.mul_pos hA (Nat.succ_pos _), ?_, ?_⟩
  · intro r hr hr'
    let k := (B*r+A-1)/A
    have hl : B*r ≤ A*k := by
      have h := Nat.lt_div_mul_add (a := B*r+A-1) hA
      rw [Nat.mul_comm _ A] at h
      unfold k
      omega
    have hu : A*k < B*r+A := by
      have h := Nat.mul_div_le (B*r+A-1) A
      unfold k
      omega
    exact (perturb hA hB hr (show r < T from Nat.lt_succ_of_le hr') hl hu).2
  · intro e he he'
    have hl : B*(3*e) ≤ A*Triangle.first p K h e := by
      unfold A B
      linarith only [Triangle.first_lower hp hh K e]
    have hu : A*Triangle.first p K h e < B*(3*e)+A := by
      unfold A B
      linarith only [Triangle.first_upper hp hh K e]
    exact (perturb hA hB (by omega : 0 < 3*e) (show 3*e < T by unfold T; omega) hl hu).1

end SHGH36.Tate
