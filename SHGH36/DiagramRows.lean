module

public import SHGH36.DiagramCut

@[expose] public section

/-! Axis-parallel strips of a monomial diagram. A direction chooses the
primary coordinate and the order in each coordinate. On each finite
diagram the resulting lexicographic order is given by integral weights. -/

namespace SHGH36.Diagram
open MvPolynomial
noncomputable section

structure Dir where
  swap : Bool
  revX : Bool
  revY : Bool
deriving DecidableEq

def Dir.i (d : Dir) : Fin 2 := if d.swap then 1 else 0
def Dir.j (d : Dir) : Fin 2 := if d.swap then 0 else 1

theorem Dir.expext (d : Dir) {α β : Exp2} (hi : α d.i = β d.i) (hj : α d.j = β d.j) :
    α = β := by
  apply Finsupp.ext
  rw [Fin.forall_fin_two]
  cases e : d.swap <;> simp [Dir.i, Dir.j, e] at hi hj <;> exact ⟨by assumption, by assumption⟩

def Prior (rev : Bool) (x y : ℕ) : Prop := if rev then y < x else x < y

def NoLater (rev : Bool) (x y : ℕ) : Prop := if rev then y ≤ x else x ≤ y

def Dir.Before (d : Dir) (β α : Exp2) : Prop :=
  Prior d.revX (β d.i) (α d.i) ∨
    (β d.i = α d.i ∧ NoLater d.revY (β d.j) (α d.j))

private def signed (rev : Bool) (x : ℕ) : ℤ := if rev then -(x : ℤ) else x

private def Dir.weights (d : Dir) (M : ℕ) : Plane ℤ :=
  let a := signed d.revX (M+1)
  let b := signed d.revY 1
  if d.swap then ![b,a] else ![a,b]

private theorem Dir.weight_eq (d : Dir) (M : ℕ) (α : Exp2) :
    Finsupp.weight (d.weights M) α =
      ((M : ℤ) + 1) * signed d.revX (α d.i) + signed d.revY (α d.j) := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two, nsmul_eq_mul, nsmul_eq_mul]
  cases h : d.swap <;> cases hx : d.revX <;> cases hy : d.revY <;>
    simp [Dir.i, Dir.j, Dir.weights, h, signed, hx, hy] <;> ring

theorem Dir.exists_weight (d : Dir) {D : Set Exp2} {N : ℕ} (hD : Small N D) :
    ∃ w : Plane ℤ, ∀ α ∈ D, ∀ β ∈ D,
      Finsupp.weight w β ≤ Finsupp.weight w α → d.Before β α := by
  obtain ⟨s,hs,_⟩ := hD
  let M := s.sup (fun α => α d.j)
  have hM (α : Exp2) (hα : α ∈ D) : α d.j ≤ M :=
    Finset.le_sup (f := fun β => β d.j) (hs hα)
  refine ⟨d.weights M, fun α hα β hβ h => ?_⟩
  rw [Dir.weight_eq, Dir.weight_eq] at h
  have hy : signed d.revY (α d.j) ≤ signed d.revY (β d.j) + M := by
    have := hM α hα
    have := hM β hβ
    unfold signed
    split <;> omega
  have hx : signed d.revX (β d.i) ≤ signed d.revX (α d.i) := by
    by_contra! hlt
    have hmul := mul_le_mul_of_nonneg_left (show signed d.revX (α d.i) + 1 ≤
      signed d.revX (β d.i) by omega) (by omega : (0 : ℤ) ≤ (M : ℤ) + 1)
    rw [mul_add, mul_one] at hmul
    omega
  rcases lt_or_eq_of_le hx with hx | hx
  · left
    unfold signed at hx
    unfold Prior
    split at hx <;> split <;> first | omega | contradiction
  · right
    rw [hx] at h
    have hh := le_of_add_le_add_left h
    constructor
    · unfold signed at hx
      split at hx <;> omega
    · unfold signed at hh
      unfold NoLater
      split at hh <;> split <;> first | omega | contradiction

/-- A row with fixed primary coordinate x, secondary coordinates
lo through lo+len−1, and a budget k. Remove at most k cells at the
end chosen by the direction. Zero means an untouched row. -/
structure Band where
  x : ℕ
  lo : ℕ
  len : ℕ
  k : ℕ
deriving DecidableEq

def Band.Holds (r : Band) (d : Dir) (o : Plane ℕ) (α : Exp2) : Prop :=
  α d.i = o d.i + r.x ∧ o d.j + r.lo ≤ α d.j ∧ α d.j < o d.j + r.lo + r.len

def Band.rest (d : Dir) (r : Band) : Band :=
  ⟨r.x, if d.revY then r.lo else r.lo + r.k, r.len - r.k, 0⟩

def cells (d : Dir) (o : Plane ℕ) (rs : List Band) : Set Exp2 :=
  {α | ∃ r ∈ rs, r.Holds d o α}

def size (rs : List Band) := (rs.map Band.len).sum

variable {d : Dir} {o : Plane ℕ} {r q : Band} {rs : List Band} {α β : Exp2}

theorem small_band (d : Dir) (o : Plane ℕ) (r : Band) :
    Small r.len {α | r.Holds d o α} := by
  let f (y : ℕ) : Exp2 :=
    Finsupp.single d.i (o d.i + r.x) + Finsupp.single d.j y
  let l := o d.j + r.lo
  refine ⟨(Finset.Ico l (l + r.len)).image f, ?_, Finset.card_image_le.trans ?_⟩
  · rintro α ⟨hx,hl,hu⟩
    refine Finset.mem_image.mpr ⟨α d.j, Finset.mem_Ico.mpr ⟨hl,hu⟩, ?_⟩
    have hij : d.i ≠ d.j := by cases e : d.swap <;> simp [Dir.i, Dir.j, e]
    apply d.expext <;> simp [f, hij, hij.symm, hx]
  · simp

theorem small_cells (d : Dir) (o : Plane ℕ) (rs : List Band) :
    Small (size rs) (cells d o rs) := by
  induction rs with
  | nil => exact ⟨∅, by simp [cells], le_rfl⟩
  | cons r rs ih =>
    obtain ⟨t,ht,ht'⟩ := ih
    obtain ⟨s,hs,hs'⟩ := small_band d o r
    refine ⟨s ∪ t, ?_, (Finset.card_union_le _ _).trans (by
      simpa [size] using Nat.add_le_add hs' ht')⟩
    rintro α ⟨q,hq,ha⟩
    apply Finset.mem_union.mpr
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (hs ha)
    · exact .inr (ht ⟨q,hq,ha⟩)

def Band.start (r : Band) (d : Dir) (o : Plane ℕ) :=
  o d.j + r.lo + if d.revY then r.len - r.k else 0

def Band.window (r : Band) (d : Dir) (o : Plane ℕ) :=
  Finset.Ico (r.start d o) (r.start d o + r.k)

theorem Band.k_pos (ha : r.Holds d o α) (hr : ¬ (r.rest d).Holds d o α) : 0 < r.k := by
  by_contra! hz
  exact hr (by simpa [Band.Holds, Band.rest, Nat.eq_zero_of_le_zero hz] using ha)

theorem Band.mem_window (ha : r.Holds d o α) (hr : ¬ (r.rest d).Holds d o α) :
    α d.j ∈ r.window d o := by
  rw [Band.window, Finset.mem_Ico]
  unfold Band.Holds at ha hr
  unfold Band.rest at hr
  unfold Band.start
  cases e : d.revY <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

theorem Band.before_window (ha : r.Holds d o α) (hr : ¬ (r.rest d).Holds d o α)
    (hb : r.Holds d o β) (h : NoLater d.revY (β d.j) (α d.j)) :
    β d.j ∈ r.window d o := by
  have hm := Band.mem_window ha hr
  rw [Band.window, Finset.mem_Ico] at hm ⊢
  unfold Band.Holds at hb
  unfold NoLater at h
  unfold Band.start at hm ⊢
  cases e : d.revY <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at hm h ⊢ <;> omega

theorem Band.whole_window (ha : r.Holds d o α) (h : r.len ≤ r.k) :
    α d.j ∈ r.window d o := by
  exact Band.mem_window ha (by simp [Band.rest, Band.Holds, Nat.sub_eq_zero_of_le h])

end
end SHGH36.Diagram
