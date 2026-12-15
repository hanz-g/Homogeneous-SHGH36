module

public import SHGH36.DiagramSweep

@[expose] public section

/-! A checker for short lists of row cuts. Reorienting a diagram
requires verifying that the new rows cover all the residual cells.
Initial runs of forward sweeps only record heights. -/

namespace SHGH36.Diagram
noncomputable section

structure Stage where
  dir : Dir
  rows : List Band

def fitsBand (r : Band) (x y : ℕ) : Bool :=
  (x == r.x) && decide (r.lo ≤ y) && decide (y < r.lo + r.len)

def covers (d : Dir) (rs : List Band) (s : Stage) : Bool :=
  rs.all fun r => (List.range r.len).all fun t =>
    s.rows.any fun q =>
      if d.swap == s.dir.swap then fitsBand q r.x (r.lo+t)
      else fitsBand q (r.lo+t) r.x

def orderedPair (d : Dir) (p q : Band) : Bool :=
  (if d.revX then decide (q.x < p.x) else decide (p.x < q.x)) &&
    ((q.k == 0) || (decide (0 < p.k) && !(p.k == q.k) &&
      (decide (q.k < p.k) || decide (p.len ≤ p.k))))

noncomputable def validRows (m : ℕ) (d : Dir) : List Band → Bool
  | [] => true
  | p :: rs => decide (p.k ≤ m) && rs.all (orderedPair d p) && validRows m d rs

def Stage.rest (s : Stage) := s.rows.map (Band.rest s.dir)

noncomputable def verify (m : ℕ) (d : Dir) (rs : List Band) : List Stage → Bool
  | [] => size rs == 0
  | s :: tail =>
    decide (size s.rows ≤ size rs) && covers d rs s &&
    validRows m s.dir s.rows && decide (size s.rest ≤ size s.rows - length m) &&
    verify m s.dir s.rest tail

noncomputable def iterateCuts (m : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, H => some H
  | n+1, H => (advance m H).bind (iterateCuts m n)

structure Tail where
  heights : List ℕ
  cuts : List Stage

def Tail.check (m : ℕ) (t : Tail) : Bool := verify m forward (columns 0 t.heights) t.cuts

def ticket (m D : ℕ) (tails : List Tail) (t : ℕ × ℕ) : Bool :=
  match tails[t.2]? with
  | none => false
  | some tail => iterateCuts m t.1 (stairs D) == some tail.heights

def tickets (m lo hi : ℕ) (ts : List Tail) (plan : List (ℕ × ℕ)) : Bool :=
  (List.range (hi+1-lo)).all fun k =>
    match plan[k]? with
    | none => false
    | some t => ticket m (lo+k) ts t

variable {m n lo hi D : ℕ} {d : Dir} {rs : List Band} {s : Stage}

theorem fitsBand_sound {r : Band} {x y : ℕ} :
    fitsBand r x y = true ↔ x = r.x ∧ r.lo ≤ y ∧ y < r.lo + r.len := by
  simp [fitsBand, and_assoc]

theorem covers_sound (h : covers d rs s = true) (o : Plane ℕ) :
    cells d o rs ⊆ cells s.dir o s.rows := by
  rintro α ⟨r,hr,hx,hy,hy'⟩
  let t := α d.j - (o d.j + r.lo)
  have ht : t < r.len := by unfold t; omega
  have he : α d.j = o d.j + (r.lo + t) := by unfold t; omega
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp h2
  refine ⟨q,hq,?_⟩
  split at hq'
  · rename_i hb
    have hs : d.swap = s.dir.swap := beq_iff_eq.mp hb
    have hi : s.dir.i = d.i := by simp [Dir.i,hs]
    have hj : s.dir.j = d.j := by simp [Dir.j,hs]
    obtain ⟨h3,h4,h5⟩ := fitsBand_sound.mp hq'
    rw [Band.Holds,hi,hj]
    omega
  · rename_i hb
    have hs : d.swap ≠ s.dir.swap := fun eq => hb (beq_iff_eq.mpr eq)
    have hi : s.dir.i = d.j := by
      cases h₁ : d.swap <;> cases h₂ : s.dir.swap <;> simp_all [Dir.i,Dir.j]
    have hj : s.dir.j = d.i := by
      cases h₁ : d.swap <;> cases h₂ : s.dir.swap <;> simp_all [Dir.i,Dir.j]
    obtain ⟨h3,h4,h5⟩ := fitsBand_sound.mp hq'
    rw [Band.Holds,hi,hj]
    omega

theorem orderedPair_sound {p q : Band} (h : orderedPair d p q = true) : Rel d p q := by
  cases e : d.revX <;> simpa [Rel, Prior, orderedPair,e,and_assoc] using h

theorem validRows_sound (h : validRows m d rs = true) : Valid m d rs := by
  induction rs with
  | nil => exact ⟨by simp, .nil⟩
  | cons p rs ih =>
    simp only [validRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp,hw⟩,hr⟩ := h
    have hh := ih hr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hh.2⟩⟩
    · intro r h
      rcases List.mem_cons.mp h with rfl | h
      · exact hp
      · exact hh.1 _ h
    · exact fun q hq => orderedPair_sound (List.all_eq_true.mp hw q hq)

theorem complete_zero (m : ℕ) (d : Dir) (rs : List Band) (h : size rs = 0) :
    Complete m d rs := by
  intro o
  obtain ⟨t,ht,ht'⟩ := small_cells d o rs
  have he : t = ∅ := Finset.card_eq_zero.mp (by omega)
  apply (attains_empty m).mono _ (Nat.zero_le _)
  simpa [he] using ht

theorem verify_sound {ss : List Stage} (h : verify m d rs ss = true) : Complete m d rs := by
  induction ss generalizing d rs with
  | nil => exact complete_zero m d rs (beq_iff_eq.mp h)
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs,hc⟩,hv⟩,hle⟩,hr⟩ := h
    have he := (validRows_sound hv).complete fun o => (ih hr o).mono (Set.Subset.refl _) hle
    exact fun o => (he o).mono (covers_sound hc o) hs

theorem iterateCuts_sound {H G : List ℕ} (h : iterateCuts m n H = some G)
    (hg : Plain m G) : Plain m H := by
  induction n generalizing H with
  | zero =>
    simp only [iterateCuts, Option.some.injEq] at h
    rwa [h]
  | succ n ih =>
    obtain ⟨J,hj,h⟩ := Option.bind_eq_some_iff.mp h
    exact Plain.of_advance hj (ih h)

theorem Tail.sound {t : Tail} (h : t.check m = true) : Plain m t.heights :=
  Plain.of_zero (verify_sound h)

theorem ticket_sound {ts : List Tail} {t : ℕ × ℕ}
    (ht : ts.all (Tail.check m) = true) (h : ticket m D ts t = true) :
    Plain m (stairs D) := by
  unfold ticket at h
  split at h
  · contradiction
  · rename_i tail he
    exact iterateCuts_sound (beq_iff_eq.mp h) (Tail.sound
      (List.all_eq_true.mp ht tail (List.mem_of_getElem? he)))

theorem tickets_sound {ts : List Tail} {plan : List (ℕ × ℕ)}
    (ht : ts.all (Tail.check m) = true) (h : tickets m lo hi ts plan = true)
    (hl : lo ≤ D) (hu : D ≤ hi) : Plain m (stairs D) := by
  have hp := List.all_eq_true.mp h (D - lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at hp
  split at hp
  · contradiction
  · exact ticket_sound ht hp

end
end SHGH36.Diagram
