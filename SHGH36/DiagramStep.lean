module

public import SHGH36.DiagramRows

@[expose] public section

/-! A row reduction is certified by distinct budgets between 1 and m.
Any row cut only in part must have larger budget than every later row.
In the prefix up to any removed cell, choose a surviving row with the
least budget k. Its support is contained in the k-cell window, and at
most m−k other rows survive. This gives a separator with m−1 lines. -/

namespace SHGH36.Diagram
open MvPolynomial
noncomputable section

def Rel (d : Dir) (p q : Band) : Prop :=
  Prior d.revX p.x q.x ∧
    (q.k = 0 ∨ 0 < p.k ∧ p.k ≠ q.k ∧ (q.k < p.k ∨ p.len ≤ p.k))

def Valid (m : ℕ) (d : Dir) (rs : List Band) : Prop :=
  (∀ r ∈ rs, r.k ≤ m) ∧ rs.Pairwise (Rel d)

def Complete (m : ℕ) (d : Dir) (rs : List Band) : Prop :=
  ∀ o : Plane ℕ, Attains m (size rs) (cells d o rs)

variable {m : ℕ} {d : Dir} {rs : List Band} {p q : Band} {o : Plane ℕ} {α β : Exp2}

theorem Valid.sides (h : Valid m d rs) (hp : p ∈ rs) (hq : q ∈ rs) :
    p = q ∨ Rel d p q ∨ Rel d q p := by
  have hw := h.2
  clear h
  induction rs with
  | nil => simp at hp
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := List.pairwise_cons.mp hw
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl rfl
      · exact .inr (.inl (hr _ hq))
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr (.inr (hr _ hp'))
      · exact ih hp' hq hs

theorem Valid.eq_of_x (h : Valid m d rs) (hp : p ∈ rs) (hq : q ∈ rs)
    (he : p.x = q.x) : p = q := by
  rcases h.sides hp hq with h | h | h
  · exact h
  · have h' := h.1
    simp [Prior,he] at h'
  · have h' := h.1
    simp [Prior,he] at h'

theorem Valid.eq_of_budget (h : Valid m d rs) (hp : p ∈ rs) (hq : q ∈ rs)
    (hk : 0 < p.k) (he : p.k = q.k) : p = q := by
  rcases h.sides hp hq with h | h | h
  · exact h
  · have := h.2
    omega
  · have := h.2
    omega

theorem Valid.prefix (h : Valid m d rs) (hp : p ∈ rs) (hq : q ∈ rs)
    (ha : p.Holds d o α) (hra : ¬ (p.rest d).Holds d o α)
    (hb : q.Holds d o β) (hba : d.Before β α) :
    0 < q.k ∧ (q.k ≤ p.k → β d.j ∈ q.window d o) := by
  have hk := Band.k_pos ha hra
  rcases hba with hba | ⟨he,hba⟩
  · rw [hb.1, ha.1] at hba
    have hqp : Rel d q p := by
      rcases h.sides hp hq with h | h | h
      · rw [h] at hba
        simp [Prior] at hba
      · have hn := h.1
        unfold Prior at hn hba
        split at hn <;> split at hba <;> first | omega | contradiction
      · exact h
    obtain ⟨hq', _, hr⟩ := hqp.2.resolve_left (Nat.ne_of_gt hk)
    exact ⟨hq', fun hle => Band.whole_window hb (hr.resolve_left (not_lt.mpr hle))⟩
  · rw [hb.1,ha.1] at he
    have eq := h.eq_of_x hq hp (Nat.add_left_cancel he)
    subst q
    exact ⟨hk, fun _ => Band.before_window ha hra hb hba⟩

def larger (rs : List Band) (k offset : ℕ) : Finset ℕ :=
  (rs.toFinset.filter (fun r => k < r.k)).image (fun r => offset + r.x)

theorem Valid.card_larger (h : Valid m d rs) (k offset : ℕ) :
    (larger rs k offset).card ≤ m - k := by
  refine Finset.card_image_le.trans ?_
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn Band.k
  · intro r hr
    obtain ⟨hr,hk⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Ioc.mpr ⟨hk, h.1 _ (List.mem_toFinset.mp hr)⟩
  · intro r hr q hq he
    obtain ⟨hr,hk⟩ := Finset.mem_filter.mp hr
    exact h.eq_of_budget (List.mem_toFinset.mp hr)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1) (Nat.zero_le k |>.trans_lt hk) he

theorem Valid.not_mem_larger (h : Valid m d rs) (hp : p ∈ rs)
    (ha : p.Holds d o α) : α d.i ∉ larger rs p.k (o d.i) := by
  intro hx
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hx
  obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hq
  rw [ha.1] at he
  have eq := h.eq_of_x (List.mem_toFinset.mp hq) hp (Nat.add_left_cancel he)
  exact hk.ne (congrArg Band.k eq.symm)

theorem Valid.pivots (h : Valid m d rs) (o : Plane ℕ) :
    ∃ w, Pivots m w (cells d o rs) (cells d o (rs.map (Band.rest d))) := by
  classical
  obtain ⟨w, hw⟩ := d.exists_weight (small_cells d o rs)
  refine ⟨w, ?_⟩
  intro f hf hv α hα htop
  by_contra hrem
  obtain ⟨p,hp,ha⟩ := hf α hα
  have hra : ¬ (p.rest d).Holds d o α :=
    fun h0 => hrem ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩, h0⟩
  let live := rs.toFinset.filter (fun r => ∃ β ∈ f.support, r.Holds d o β)
  have hlive (r : Band) (hr : r ∈ rs) (β : Exp2) (hb : β ∈ f.support)
      (he : r.Holds d o β) : r ∈ live :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, β, hb, he⟩
  obtain ⟨q,hq,hmin⟩ := live.exists_min_image Band.k ⟨p, hlive p hp α hα ha⟩
  obtain ⟨hq,β,hβ,hb⟩ := Finset.mem_filter.mp hq
  have hq' := List.mem_toFinset.mp hq
  have hk := hmin p (hlive p hp α hα ha)
  have first (γ : Exp2) (hγ : γ ∈ f.support) : d.Before γ α :=
    hw _ (hf α hα) _ (hf γ hγ) (htop γ hγ)
  obtain ⟨hk0,hwq⟩ := h.prefix hp hq' ha hra hb (first β hβ)
  apply no_grid_separator hv hβ d.i d.j (larger rs q.k (o d.i))
    ((q.window d o).erase (β d.j)) _ (h.not_mem_larger hq' hb) (Finset.notMem_erase _ _)
  · intro γ hγ hn
    obtain ⟨r,hr,hg⟩ := hf γ hγ
    rcases lt_or_eq_of_le (hmin r (hlive r hr γ hγ hg)) with hlt | he
    · exact .inl (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hr,hlt⟩, hg.1.symm⟩)
    · have heq := h.eq_of_budget hq' hr hk0 he
      subst r
      exact .inr (Finset.mem_erase.mpr ⟨fun h0 => hn (d.expext (hg.1.trans hb.1.symm) h0),
        (h.prefix hp hq' ha hra hg (first γ hγ)).2 hk⟩)
  · rw [Finset.card_erase_of_mem (hwq hk)]
    have hwc : (q.window d o).card = q.k := by simp [Band.window]
    have := h.card_larger q.k (o d.i)
    have := h.1 q hq'
    omega

theorem Valid.complete (h : Valid m d rs)
    (hr : ∀ o, Attains m (size rs - length m) (cells d o (rs.map (Band.rest d)))) :
    Complete m d rs := by
  intro o
  obtain ⟨w, hw⟩ := h.pivots o
  exact Attains.of_pivots (small_cells d o rs) hw (hr o) le_rfl

end
end SHGH36.Diagram
