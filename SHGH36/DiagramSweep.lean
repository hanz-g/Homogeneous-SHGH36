module

public import SHGH36.DiagramStep
public import SHGH36.Critical

@[expose] public section

/-! Repeated reductions in one direction. As long as we always cut
the upper end of each column, only the column heights need recording.
A successful sweep removes the distinct budgets m,…,1. -/

namespace SHGH36.Diagram
open MvPolynomial
noncomputable section

def forward : Dir := ⟨false,false,true⟩

noncomputable def columns (x : ℕ) : List ℕ → List Band
  | [] => []
  | h :: H => ⟨x,0,h,0⟩ :: columns (x+1) H

def Plain (m : ℕ) (H : List ℕ) : Prop :=
  ∀ x, Complete m forward (columns x H)

noncomputable def stairs : ℕ → List ℕ
  | 0 => []
  | m+1 => (m+1) :: stairs m

noncomputable def sweep : List ℕ → List ℕ → Option (List ℕ)
  | H, [] => some H
  | [], _ :: _ => none
  | h :: H, b :: P =>
    let k := min h b
    if k ∈ b :: P then
      (sweep H ((b :: P).erase k)).map (fun G => (h-k) :: G)
    else none

noncomputable def trim : List ℕ → List ℕ
  | 0 :: H => trim H
  | H => H

def advance (m : ℕ) (H : List ℕ) := (sweep H (stairs m)).map trim

variable {m x h : ℕ} {H G P : List ℕ} {rs : List Band}

theorem stairs_mem (m : ℕ) : ∀ k ∈ stairs m, 0 < k ∧ k ≤ m := by
  induction m with
  | zero => simp [stairs]
  | succ m ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · have := ih _ hk
      omega

theorem stairs_decreasing (m : ℕ) : (stairs m).Pairwise (· > ·) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    exact List.pairwise_cons.mpr ⟨fun k hk => Nat.lt_succ_iff.mpr (stairs_mem m _ hk).2, ih⟩

theorem stairs_sum (m : ℕ) : (stairs m).sum = length m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stairs, List.sum_cons, ih, length_succ, Nat.add_comm]

theorem size_columns (x : ℕ) (H : List ℕ) : size (columns x H) = H.sum := by
  induction H generalizing x with
  | nil => rfl
  | cons h H ih =>
    change h + size (columns (x+1) H) = _
    rw [ih, List.sum_cons]

theorem cells_cons (r : Band) (d : Dir) (o : Plane ℕ) (rs : List Band) :
    cells d o (r :: rs) = {α | r.Holds d o α} ∪ cells d o rs := by
  ext α
  simp [cells]

theorem shift_columns (H : List ℕ) (x t : ℕ) (o : Plane ℕ) :
    cells forward o (columns (x+t) H) =
      cells forward ![o 0+x,o 1] (columns t H) := by
  induction H generalizing t with
  | nil => simp [columns, cells]
  | cons h H ih =>
    rw [columns, columns, cells_cons, cells_cons, Nat.add_assoc, ih]
    simp [Band.Holds, Dir.i, Dir.j, forward, Nat.add_assoc]

theorem Plain.of_zero (h : Complete m forward (columns 0 H)) : Plain m H := by
  intro x o
  rw [size_columns, ← Nat.add_zero x, shift_columns]
  simpa only [size_columns] using h ![o 0+x,o 1]

theorem Plain.of_trim (ht : Plain m (trim H)) : Plain m H := by
  induction H with
  | nil => exact ht
  | cons h H ih =>
    cases h with
    | succ h => exact ht
    | zero =>
      intro x o
      have he := ih ht (x+1) o
      rw [size_columns] at he ⊢
      rw [columns, cells_cons]
      have hz : {α | Band.Holds ⟨x,0,0,0⟩ forward o α} = ∅ := by
        ext α
        simp [Band.Holds]
      rw [hz, Set.empty_union, List.sum_cons, zero_add]
      exact he

private structure Reduction (m x : ℕ) (H G P : List ℕ) (rs : List Band) : Prop where
  valid : Valid m forward rs
  shape : ∀ o, cells forward o rs = cells forward o (columns x H)
  rest : rs.map (Band.rest forward) = columns x G
  cost : size rs = H.sum
  sum : H.sum = G.sum + P.sum
  pos : ∀ r ∈ rs, x ≤ r.x
  used : ∀ r ∈ rs, r.k = 0 ∨ r.k ∈ P

private theorem Reduction.nil (m x : ℕ) (H : List ℕ) :
    Reduction m x H H [] (columns x H) := by
  induction H generalizing x with
  | nil => exact ⟨⟨by simp [columns], .nil⟩, fun _ => rfl, rfl, rfl, rfl, by simp [columns],
      by simp [columns]⟩
  | cons h H ih =>
    have t := ih (x+1)
    refine ⟨?_, fun _ => rfl, ?_, size_columns .., by simp, ?_, ?_⟩
    · constructor
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Nat.zero_le _
        · exact t.valid.1 _ hr
      · refine List.pairwise_cons.mpr ⟨?_, t.valid.2⟩
        intro q hq
        exact ⟨t.pos q hq, t.used q hq |>.imp_right (fun hq => (List.not_mem_nil hq).elim)⟩
    · rw [columns, List.map_cons, t.rest]
      rfl
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact le_rfl
      · exact (Nat.le_succ x).trans (t.pos _ hr)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · exact t.used _ hr

private theorem Reduction.cons {b : ℕ}
    (hP : ∀ k ∈ b :: P, 0 < k ∧ k ≤ m)
    (hdec : (b :: P).Pairwise (· > ·)) (hk : min h b ∈ b :: P)
    (t : Reduction m (x+1) H G ((b :: P).erase (min h b)) rs) :
    Reduction m x (h :: H) ((h - min h b) :: G) (b :: P)
      (⟨x,0,h,min h b⟩ :: rs) := by
  obtain ⟨hk0,hkm⟩ := hP _ hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hkm
      · exact t.valid.1 _ hr
    · refine List.pairwise_cons.mpr ⟨?_, t.valid.2⟩
      intro q hq
      refine ⟨t.pos q hq, ?_⟩
      rcases t.used q hq with hq0 | hqk
      · exact .inl hq0
      have hnodup : (b :: P).Nodup :=
        List.nodup_iff_pairwise_ne.mpr (hdec.imp fun h => ne_of_gt h)
      have hne : min h b ≠ q.k := fun he =>
        hnodup.not_mem_erase (a := min h b) (he ▸ hqk)
      have hle : q.k ≤ b := by
        rcases List.mem_cons.mp (List.mem_of_mem_erase hqk) with he | hm
        · exact he.le
        · exact (List.pairwise_cons.mp hdec).1 _ hm |>.le
      exact .inr ⟨hk0,hne,show q.k < min h b ∨ h ≤ min h b by omega⟩
  · intro o
    rw [columns, cells_cons, cells_cons, t.shape]
    rfl
  · rw [List.map_cons, t.rest]
    rfl
  · change h + size rs = _
    rw [t.cost, List.sum_cons]
  · have := List.sum_erase hk
    have := t.sum
    rw [List.sum_cons, List.sum_cons]
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_rfl
    · exact (Nat.le_succ x).trans (t.pos _ hr)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr hk
    · exact (t.used _ hr).imp_right List.mem_of_mem_erase

private theorem sweep_spec (x : ℕ) (hP : ∀ k ∈ P, 0 < k ∧ k ≤ m)
    (hdec : P.Pairwise (· > ·)) (h : sweep H P = some G) :
    ∃ rs, Reduction m x H G P rs := by
  induction H generalizing G P x with
  | nil =>
    cases P with
    | nil =>
      simp [sweep] at h
      subst G
      exact ⟨_,Reduction.nil _ _ _⟩
    | cons => simp [sweep] at h
  | cons a H ih =>
    cases P with
    | nil =>
      simp [sweep] at h
      subst G
      exact ⟨_,Reduction.nil _ _ _⟩
    | cons b P =>
      rw [sweep] at h
      dsimp only at h
      split at h
      · rename_i hk
        obtain ⟨G', hg, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rs,t⟩ := ih (x+1) (fun _ hc => hP _ (List.mem_of_mem_erase hc))
          (hdec.sublist List.erase_sublist) hg
        exact ⟨_, t.cons hP hdec hk⟩
      · contradiction

theorem Plain.of_advance (ha : advance m H = some G) (hg : Plain m G) : Plain m H := by
  obtain ⟨G',hs,rfl⟩ := Option.map_eq_some_iff.mp ha
  intro x o
  obtain ⟨rs,t⟩ := sweep_spec x (stairs_mem m) (stairs_decreasing m) hs
  rw [size_columns, ← t.cost, ← t.shape]
  refine t.valid.complete (fun p => ?_) o
  have hx := Plain.of_trim hg x p
  rw [size_columns] at hx
  rw [t.rest, t.cost, t.sum, stairs_sum, Nat.add_sub_cancel]
  exact hx

theorem triangle_mem (D x : ℕ) (α : Exp2) (hx : x ≤ α 0) (h : α 0 + α 1 < x+D) :
    α ∈ cells forward 0 (columns x (stairs D)) := by
  induction D generalizing x with
  | zero => omega
  | succ D ih =>
    rw [stairs, columns, cells_cons]
    by_cases he : α 0 = x
    · left
      simp [Band.Holds, forward, Dir.i, Dir.j, he]
      omega
    · exact .inr (ih (x+1) (by omega) (by omega))

theorem Plain.expected {d n : ℕ} (h : Plain m (stairs (d+1))) {P : Fin n → Plane ℂ}
    (hp : VeryGeneral P) : Expected P d m := by
  have h0 := h 0 0
  rw [size_columns,stairs_sum] at h0
  refine Attains.expected (D := cells forward 0 (columns 0 (stairs (d+1)))) h0 ?_ hp
  intro α hα
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hα
  exact triangle_mem _ _ α (Nat.zero_le _) (by omega)

end
end SHGH36.Diagram
