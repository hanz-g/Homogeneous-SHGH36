module

public import SHGH36.TateEdge
public import SHGH36.TateThetaDef

@[expose] public section

/-!
Low coefficients of the theta product expansions. At the special fiber
each product selects one offset. A difference of two products supplies the
remaining endpoint after removing a power of the deformation parameter.
-/

namespace SHGH36.Tate

open PowerSeries

private lemma card_zero {α : Type*} {P : α → Prop} (h : ∀ y, P y → False) :
    (Nat.card {y // P y} : ℂ) = 0 := by
  have : IsEmpty {y // P y} := ⟨fun y => h y.val y.property⟩
  simp

private lemma card_delta {α : Type*} {P : α → Prop} {q : Prop} [Decidable q] (x : α)
    (h : ∀ y, P y ↔ y = x ∧ q) :
    (Nat.card {y // P y} : ℂ) = if q then 1 else 0 := by
  split
  next hq =>
    have hc : Nat.card {y // P y} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨x, (h x).mpr ⟨rfl, hq⟩⟩,
        fun y => Subtype.ext ((h _).mp y.property).1⟩
    rw [hc, Nat.cast_one]
  next hq => exact card_zero (fun y hy => hq ((h y).mp hy).2)

variable {D R r i j i' j' k u T : ℕ} {s₀ : ℤ}

/-- The constant term counts only the pair of zero shifts. -/
theorem coeff_structureCoeff_zero
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3) (hj : j < 3*r) (k : ℕ) :
    coeff 0 (structureCoeff D R 1 r i j k) =
      if first D R 1 + i + first D R r + j = first D R (r+1) + k then 1 else 0 := by
  rw [coeff_structureCoeff h₁ hr hi hj, Nat.add_comm 1 r, Nat.cast_zero]
  apply card_delta ((0,0) : ℤ × ℤ)
  rintro ⟨s,t⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hf, he⟩
    have hs := expo_nonneg h₁ hi s
    have ht := expo_nonneg hr hj t
    have hs₀ := (expo_eq_zero_iff h₁ hi s).mp (by omega)
    have ht₀ := (expo_eq_zero_iff hr hj t).mp (by omega)
    subst s t
    simp only [freq_zero] at hf
    omega
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    simp only [freq_zero, expo_zero, add_zero, and_true]
    omega

theorem constantCoeff_structureCoeff
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3) (hj : j < 3*r)
    (hu : first D R 1 + i + first D R r + j = first D R (r+1) + u) (k : ℕ) :
    constantCoeff (structureCoeff D R 1 r i j k) = if k = u then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_structureCoeff_zero h₁ hr hi hj]
  split_ifs <;> first | rfl | omega

/-- Every exponent respects the residue of the initial frequency modulo
three. This gives exact zeroes in the multiplication table. -/
theorem structureCoeff_eq_zero_of_mod
    (h₁ : 0 < gap D R 1 ∧ gap D R 1 < D)
    (hr : 0 < gap D R r ∧ gap D R r < D) (hi : i < 3) (hj : j < 3*r)
    (h : (first D R 1+i+first D R r+j)%3 ≠ (first D R (r+1)+k)%3) :
    structureCoeff D R 1 r i j k = 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_structureCoeff h₁ hr hi hj, Nat.add_comm 1 r, map_zero]
  apply card_zero
  rintro ⟨s,t⟩ ⟨hf,_⟩
  simp only [freq, mul_zero, add_zero, mul_assoc] at hf
  omega

/-- The first nonzero row of the coefficient difference is a coordinate
vector, with its one at the missing endpoint. -/
theorem Edge.coeff_sub (h : Edge D R r i j i' j' k T s₀) (u n : ℕ) (hn : n ≤ T) :
    coeff n (structureCoeff D R 1 r i j u - structureCoeff D R 1 r i' j' u) =
      if n = T ∧ u = k then 1 else 0 := by
  rw [map_sub]
  by_cases hn₀ : n = 0
  · subst n
    have h₀ := h.freq0
    simp only [freq_zero] at h₀
    have he : first D R 1+i+first D R r+j = first D R 1+i'+first D R r+j' := by omega
    rw [coeff_structureCoeff_zero h.one_gap h.level_gap h.hi h.hj,
      coeff_structureCoeff_zero h.one_gap h.level_gap h.hi' h.hj',
      he, sub_self, ite_eq_right (by have := h.pos; omega)]
  have hn' : (n:ℤ) ≤ T := by exact_mod_cast hn
  have hz : coeff n (structureCoeff D R 1 r i' j' u) = 0 := by
    rw [coeff_structureCoeff h.one_gap h.level_gap h.hi' h.hj']
    apply card_zero
    rintro ⟨s,t⟩ ⟨_,he⟩
    obtain ⟨rfl, rfl⟩ := h.low' s t (le_trans he.le hn')
    simp only [expo_zero] at he
    omega
  rw [hz, sub_zero, coeff_structureCoeff h.one_gap h.level_gap h.hi h.hj,
    Nat.add_comm 1 r]
  apply card_delta (s₀, (0:ℤ))
  rintro ⟨s,t⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hf, he⟩
    rcases h.low s t (le_trans he.le hn') with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [expo_zero] at he
      omega
    · have h₀ := h.freq1
      have h₁ := h.expo1
      simp only [freq_zero] at hf h₀
      omega
  · rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨h.freq1, h.expo1⟩

end SHGH36.Tate
