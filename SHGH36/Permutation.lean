module

public import SHGH36.Reindex
public import SHGH36.Growth

@[expose] public section

namespace SHGH36
open Module MvPolynomial
noncomputable section

theorem VeryGeneral.permute {ι : Type*} [Finite ι] {P : ι → Plane ℂ}
    {w : ι → ℕ} {d : ℕ} (hP : VeryGeneral P) (h : ¬ Function.Injective (jets P w d))
    (σ : Equiv.Perm ι) : ¬ Function.Injective (jets P (w ∘ σ) d) := by
  intro hi
  have hx := (hP.reindex σ σ.injective).injective hi
  rw [← LinearMap.ker_eq_bot, ker_reindex, LinearMap.ker_eq_bot] at hx
  exact h hx

end
end SHGH36
