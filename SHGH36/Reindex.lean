module

public import SHGH36.Generic

@[expose] public section

namespace SHGH36
noncomputable section

def orders {b e : ℕ} (u v : ℕ) : Fin b ⊕ Fin e → ℕ := Sum.elim (fun _ => u) (fun _ => v)

theorem ker_reindex {ι κ : Type*} {K : Type*} [Field K] (P : ι → Plane K) (w : ι → ℕ)
    (d : ℕ) (σ : κ ≃ ι) :
    LinearMap.ker (jets (P ∘ σ) (w ∘ σ) d) = LinearMap.ker (jets P w d) := by
  ext f
  simp only [mem_system, Function.comp_apply]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact h j
  · exact fun h i => h (σ i)

end
end SHGH36
