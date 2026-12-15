module

public import SHGH36.TateSections
public import SHGH36.TateNormal
public import SHGH36.TateTransfer
public import SHGH36.Symmetry

@[expose] public section

/-! The strict valuative inequality for the weights (4,n) when n>36.
The formal parameter supplies a chart over the field of fractions of
complex power series. Nonvanishing of a minor transfers it to ℂ. -/

namespace SHGH36
namespace Tate

theorem full_chart {n h K : ℕ} (hn : 36 < n) (hh : 0 < h)
    (hK : 9*h^2*4*n ≤ K^2) : Chart Scal n h K := by
  have := scal_charZero
  have hq : 9*4 < n := hn
  obtain ⟨D,R,hD,hg,hfirst⟩ := parameters (by decide : 0 < 4) hh hq hK
  obtain ⟨Z,W,X,C,hw,h₀,h₁,h₂,hc,hu⟩ := smooth_chart hD
    (fun r hr hr' => hg r hr (by omega))
  choose Q F hQ hF using make_column hD hg hfirst X Z W hw h₀ h₁ h₂
  apply chart_of_normal X (Z^(3*h)) (W^3) C hc hu F
  simp only [hF]
  exact germ_rank (by decide) hh hq hK Q hQ

end Tate

theorem plane_valuations : PlaneValuations := by
  intro n hn
  have := Tate.scal_charZero
  exact Tate.valuation_of_chart hn (L := Tate.Scal) fun _ _ hh hk =>
    Tate.full_chart hn hh hk

end SHGH36
