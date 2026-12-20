module

public import Anderson4D.Prop36.Asymp.PairLimits

@[expose] public section

/-!
# Assembly with the exact two-chain asymptotics

Only the estimates for connected diagrams with extracted intervals remain.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

theorem prop36CorrectedFamily_of_extractionLimits (M : NoiseModel) {ρ : SmoothCutoff}
    (hf : ExtractionLimits ρ) : Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_spatial M (pairLimits ρ) hf

end Anderson4D.Prop36
