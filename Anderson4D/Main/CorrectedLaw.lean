module

public import Anderson4D.Main.LawCorollary
public import Anderson4D.Prop36.Asymp.PairLimits

@[expose] public section

/-!
# Convergence in law from the extraction limits

The explicit pair asymptotics supply the admissible sector of Proposition
3.6. The remaining spatial hypothesis concerns only connected diagrams
with an extraction. The passage to the law uses the corrected family
directly, with no choice of a truncation-dependent table or rate.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Anderson4D

/-- All moment inputs at a cutoff follow from its connected extraction
limits and the proved two-chain asymptotics. -/
theorem prop36CorrectedFamily_of_extractionLimits (M : NoiseModel) (ρ : SmoothCutoff)
    (h : Prop36.ExtractionLimits ρ) : Prop36CorrectedFamily M ρ :=
  Prop36.prop36CorrectedFamily_of_spatial M (Prop36.pairLimits ρ) h

/-- Specialize the conditional law to the single remaining diagram input. -/
theorem mainLawStatement_of_extractionLimits (M : NoiseModel) (ρ : SmoothCutoff)
    (hmain : MainConditional M ρ) (h : Prop36.ExtractionLimits ρ) :
    MainLawStatement M ρ :=
  mainConditionalLaw_of_mainConditional M ρ hmain
    (prop36CorrectedFamily_of_extractionLimits M ρ h)

end Anderson4D
