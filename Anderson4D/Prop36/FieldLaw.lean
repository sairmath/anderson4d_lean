module

public import Anderson4D.Probability.MollifiedWickLaw
public import Anderson4D.Prop36.WickMoment

@[expose] public section

/-!
# Raw Isserlis law for the mollified field

The probability library proves the Gaussian list moment law at every
positive scale. Specialize it to the field used in the chain expansion.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Anderson4D

/-- The raw Isserlis input to the chain diagram expansion, for every positive scale. -/
theorem Prop36.fieldMomentLaw (M : NoiseModel) (ρ : SmoothCutoff)
    {ε : ℝ} (hε : 0 < ε) : Prop36.FieldMomentLaw M ρ ε :=
  M.gaussianListMomentLaw_xiEps ρ hε

end Anderson4D
