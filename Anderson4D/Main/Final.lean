module

public import Anderson4D.DetParametrix.Paper42_Moment.R324PaperWholeSeriesHighProducer
public import Anderson4D.DetParametrix.Paper42_Moment.R324PaperFullFullZeroShiftProducer
public import Anderson4D.DetParametrix.Paper42_Moment.R324PaperEndpointProducer
public import Anderson4D.Main.CorrectedLaw
public import Anderson4D.Prop36.Extract.Complete

@[expose] public section

/-!
# Deng–Shen Theorem 1.1

Paper: T-1.1 — joint convergence in law for finite Fourier-mode families
-/

set_option warningAsError true
set_option autoImplicit false

namespace Anderson4D

open Filter

/-- **P-3.5b-det / paper (3.24), closed.**  The deterministic pairing sum
obeys the paper's second-moment bound, including all three Fourier decay
factors, with constants depending only on the cutoff. -/
theorem deterministic_second_moment_bound (rho : SmoothCutoff) :
    exists outerC powerC : Real, 0 < outerC /\ 0 < powerC /\
      forall lam : Real, 0 < lam ->
        ∀ᶠ epsilon : Real in nhdsWithin 0 (Set.Ioi 0),
          forall m, 1 <= m -> m <= truncOrder epsilon ->
            forall alpha beta : Z4,
              norm (deterministicMomentPairingSum
                rho lam epsilon m alpha beta) <=
                paperDeterministicMomentRHS
                  outerC powerC lam epsilon m alpha beta :=
  r324PaperScale_hdet_of_exists_paperEndpointCases_and_highWholeSeries rho
    (R324WithinHalfResidualPrefix.exists_r324PaperResidualEndpointWeightedMajorantBound rho)
    (fun hsupport =>
      exists_r324PaperFullEndpointZeroShiftWeightedMajorantBound
        rho hsupport)
    (rho.exists_r324PaperHighWholeSeriesWeightedMajorantBound)

/-- **Conditional Deng--Shen Theorem 1.1.**  For every noise model and
cutoff, the corrected moment family implies the finite-family
Fourier-mode characteristic-function statement `MainStatement`. -/
theorem main_conditional (M : NoiseModel) (rho : SmoothCutoff) :
    MainConditional M rho :=
  mainConditional_of_exists_paperEndpointCases_and_highWholeSeries
    (R324WithinHalfResidualPrefix.exists_r324PaperResidualEndpointWeightedMajorantBound rho)
    (fun hsupport =>
      exists_r324PaperFullEndpointZeroShiftWeightedMajorantBound
        rho hsupport)
    (rho.exists_r324PaperHighWholeSeriesWeightedMajorantBound)

/-- Reduction of finite-family convergence in distribution to the corrected
moment limits. The proof of `main_law` supplies them from the diagram expansion. -/
theorem main_conditional_law (M : NoiseModel) (rho : SmoothCutoff) :
    Prop36Family M rho -> MainLawStatement M rho :=
  mainConditionalLaw_of_mainConditional M rho (main_conditional M rho)

/-- At a fixed cutoff only the connected extraction limits are needed. -/
theorem main_law_of_extractionLimits (M : NoiseModel) (ρ : SmoothCutoff)
    (h : Prop36.ExtractionLimits ρ) : MainLawStatement M ρ :=
  mainLawStatement_of_extractionLimits M ρ (main_conditional M ρ) h

/-- **Deng–Shen Theorem 1.1.** For each noise model and smooth cutoff,
a single positive coupling threshold works for all finite families of modes.
Below that threshold the rescaled fluctuations converge jointly in law to
the specified Gaussian vector. -/
theorem main_law (M : NoiseModel) (ρ : SmoothCutoff) : MainLawStatement M ρ :=
  main_conditional_law M ρ (Prop36.Extract.prop36CorrectedFamily M ρ)

end Anderson4D
