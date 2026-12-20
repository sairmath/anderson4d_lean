module

public import Anderson4D
public import Solution

@[expose] public section

/-!
# Verification of Deng–Shen Theorem 1.1

Check the public signatures, non-vacuity and axioms through the library
entry point. Spell out the conclusion as well, so a change to the
quantifier order or the limiting law cannot pass via the definition alone.
-/

set_option warningAsError true
set_option autoImplicit false

open Anderson4D Filter
open scoped Topology

example : ∀ (M : NoiseModel) (ρ : SmoothCutoff), Prop36CorrectedFamily M ρ :=
  Prop36.Extract.prop36CorrectedFamily

example : ∀ (M : NoiseModel) (ρ : SmoothCutoff),
    Prop36CorrectedFamily M ρ → MainLawStatement M ρ :=
  main_conditional_law

example : ∀ (M : NoiseModel) (ρ : SmoothCutoff), MainLawStatement M ρ :=
  main_law

example : ∀ (M : NoiseModel) (ρ : SmoothCutoff), MainLawStatement M ρ :=
  fun M ρ => (registered_statement_eq M ρ).mp (theorem11 M ρ)

example (M : NoiseModel) (ρ : SmoothCutoff) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam ∈ Set.Ioo 0 lam₀,
      ∀ (s : ℕ) (modes : Fin s → Z4 × Z4),
        Tendsto (fun ε => measurableFredholmFiniteModeLaw M ρ lam ε s modes)
          (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (gaussianLimitLaw lam modes)) :=
  main_law M ρ

example : ∃ (M : NoiseModel) (ρ : SmoothCutoff), MainLawStatement M ρ := by
  obtain ⟨M⟩ := nonempty_noiseModel
  exact ⟨M, standardCutoff, main_law M standardCutoff⟩

#check Anderson4D.main_law
#check Anderson4D.main_law_paper_convention
#check Anderson4D.theorem11
#check Anderson4D.gaussianLimitLaw
#check Anderson4D.measurableFredholmFiniteModeLaw_eq_map_fredholmFiniteModeVector

/-! ## Axiom dependencies of the main steps -/

#print axioms Anderson4D.mainConditional_of_deterministic_bounds
#print axioms Anderson4D.mainConditional_of_secondMoment_and_deterministic_bounds
#print axioms Anderson4D.R322AnalyticResidualPrefix.exists_r322_renormC2q_bound
#print axioms Anderson4D.nonempty_noiseModel
#print axioms Anderson4D.NoiseModel.integral_xiEps_mul_eq_etaEpsT4
#print axioms Anderson4D.PartialPairing.xi_comp_parametrix
#print axioms Anderson4D.MainGoodEvent.nonempty_fixedModeGoodEventData_of_deterministic_bounds
#print axioms Anderson4D.Prop36.tendsto_fullResolventChar_of_second_moment_and_goodEvent
#print axioms Anderson4D.permSum_estimate
#print axioms Anderson4D.volume_estimate
#print axioms Anderson4D.proposition41
#print axioms Anderson4D.proposition41_at_truncation
#print axioms Anderson4D.SmoothCutoff.exists_r324PaperHighWholeSeriesWeightedMajorantBound
#print axioms Anderson4D.deterministic_second_moment_bound
#print axioms Anderson4D.main_conditional
#print axioms Anderson4D.main_conditional_law
#print axioms Anderson4D.nonempty_smoothCutoff
#print axioms Anderson4D.Prop36.exists_renormEdge_bound
#print axioms Anderson4D.Prop36.Extract.edge_second
#print axioms Anderson4D.Prop36.Extract.prop36CorrectedFamily
#print axioms Anderson4D.main_law_of_extractionLimits
#print axioms Anderson4D.main_law
#print axioms Anderson4D.singular_probability_bound
#print axioms Anderson4D.main_law_paper_convention
#print axioms Anderson4D.Prop36.pairLimits
#print axioms Anderson4D.Prop36.fieldMomentLaw
#print axioms Anderson4D.Prop36.Extract.extractionLimits
#print axioms Anderson4D.Prop36.normalized_product_limit
#print axioms Anderson4D.theorem11
#print axioms Anderson4D.registered_statement_eq
