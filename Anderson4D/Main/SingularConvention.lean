module

public import Anderson4D.Main.Final

@[expose] public section

/-!
# The singular-sample convention in Deng–Shen (1.2)

Paper: T-1.1 — finite-mode convergence with the inverse set to zero on singular samples

In `main_law` the recentered inverse is zero off the unit locus. In the
paper the inverse itself is zero there, so the recentered inverse is `-G`.
The probability of this discrepancy is at most `2 ε²` for small ε. Testing
against bounded continuous functions transfers the limit without a bound
on the size of the rescaled modes on the exceptional set.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Anderson4D

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-- The probability that the measurable Fredholm operator is singular
obeys the same small-scale bound as the parametrix exceptional set. -/
theorem singular_probability_bound (M : NoiseModel) (ρ : SmoothCutoff) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam ∈ Ioo 0 lam₀,
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (volume : Measure M.Ω).real {ω | ¬ IsUnit (1 - measurableAndersonK M ρ lam ε ω)}
          ≤ 2 * ε ^ 2 := by
  obtain ⟨O, P, hO, hP, hdet⟩ := deterministic_second_moment_bound ρ
  obtain ⟨C, hC, hren⟩ := R322AnalyticResidualPrefix.exists_r322_renormC2q_bound ρ
  have hf : Prop36Family M ρ := Prop36.Extract.prop36CorrectedFamily M ρ
  refine ⟨hf.mainCouplingThreshold P P C, hf.mainCouplingThreshold_pos hP hP hC, ?_⟩
  intro lam hlam
  obtain ⟨_, _, hlamle, hpower, hrenorm⟩ := hf.mainCouplingThreshold_spec hP hP hC hlam
  have hraw :=
    PartialPairing.eventually_measureReal_compl_canonicalConstructedOneSidedGoodEvent_le_two_mul_sq_closed
      (M := M) (ρ := ρ) hO.le hP.le hC.le hlam.1.le hlamle hpower hrenorm
      (by
        filter_upwards [hdet lam hlam.1] with ε hb m hm hm' α β
        exact (hb m hm hm' α β).trans
          (paperDeterministicMomentRHS_le_deterministicMomentRHS hO.le hP.le hlam.1.le))
      (by
        filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε he q hq
        exact hren lam ε q hlam.1 hε he (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2)
  filter_upwards [hraw, self_mem_nhdsWithin,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε hb hε he
  have hpow : ε ^ 28 < 1 / 2 :=
    (pow_le_pow_left₀ hε.le he 28).trans_lt (by norm_num)
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_measurableAndersonK_eq_andersonK M ρ lam hε] with ω hK
  intro hsing hgood
  apply hsing
  rw [hK]
  exact PartialPairing.lopInvertible_on_canonicalOneSidedL2ParametrixGoodEvent
    M ρ lam ε _ _ _ hpow hgood

/-- With the convention of (1.2), the rescaled difference on singular
samples is the Fourier matrix of `-G / λ_ε` in Lebesgue normalization. -/
def paperFredholmFiniteModeVector (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (s : ℕ) (modes : Fin s → Z4 × Z4) (ω : M.Ω) :
    EuclideanSpace ℝ (Fin s × Bool) := by
  classical
  exact if IsUnit (1 - measurableAndersonK M ρ lam ε ω) then
    measurableFredholmFiniteModeVector M ρ lam ε s modes ω
  else
    WithLp.toLp 2 fun p =>
      let z := ((paperTorusVolume : ℂ) * (lamEps lam ε : ℂ)⁻¹) *
        torusFourierMatrixCoeff (-greenL2Op) (modes p.1).1 (modes p.1).2
      if p.2 then z.im else z.re

theorem measurable_paperFredholmFiniteModeVector (M : NoiseModel) (ρ : SmoothCutoff)
    (lam ε : ℝ) (s : ℕ) (modes : Fin s → Z4 × Z4) :
    Measurable (paperFredholmFiniteModeVector M ρ lam ε s modes) := by
  classical
  have hA : Measurable fun ω => 1 - measurableAndersonK M ρ lam ε ω :=
    ((continuous_const.sub continuous_id).measurable).comp
      (measurable_measurableAndersonK M ρ lam ε)
  unfold paperFredholmFiniteModeVector
  exact Measurable.ite (Units.isOpen.measurableSet.preimage hA)
    (measurable_measurableFredholmFiniteModeVector M ρ lam ε s modes) measurable_const

/-- The finite-mode law with the inverse set to zero before recentering. -/
def paperFredholmFiniteModeLaw (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (s : ℕ) (modes : Fin s → Z4 × Z4) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin s × Bool)) :=
  (volume : Measure M.Ω).toProbabilityMeasure.map
    (paperFredholmFiniteModeVector M ρ lam ε s modes)

private theorem dist_integral_map_le {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : BoundedContinuousFunction E ℝ)
    {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (S : Set Ω) (heq : ∀ ω ∉ S, X ω = Y ω) :
    dist (∫ x, f x ∂μ.map X) (∫ x, f x ∂μ.map Y) ≤ (‖f‖ + ‖f‖) * μ.real S := by
  have hint (Z : Ω → E) (hZ : Measurable Z) : Integrable (fun ω => f (Z ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hZ).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [dist_eq_norm, integral_map hX.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hY.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_sub (hint X hX) (hint Y hY)]
  have hzero (ω : Ω) (h : ω ∉ S) : f (X ω) - f (Y ω) = 0 := by rw [heq ω h, sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ =>
    (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

/-- The same Gaussian limit holds under the convention of Deng–Shen (1.2). -/
theorem main_law_paper_convention (M : NoiseModel) (ρ : SmoothCutoff) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam ∈ Ioo 0 lam₀,
      ∀ (s : ℕ) (modes : Fin s → Z4 × Z4),
        Tendsto (fun ε => paperFredholmFiniteModeLaw M ρ lam ε s modes)
          (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (gaussianLimitLaw lam modes)) := by
  obtain ⟨a, ha, hlaw⟩ := main_law M ρ
  obtain ⟨b, hb, hsing⟩ := singular_probability_bound M ρ
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro lam hlam s modes
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp hlam.2
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hlaw lam ⟨hlam.1, ha'⟩ s modes) f).congr_dist
  have hlim : Tendsto (fun ε : ℝ => (‖f‖ + ‖f‖) * (2 * ε ^ 2))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hε.pow 2).const_mul 2).const_mul (‖f‖ + ‖f‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [(hsing lam ⟨hlam.1, hb'⟩).filter_mono
    (nhdsWithin_mono _ Ioo_subset_Ioi_self)] with ε hε
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hε (add_nonneg (norm_nonneg f) (norm_nonneg f)))
  apply dist_integral_map_le (volume : Measure M.Ω) f
    (measurable_measurableFredholmFiniteModeVector M ρ lam ε s modes)
    (measurable_paperFredholmFiniteModeVector M ρ lam ε s modes)
  intro ω hω
  exact (ite_eq_left (not_not.mp hω)).symm

end

end Anderson4D
