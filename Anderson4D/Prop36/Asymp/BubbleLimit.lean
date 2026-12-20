module

public import Anderson4D.Prop36.Asymp.BubbleAverage

@[expose] public section

/-!
# Concentration of the two-edge bubble and its Fourier limit

In relative coordinates `p = (z,u,v)`, with base point `t`, the two paths
have slot positions `(t, t-z)` and `(t-u, t-z-v)`. The measure here is the
product of three paper measures. Integrating the base point and the four
external legs gives the continuous test function `bubbleModes`.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Filter Topology Set

abbrev BubbleCoords := T4 × T4 × T4

/-- Joint reference measure of the relative coordinates. -/
def bubbleMeasure : Measure BubbleCoords :=
  paperMeasure.prod (paperMeasure.prod paperMeasure)

variable (ρ : SmoothCutoff) {ε : ℝ}

/-- Two Green edges and the two paired offset densities. -/
def bubbleKernel (ε : ℝ) (p : BubbleCoords) : ℝ :=
  (ρ.etaEpsT4 ε p.2.1 * ρ.etaEpsT4 ε p.2.2) *
    (greenFn p.1 * greenFn (p.2.2 - (p.2.1 - p.1)))

lemma bubbleKernel_nonneg (ε : ℝ) (p : BubbleCoords) : 0 ≤ bubbleKernel ρ ε p :=
  mul_nonneg (mul_nonneg (ρ.etaEpsT4_nonneg _ _) (ρ.etaEpsT4_nonneg _ _))
    (mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _))

private lemma greenPair_section (z : T4) :
    Integrable (fun q : T4 × T4 => greenFn z * greenFn (q.2 - (q.1 - z)))
        (paperMeasure.prod paperMeasure) ∧
    (∫ q : T4 × T4, greenFn z * greenFn (q.2 - (q.1 - z))
      ∂(paperMeasure.prod paperMeasure)) = paperMeasure.real univ * greenFn z := by
  have hi : Integrable (fun q : T4 × T4 => greenFn (q.2 - (q.1 - z)))
      (paperMeasure.prod paperMeasure) := by
    have hm : Measurable (fun q : T4 × T4 => greenFn (q.2 - (q.1 - z))) :=
      measurable_greenFn.comp (measurable_snd.sub (measurable_fst.sub measurable_const))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun u => integrable_greenFn_sub (u - z), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (greenFn_nonneg _), integral_greenFn_sub]
    exact integrable_const _
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_prod _ hi]
  simp only [integral_greenFn_sub, integral_const, smul_eq_mul, one_mul, mul_comm]

private lemma etaPair_bound (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, ∀ u v, ‖ρ.etaEpsT4 ε u * ρ.etaEpsT4 ε v‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  refine ⟨(ε⁻¹ ^ dim * B) * (ε⁻¹ ^ dim * B), fun u v => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (ρ.etaEpsT4_nonneg _ _) (ρ.etaEpsT4_nonneg _ _))]
  exact mul_le_mul (h hε hε1 _) (h hε hε1 _) (ρ.etaEpsT4_nonneg _ _) (by positivity)

lemma integrable_bubbleKernel (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (bubbleKernel ρ ε) bubbleMeasure := by
  have hi : Integrable (fun p : BubbleCoords =>
      greenFn p.1 * greenFn (p.2.2 - (p.2.1 - p.1))) bubbleMeasure := by
    have hm : Measurable (fun p : BubbleCoords =>
        greenFn p.1 * greenFn (p.2.2 - (p.2.1 - p.1))) :=
      (measurable_greenFn.comp measurable_fst).mul (measurable_greenFn.comp
        ((measurable_snd.comp measurable_snd).sub
        ((measurable_fst.comp measurable_snd).sub measurable_fst)))
    unfold bubbleMeasure
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun z => (greenPair_section z).1, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _)),
      fun z => (greenPair_section z).2]
    exact integrable_greenFn_paper.const_mul _
  obtain ⟨C, hC⟩ := etaPair_bound ρ hε hε1
  exact hi.bdd_mul (((ρ.measurable_etaEpsT4 ε).comp (measurable_fst.comp measurable_snd)).mul
    ((ρ.measurable_etaEpsT4 ε).comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun p => hC p.2.1 p.2.2)

/-- Marginal in the inter-slot displacement. -/
theorem integral_bubbleKernel_fst (hε : 0 < ε) (hε1 : ε ≤ 1) (S : Set T4) :
    ∫ p in S ×ˢ (univ : Set (T4 × T4)), bubbleKernel ρ ε p ∂bubbleMeasure =
      ∫ z in S, bubbleDensity ρ ε z ∂paperMeasure := by
  unfold bubbleMeasure
  rw [setIntegral_prod _ (integrable_bubbleKernel ρ hε hε1).integrableOn]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [setIntegral_univ]
  obtain ⟨C, hC⟩ := etaPair_bound ρ hε hε1
  have hi : Integrable (fun q : T4 × T4 => bubbleKernel ρ ε (z, q))
      (paperMeasure.prod paperMeasure) :=
    (greenPair_section z).1.bdd_mul (((ρ.measurable_etaEpsT4 ε).comp measurable_fst).mul
      ((ρ.measurable_etaEpsT4 ε).comp measurable_snd)).aestronglyMeasurable
      (.of_forall fun q => hC q.1 q.2)
  rw [integral_prod _ hi]
  simp only [bubbleKernel, bubbleDensity, etaAvg, mul_assoc, integral_const_mul]

lemma integral_bubbleKernel (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ p, bubbleKernel ρ ε p ∂bubbleMeasure = ∫ z, bubbleDensity ρ ε z ∂paperMeasure := by
  simpa using integral_bubbleKernel_fst ρ hε hε1 univ

/-- The unnormalized mass outside a small box is bounded as ε tends to zero.
Inside the box, the oscillation of a continuous weight is arbitrarily small. -/
lemma bubble_test_error {F : BubbleCoords → ℂ} (hF : Continuous F) (h0 : F 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ p, bubbleKernel ρ ε p • F p ∂bubbleMeasure‖ ≤
        δ * (∫ z, bubbleDensity ρ ε z ∂paperMeasure) + D := by
  obtain ⟨r, hr, hosc⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 0)) δ hδ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hM0 := (norm_nonneg _).trans (hM 0 (mem_univ _))
  have hb := half_pos hr
  obtain ⟨C, hC⟩ := exists_bubbleDensity_outer_bound ρ hb
  refine ⟨M * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_smallScale_le (div_pos hb (bubbleCut_pos ρ))] with ε he hε1 hc
  have hε : 0 < ε := he
  have hcut := (le_div_iff₀' (bubbleCut_pos ρ)).mp hc
  let S := {z : T4 | radius z ≤ r / 2}ᶜ
  let T : Set BubbleCoords := S ×ˢ univ
  have hm : MeasurableSet T := (measurable_radius measurableSet_Iic).compl.prod MeasurableSet.univ
  have hi := integrable_bubbleKernel ρ hε hε1
  have h1 := hi.const_mul δ
  have h2 := (hi.indicator hm).const_mul M
  have hbound (p : BubbleCoords) :
      ‖bubbleKernel ρ ε p • F p‖ ≤
      δ * bubbleKernel ρ ε p + M * T.indicator (bubbleKernel ρ ε) p := by
    have hp := bubbleKernel_nonneg ρ ε p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, mul_comm]
    by_cases ht : p ∈ T
    · rw [indicator_of_mem ht]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
        (hM _ (mem_univ _)) hp)
    rw [indicator_of_notMem ht, mul_zero, add_zero]
    by_cases hk : bubbleKernel ρ ε p = 0
    · simp [hk]
    have hη := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1)
    have hu := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hη.1
    have hv := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hη.2
    have hz : radius p.1 ≤ r / 2 := by
      by_contra h
      exact ht ⟨h, mem_univ _⟩
    have hn : dist p 0 < r := by
      rw [dist_zero_right]
      change max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) < r
      unfold bubbleCut at hcut
      exact max_lt ((norm_le_radius _).trans_lt (hz.trans_lt (half_lt_self hr)))
        (max_lt (by linarith) (by linarith))
    have ho := hosc hn
    rw [h0, dist_zero_right] at ho
    exact mul_le_mul_of_nonneg_right ho.le hp
  apply (norm_integral_le_of_norm_le (h1.add h2) (.of_forall hbound)).trans
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_indicator hm,
    integral_bubbleKernel ρ hε hε1, integral_bubbleKernel_fst ρ hε hε1 S]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC hε hε1 hcut) hM0)

lemma tendsto_bubble_test_zero {F : BubbleCoords → ℂ} (hF : Continuous F) (h0 : F 0 = 0) :
    Tendsto (fun ε => |log ε|⁻¹ • ∫ p, bubbleKernel ρ ε p • F p ∂bubbleMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let c := 1 / (8 * π ^ 2)
  have hc : 0 < c := by unfold c; positivity
  let δ := η / (c + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D, hd⟩ := bubble_test_error ρ hF h0 hδ
  have hsmall : δ * c + 0 < η := by
    rw [add_zero]
    calc
      _ < δ * (c + 1) := mul_lt_mul_of_pos_left (lt_add_one c) hδ
      _ = η := div_mul_cancel₀ _ (by positivity)
  have he := ((tendsto_bubbleDensity_mass ρ).const_mul δ).add
    (tendsto_const_div_abs_log_nhdsGT_zero D)
  filter_upwards [hd, eventually_abs_log_pos, he.eventually (gt_mem_nhds hsmall)]
    with ε herr hlog hlt
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog),
    ← div_eq_inv_mul]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right herr hlog.le)
  rw [add_div, mul_div_assoc]
  exact hlt

/-- Weak concentration of the normalized joint kernel at the triple origin. -/
theorem tendsto_bubble_test {F : BubbleCoords → ℂ} (hF : Continuous F) :
    Tendsto (fun ε => |log ε|⁻¹ • ∫ p, bubbleKernel ρ ε p • F p ∂bubbleMeasure)
      (𝓝[>] 0) (𝓝 ((1 / (8 * π ^ 2) : ℝ) • F 0)) := by
  have he := tendsto_bubble_test_zero ρ (hF.sub (continuous_const (y := F 0))) (sub_self _)
  have h := he.add ((tendsto_bubbleDensity_mass ρ).smul_const (F 0))
  rw [zero_add] at h
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε hε1
  have hi := integrable_bubbleKernel ρ hε hε1
  have hiF : Integrable (fun p => bubbleKernel ρ ε p • F p) bubbleMeasure :=
    hi.smul_bdd M hF.aestronglyMeasurable (.of_forall fun p => hM p (mem_univ _))
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub hiF (hi.smul_const (F 0)), integral_smul_const,
    integral_bubbleKernel ρ hε hε1, smul_sub, smul_smul, div_eq_inv_mul, sub_add_cancel]

/-- Four external modes integrated over the base point. -/
def bubbleModes (α β γ δ : Z4) (p : BubbleCoords) : ℂ :=
  ∫ t, (translatedGreenMode α t * translatedGreenMode β (t - p.1)) *
    (translatedGreenMode γ (t - p.2.1) * translatedGreenMode δ (t - p.1 - p.2.2)) ∂paperMeasure

lemma continuous_bubbleModes (α β γ δ : Z4) : Continuous (bubbleModes α β γ δ) := by
  have hc (k : Z4) : Continuous (translatedGreenMode k) := by
    simp_rw [show translatedGreenMode k = fun z =>
      charT4 k z * (greenModeWeight k : ℂ) from funext (translatedGreenMode_eq k)]
    exact (continuous_charT4 k).mul continuous_const
  let f := fun (p : BubbleCoords) (t : T4) =>
    (translatedGreenMode α t * translatedGreenMode β (t - p.1)) *
    (translatedGreenMode γ (t - p.2.1) * translatedGreenMode δ (t - p.1 - p.2.2))
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := paperMeasure) hf isCompact_univ
  simp only [setIntegral_univ] at h
  exact h

lemma bubbleModes_zero (α β γ δ : Z4) :
    bubbleModes α β γ δ 0 = fourPointHCoeff α β γ δ := by
  rw [fourPointHCoeff_eq_profileGram]
  simp only [bubbleModes, Prod.fst_zero, Prod.snd_zero, sub_zero,
    fourPointModeProfile_eq_mul_translated]

/-- Two-chain, two-edge limit in relative coordinates with all four modes. -/
theorem tendsto_bubble_modes (α β γ δ : Z4) :
    Tendsto (fun ε => |log ε|⁻¹ • ∫ p,
      bubbleKernel ρ ε p • bubbleModes α β γ δ p ∂bubbleMeasure)
      (𝓝[>] 0) (𝓝 ((1 / (8 * π ^ 2) : ℝ) • fourPointHCoeff α β γ δ)) := by
  rw [← bubbleModes_zero]
  exact tendsto_bubble_test ρ (continuous_bubbleModes α β γ δ)

end

end Anderson4D.Prop36
