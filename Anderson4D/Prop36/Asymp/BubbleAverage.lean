module

public import Anderson4D.Prop36.Asymp.BubbleShell

@[expose] public section

/-!
# The two-edge bubble with both covariance edges

Use a relative displacement `z` on the first chain and offsets `u, v` from
the second chain to the first at the two matched pairs. The displacement
on the second chain is `v - (u - z)`. Both offsets are integrated against
the periodized covariance. The scale-`ε` ball has bounded contribution even
where the two Green singularities coincide.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Filter Topology

variable (ρ : SmoothCutoff) {ε : ℝ}

/-- Integration in a pair offset. -/
def etaAvg (ε : ℝ) (f : T4 → ℝ) : ℝ :=
  ∫ u, ρ.etaEpsT4 ε u * f u ∂paperMeasure

lemma measurable_etaAvg {X : Type*} [MeasurableSpace X] {f : X → T4 → ℝ}
    (hf : Measurable (fun p : X × T4 => f p.1 p.2)) :
    Measurable (fun x => etaAvg ρ ε (f x)) :=
  (((ρ.measurable_etaEpsT4 ε).comp measurable_snd).mul
    hf).stronglyMeasurable.integral_prod_right.measurable

lemma etaAvg_nonneg {f : T4 → ℝ} (hf : ∀ u, 0 ≤ f u) : 0 ≤ etaAvg ρ ε f :=
  integral_nonneg (fun u => mul_nonneg (ρ.etaEpsT4_nonneg _ u) (hf u))

lemma etaAvg_le (hε : 0 < ε) {f : T4 → ℝ} (hf : ∀ u, 0 ≤ f u) {D : ℝ}
    (h : ∀ u, ρ.etaEpsT4 ε u ≠ 0 → f u ≤ D) : etaAvg ρ ε f ≤ D := by
  have hi := (integrable_eta ρ hε).mul_const D
  refine (integral_mono_of_nonneg
    (.of_forall fun u => mul_nonneg (ρ.etaEpsT4_nonneg ε u) (hf u)) hi ?_).trans_eq ?_
  · filter_upwards with u
    by_cases hu : ρ.etaEpsT4 ε u = 0
    · simp [hu]
    · exact mul_le_mul_of_nonneg_left (h u hu) (ρ.etaEpsT4_nonneg ε u)
  · rw [integral_mul_const, integral_eta_eq_one ρ hε, one_mul]

lemma etaAvg_error (hε : 0 < ε) {f : T4 → ℝ} (hf : Measurable f) {c D : ℝ}
    (h : ∀ u, ρ.etaEpsT4 ε u ≠ 0 → |f u - c| ≤ D) :
    |etaAvg ρ ε f - c| ≤ D := by
  have hi := (integrable_eta ρ hε).mul_const D
  have hpt : ∀ᵐ u ∂paperMeasure, ‖ρ.etaEpsT4 ε u * (f u - c)‖ ≤ ρ.etaEpsT4 ε u * D := by
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.etaEpsT4_nonneg ε u)]
    by_cases hu : ρ.etaEpsT4 ε u = 0
    · simp [hu]
    · exact mul_le_mul_of_nonneg_left (h u hu) (ρ.etaEpsT4_nonneg ε u)
  have hdiff := hi.mono'
    ((ρ.measurable_etaEpsT4 ε).mul (hf.sub measurable_const)).aestronglyMeasurable hpt
  have hc := (integrable_eta ρ hε).mul_const c
  have hf' : Integrable (fun u => ρ.etaEpsT4 ε u * f u) paperMeasure := by
    refine (hdiff.add hc).congr (.of_forall fun u => ?_)
    change ρ.etaEpsT4 ε u * (f u - c) + ρ.etaEpsT4 ε u * c = _
    rw [mul_sub, sub_add_cancel]
  have hbound := norm_integral_le_of_norm_le hi hpt
  simp_rw [mul_sub] at hbound
  rw [integral_sub hf' hc, integral_mul_const, integral_mul_const,
    integral_eta_eq_one ρ hε, one_mul, one_mul, Real.norm_eq_abs] at hbound
  exact hbound

/-- Green mass inside a ball is quadratic in the radius. -/
theorem exists_green_ball_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r →
      ∫ z in {z : T4 | radius z ≤ r}, greenFn z ∂paperMeasure ≤ K * r ^ 2 := by
  obtain ⟨C, hC, hG⟩ := greenFn_le
  obtain ⟨B, hB, hball⟩ := setIntegral_invSqKer_ball_le
  have hne : ∀ᵐ z ∂paperMeasure, z ≠ 0 := by
    have h : ∀ᵐ x ∂(volume.restrict principalCube), x ≠ torusLift 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    filter_upwards [measurePreserving_torusLift.quasiMeasurePreserving.ae h] with z hz
    exact fun he => hz (congrArg _ he)
  refine ⟨C * B, by positivity, fun r hr => ?_⟩
  have hs : {z : T4 | radius z ≤ r} = {z : T4 | torusDistSq z ≤ r ^ 2} := by
    ext z
    exact Real.sqrt_le_iff.trans (and_iff_right hr.le)
  rw [hs]
  apply (integral_mono_ae integrable_greenFn_paper.integrableOn
    (integrable_invSqKer.const_mul C).integrableOn ?_).trans
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hball r hr) hC.le
  · filter_upwards [ae_restrict_of_ae hne] with z hz
    simpa only [div_eq_mul_inv, invSqKer] using hG z (mt (torusDistSq_eq_zero_iff z).mp hz)

/-- Smoothing just one end of a Green edge caps it at order `ε⁻²`, uniformly
in the displacement of the other end. -/
theorem exists_etaAvg_green_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ y : T4,
      etaAvg ρ ε (fun v => greenFn (v - y)) ≤ K * ε⁻¹ ^ 2 := by
  obtain ⟨C, hC, hG⟩ := greenFn_le
  obtain ⟨B, hB, hb⟩ := exists_green_ball_bound
  obtain ⟨E, hE, he⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  refine ⟨E * B + C, by positivity, ?_⟩
  intro ε hε hε1 y
  let S := {z : T4 | radius z ≤ ε}
  have hS : MeasurableSet S := measurable_radius measurableSet_Iic
  have hm := measurePreserving_sub_paper y
  have hball := (hm.integrable_comp
    (measurable_greenFn.indicator hS).aestronglyMeasurable).mpr
      (integrable_greenFn_paper.indicator hS)
  change Integrable (fun v => S.indicator greenFn (v - y)) paperMeasure at hball
  have hi := hball.const_mul (ε⁻¹ ^ 4 * E)
  have hj := (integrable_eta ρ hε).mul_const (C * ε⁻¹ ^ 2)
  unfold etaAvg
  apply (integral_mono_of_nonneg
    (.of_forall fun v => mul_nonneg (ρ.etaEpsT4_nonneg _ v) (greenFn_nonneg _))
    (hi.add hj) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_mul_const, integral_eta_eq_one ρ hε,
      one_mul, hm.integral_comp (hm.measurable.measurableEmbedding
        (fun _ _ heq => sub_left_inj.mp heq)) (S.indicator greenFn), integral_indicator hS]
    calc
      _ ≤ (ε⁻¹ ^ 4 * E) * (B * ε ^ 2) + C * ε⁻¹ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hb ε hε) (by positivity)) le_rfl
      _ = _ := by field_simp
  · filter_upwards with v
    simp only [Pi.add_apply]
    have hη := ρ.etaEpsT4_nonneg ε v
    by_cases hv : v - y ∈ S
    · rw [Set.indicator_of_mem hv]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (he hε hε1 v) (greenFn_nonneg _)) (by positivity)
    · rw [Set.indicator_of_notMem hv, mul_zero, zero_add]
      have hfar : ε < radius (v - y) := lt_of_not_ge hv
      have hs : ε ^ 2 ≤ torusDistSq (v - y) := by
        rw [← radius_sq]
        exact pow_le_pow_left₀ hε.le hfar.le 2
      apply mul_le_mul_of_nonneg_left _ hη
      rw [inv_pow, ← div_eq_mul_inv]
      exact (hG _ ((pow_pos hε 2).trans_le hs).ne').trans
        (div_le_div_of_nonneg_left hC.le (pow_pos hε 2) hs)

/-- Offset-averaged bubble at a fixed first-chain displacement. -/
def bubbleDensity (ε : ℝ) (z : T4) : ℝ :=
  etaAvg ρ ε fun u => etaAvg ρ ε fun v => greenFn z * greenFn (v - (u - z))

lemma bubbleDensity_nonneg (ε : ℝ) (z : T4) : 0 ≤ bubbleDensity ρ ε z :=
  etaAvg_nonneg ρ fun _ => etaAvg_nonneg ρ fun _ =>
    mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _)

lemma measurable_bubbleDensity (ε : ℝ) : Measurable (bubbleDensity ρ ε) := by
  unfold bubbleDensity
  apply measurable_etaAvg
  apply measurable_etaAvg
  exact (measurable_greenFn.comp (measurable_fst.comp measurable_fst)).mul
    (measurable_greenFn.comp (measurable_snd.sub
      ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst))))

theorem exists_bubbleDensity_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ z : T4,
      bubbleDensity ρ ε z ≤ K * ε⁻¹ ^ 2 * greenFn z := by
  obtain ⟨K, hK, h⟩ := exists_etaAvg_green_bound ρ
  refine ⟨K, hK, ?_⟩
  intro ε hε hε1 z
  refine etaAvg_le ρ hε (fun _ => etaAvg_nonneg ρ fun _ =>
    mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _)) fun u _ => ?_
  have heq : etaAvg ρ ε (fun v => greenFn z * greenFn (v - (u - z))) =
      etaAvg ρ ε (fun v => greenFn (v - (u - z))) * greenFn z := by
    unfold etaAvg
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  rw [heq]
  exact mul_le_mul_of_nonneg_right (h hε hε1 _) (greenFn_nonneg _)

lemma integrable_bubbleDensity (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (bubbleDensity ρ ε) paperMeasure := by
  obtain ⟨K, _, h⟩ := exists_bubbleDensity_bound ρ
  refine (integrable_greenFn_paper.const_mul (K * ε⁻¹ ^ 2)).mono'
    (measurable_bubbleDensity ρ ε).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (bubbleDensity_nonneg _ _ _)]
  exact h hε hε1 z

/-- Inner cutoff in units of `ε` ensuring that the relative shift is at most
one half. Both covariance radii and the two norm conversions are included. -/
def bubbleCut : ℝ := 16 * ρ.radius

lemma bubbleCut_pos : 0 < bubbleCut ρ := mul_pos (by norm_num) ρ.radius_pos

lemma bubble_shift_le (hε : 0 < ε) (z : T4) {u v : T4}
    (hu : ρ.etaEpsT4 ε u ≠ 0) (hv : ρ.etaEpsT4 ε v ≠ 0) :
    radius (z - (v - (u - z))) ≤ bubbleCut ρ * ε / 2 := by
  rw [show z - (v - (u - z)) = u - v by abel]
  apply (radius_le_two_norm _).trans
  unfold bubbleCut
  linarith [norm_sub_le u v, ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hu,
    ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hv]

theorem exists_bubbleDensity_shell_bound :
    ∃ C : ℝ, ∀ {ε b : ℝ}, 0 < ε → bubbleCut ρ * ε ≤ b → b < π →
      |(∫ z in shell (bubbleCut ρ * ε) b, bubbleDensity ρ ε z ∂paperMeasure) -
        log (b / (bubbleCut ρ * ε)) / (8 * π ^ 2)| ≤ C := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_bubble_error
  refine ⟨A * (2 * π ^ 2 * π) + B * (2 * π ^ 2), ?_⟩
  intro ε b hε hab hb
  have ha := mul_pos (bubbleCut_pos ρ) hε
  refine (shell_error_bound ha hab hb hA.le hB.le
    (measurable_bubbleDensity ρ ε) ?_).2
  intro z hz
  unfold bubbleDensity
  refine etaAvg_error ρ hε (measurable_etaAvg ρ ?_) fun u hu =>
    etaAvg_error ρ hε ?_ fun v hv => ?_
  · exact measurable_const.mul (measurable_greenFn.comp
      (measurable_snd.sub (measurable_fst.sub measurable_const)))
  · exact measurable_const.mul (measurable_greenFn.comp (measurable_id.sub measurable_const))
  · apply (h z _ _ (ne_zero_of_mem_shell ha hz) (bubble_shift_le ρ hε z hu hv)
      (by linarith [show bubbleCut ρ * ε < radius z from hz.1])).trans
    have := radius_nonneg z
    gcongr
    linarith

theorem exists_bubbleDensity_inner_bound :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∫ z in {z : T4 | radius z ≤ bubbleCut ρ * ε}, bubbleDensity ρ ε z ∂paperMeasure ≤ C := by
  obtain ⟨K, hK, h⟩ := exists_bubbleDensity_bound ρ
  obtain ⟨B, _, hb⟩ := exists_green_ball_bound
  refine ⟨K * B * bubbleCut ρ ^ 2, ?_⟩
  intro ε hε hε1
  apply (integral_mono_ae (integrable_bubbleDensity ρ hε hε1).integrableOn
    (integrable_greenFn_paper.const_mul (K * ε⁻¹ ^ 2)).integrableOn
    (.of_forall (h hε hε1))).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hb _ (mul_pos (bubbleCut_pos ρ) hε))
    (by positivity : 0 ≤ K * ε⁻¹ ^ 2)).trans_eq
  field_simp

/-- The mass outside any fixed neighborhood stays bounded. -/
theorem exists_bubbleDensity_outer_bound {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → bubbleCut ρ * ε ≤ b →
      ∫ z in {z : T4 | radius z ≤ b}ᶜ, bubbleDensity ρ ε z ∂paperMeasure ≤ C := by
  obtain ⟨C, hC, hG⟩ := greenFn_le
  let D := C / (b / 2) ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, ?_⟩
  intro ε hε hε1 he
  apply (integral_mono_ae (integrable_bubbleDensity ρ hε hε1).integrableOn
    (integrable_greenFn_paper.mul_const D).integrableOn ?_).trans
  · rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (setIntegral_le_integral integrable_greenFn_paper
      (.of_forall greenFn_nonneg)) hD.le).trans_eq (by rw [integral_greenFn_paper, one_mul])
  · filter_upwards [ae_restrict_mem (measurable_radius (measurableSet_Iic (a := b))).compl]
      with z hz
    have hz' : b < radius z := lt_of_not_ge hz
    refine etaAvg_le ρ hε (fun _ => etaAvg_nonneg ρ fun _ =>
      mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _)) fun u hu =>
        etaAvg_le ρ hε (fun _ => mul_nonneg (greenFn_nonneg _) (greenFn_nonneg _)) fun v hv => ?_
    apply mul_le_mul_of_nonneg_left _ (greenFn_nonneg z)
    have hdist := (abs_radius_sub_le _ _).trans (bubble_shift_le ρ hε z hu hv)
    have hr : b / 2 ≤ radius (v - (u - z)) := by linarith [(abs_le.mp hdist).2]
    have hsq : (b / 2) ^ 2 ≤ torusDistSq (v - (u - z)) := by
      rw [← radius_sq]
      exact pow_le_pow_left₀ (half_pos hb).le hr 2
    exact (hG _ ((pow_pos (half_pos hb) 2).trans_le hsq).ne').trans
      (div_le_div_of_nonneg_left hC.le (pow_pos (half_pos hb) 2) hsq)

/-- Full mass of the mollified bubble, including the inner and outer regions. -/
theorem tendsto_bubbleDensity_mass :
    Tendsto (fun ε => (∫ z, bubbleDensity ρ ε z ∂paperMeasure) / |log ε|)
      (𝓝[>] 0) (𝓝 (1 / (8 * π ^ 2))) := by
  obtain ⟨D, hd⟩ := exists_bubbleDensity_shell_bound ρ
  obtain ⟨I, hi⟩ := exists_bubbleDensity_inner_bound ρ
  obtain ⟨O, ho⟩ := exists_bubbleDensity_outer_bound ρ zero_lt_one
  have hc := bubbleCut_pos ρ
  apply tendsto_bubble_of_error (D := D + I + O) hc zero_lt_one
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_smallScale_le (div_pos zero_lt_one hc)] with ε he hε1 hcut
  have hε : 0 < ε := he
  have hab := (le_div_iff₀' hc).mp hcut
  have h := hd hε hab (by linarith [Real.pi_gt_three])
  have hf := integrable_bubbleDensity ρ hε hε1
  let S := {z : T4 | radius z ≤ bubbleCut ρ * ε}
  let T := {z : T4 | radius z ≤ 1}
  have hS : MeasurableSet S := measurable_radius measurableSet_Iic
  have hT : MeasurableSet T := measurable_radius measurableSet_Iic
  have hsub : S ⊆ T := fun _ hz => le_trans hz hab
  have hst : shell (bubbleCut ρ * ε) 1 = T \ S := by
    ext z
    exact show _ ∧ _ ↔ _ ∧ ¬ _ from and_comm.trans (and_congr_right fun _ => not_le.symm)
  rw [hst, setIntegral_sdiff hS hf.integrableOn hsub] at h
  rw [← integral_add_compl hT hf]
  have hinner : 0 ≤ ∫ z in S, bubbleDensity ρ ε z ∂paperMeasure :=
    integral_nonneg (bubbleDensity_nonneg ρ ε)
  have houter : 0 ≤ ∫ z in Tᶜ, bubbleDensity ρ ε z ∂paperMeasure :=
    integral_nonneg (bubbleDensity_nonneg ρ ε)
  have hi' : (∫ z in S, bubbleDensity ρ ε z ∂paperMeasure) ≤ I := hi hε hε1
  have ho' : (∫ z in Tᶜ, bubbleDensity ρ ε z ∂paperMeasure) ≤ O := ho hε hε1 hab
  rw [abs_le] at h ⊢
  constructor <;> linarith

end

end Anderson4D.Prop36
