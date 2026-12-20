module

public import Anderson4D.Prop36.Extract.Critical
public import Anderson4D.Prop36.Extract.TwoPoles

@[expose] public section

/-!
# Weighted estimates on the outgoing Green difference

The source is the second absolute moment density of a signed block.
Taylor cancellation controls the part close to zero. On the complement
the displaced Green pole is kept inside the convolution with the source.
A separate estimate with a polynomial loss controls the very small scales.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Real RenormTaylor

def radialWeight (J : T4 → ℝ) (u : T4) : ℝ := torusDistSq u * |J u|

theorem radialWeight_nonneg (J : T4 → ℝ) (u : T4) : 0 ≤ radialWeight J u :=
  mul_nonneg (torusDistSq_nonneg _) (abs_nonneg _)

theorem green_pole :
    ∃ G : ℝ, 0 < G ∧ ∀ z : T4, z ≠ 0 → |greenFn z| ≤ G * invSqKer z := by
  obtain ⟨G, hg, h⟩ := greenFn_le
  refine ⟨G, hg, fun z hz => ?_⟩
  rw [abs_of_nonneg (greenFn_nonneg _), invSqKer, ← div_eq_mul_inv]
  exact h z (mt (torusDistSq_eq_zero_iff z).mp hz)

-- The local correction and its vanishing integral follow RenormEdge.
private def correction (q u : T4) : ℝ :=
  if 2 * ‖u‖ ≤ ‖q‖ then torusLinearTerm (greenGradientCLM (torusLift q)) u else 0

private lemma measurable_correction (q : T4) : Measurable (correction q) :=
  ((greenGradientCLM (torusLift q)).continuous.measurable.comp measurable_torusLift).ite
    (measurableSet_le (measurable_const.mul measurable_norm) measurable_const) measurable_const

private lemma lift_le_pi (u : T4) (i : Fin dim) : ‖torusLift u i‖ ≤ π := by
  obtain ⟨hl, hr⟩ := torusLift_mem_Ico u i
  exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hl, hr.le⟩)

private lemma correction_integral {J : T4 → ℝ} (hJ : Measurable J)
    (hE : MemEClassT4 J) (hi : Integrable J paperMeasure) (q : T4) :
    Integrable (fun u => J u * correction q u) paperMeasure ∧
    (∫ u, J u * correction q u ∂paperMeasure) = 0 := by
  let D := greenGradientCLM (torusLift q)
  constructor
  · refine (hi.norm.mul_const (‖D‖ * π)).mono'
      (hJ.mul (measurable_correction q)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold correction
    split
    · exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg pi_pos.le).mpr (lift_le_pi u)) (norm_nonneg _))
    · rw [norm_zero]; positivity
  · have he : (fun u => J u * correction q u) =
        fun u => reductionRegionOneKernel q J u * torusLinearTerm D u := by
      funext u
      simp [correction, reductionRegionOneKernel, D, mul_ite, ite_mul]
    rw [he]
    apply eClass_linear_moment_eq_zero (reductionRegionOneKernel_memE hE q)
    intro i
    have hm : Measurable (reductionRegionOneKernel q J) :=
      hJ.ite (measurableSet_le (measurable_const.mul measurable_norm) measurable_const)
        measurable_const
    refine (hi.norm.mul_const π).mono'
      (hm.mul ((measurable_pi_apply i).comp measurable_torusLift)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul]
    apply mul_le_mul _ (lift_le_pi u i) (norm_nonneg _) (norm_nonneg _)
    unfold reductionRegionOneKernel
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

private lemma corrected_estimate :
    ∃ D : ℝ, 0 < D ∧ ∀ q : T4, q ≠ 0 → ∀ u : T4, u ≠ q →
      torusDistSq q * |greenFn (q - u) - greenFn q + correction q u| ≤
        D * torusDistSq u * (invSqKer q + invSqKer (q - u)) := by
  obtain ⟨G, hg, h⟩ := green_pole
  let T := 6144 * greenLocalHessSingularBound
  have ht : 0 ≤ T := mul_nonneg (by norm_num) greenLocalHessSingularBound_nonneg
  refine ⟨T + 16 * G, by positivity, ?_⟩
  intro q hq u hu
  have hp := invSqKer_nonneg q
  have hp' := invSqKer_nonneg (q - u)
  have hs := torusDistSq_nonneg u
  have hq' := torusDistSq_nonneg q
  by_cases hr : 2 * ‖u‖ ≤ ‖q‖
  · rw [show greenFn (q - u) - greenFn q + correction q u = -r322GreenRemainder q u by
        rw [correction, ite_eq_left hr, r322GreenRemainder]; ring, abs_neg]
    apply (mul_le_mul_of_nonneg_left
      (abs_r322GreenRemainder_le_of_reductionRegion_one q u hr hq) hq').trans
    calc
      _ = T * torusDistSq u * invSqKer q := by
        change torusDistSq q * (T * _ * _) = _
        linear_combination T * torusDistSq u * invSqKer q * dist_mul_inv q hq
      _ ≤ _ := by gcongr <;> linarith
  · rw [correction, ite_eq_right hr, add_zero]
    have hl : torusDistSq q ≤ 16 * torusDistSq u := by
      nlinarith [torusDistSq_le_four_mul_sq_norm q, sq_norm_le_torusDistSq u,
        pow_le_pow_left₀ (norm_nonneg q) (le_of_not_ge hr) 2]
    calc
      _ ≤ 16 * torusDistSq u * (G * invSqKer (q - u) + G * invSqKer q) :=
        mul_le_mul hl ((abs_sub _ _).trans (add_le_add
          (h _ (sub_ne_zero.mpr hu.symm)) (h _ hq))) (abs_nonneg _) (by positivity)
      _ = 16 * G * torusDistSq u * (invSqKer q + invSqKer (q - u)) := by ring
      _ ≤ _ := by gcongr; linarith

theorem edge_second :
    ∃ D : ℝ, 0 < D ∧ ∀ {J : T4 → ℝ} {A : ℝ}, Measurable J → MemEClassT4 J →
      Integrable J paperMeasure → Integrable (radialWeight J) paperMeasure →
      (∫ u, radialWeight J u ∂paperMeasure) ≤ A →
      ∀ᵐ q ∂paperMeasure, radialWeight (renormEdge J) q ≤
        D * (A * invSqKer q + edgeConv (radialWeight J) invSqKer q) := by
  obtain ⟨D, hd, h⟩ := corrected_estimate
  refine ⟨D, hd, ?_⟩
  intro J A hm he hi hw ha
  have hn : ∀ᵐ q : T4 ∂paperMeasure, q ≠ 0 := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
  filter_upwards [hn, ae_edge_integrable hw integrable_invSqKer,
    (integrable_renormEdge_joint hi).prod_right_ae] with q hq hc hj
  obtain ⟨hic, hzero⟩ := correction_integral hm he hi q
  change Integrable (fun u => J u * (greenFn (q - u) - greenFn q)) paperMeasure at hj
  have hle : radialWeight (renormEdge J) q ≤
      ∫ u, D * (radialWeight J u * invSqKer q + radialWeight J u * invSqKer (q - u)) ∂paperMeasure := by
    rw [radialWeight, renormEdge, ← add_zero (∫ u, J u * _ ∂paperMeasure), ← hzero,
      ← integral_add hj hic, ← abs_of_nonneg (torusDistSq_nonneg q), ← abs_mul,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((hw.mul_const _).add hc).const_mul _) ?_
    have hu : ∀ᵐ u ∂paperMeasure, u ≠ q := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
    filter_upwards [hu] with u hu'
    rw [Real.norm_eq_abs, ← mul_add, abs_mul, abs_of_nonneg (torusDistSq_nonneg _), abs_mul]
    exact (by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (h q hq u hu') (abs_nonneg (J u))).trans_eq
        (by unfold radialWeight; ring))
  rw [integral_const_mul, integral_add (hw.mul_const _) hc, integral_mul_const] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right ha (invSqKer_nonneg _)) _) hd.le)

theorem edge_coarse :
    ∃ D : ℝ, 0 < D ∧ ∀ {J : T4 → ℝ} {B : ℝ}, 0 ≤ B →
      (∀ u : T4, u ≠ 0 → |J u| ≤ B * invSqKer u) →
      ∀ q : T4, q ≠ 0 → radialWeight (renormEdge J) q ≤ D * B := by
  obtain ⟨G, hg, h⟩ := green_pole
  have hm := invSqKerMass_nonneg
  refine ⟨G * (17 * invSqKerMass + 1), by positivity, ?_⟩
  intro J B hb hj q hq
  have hi := (((integrable_invSqKer_sub_left q).add integrable_invSqKer).const_mul 8).add
    integrable_invSqKer
  have hle : radialWeight (renormEdge J) q ≤
      ∫ u, B * G * (8 * (invSqKer (q - u) + invSqKer u) + invSqKer u) ∂paperMeasure := by
    rw [radialWeight, renormEdge, ← abs_of_nonneg (torusDistSq_nonneg q), ← abs_mul,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
    have hn (z : T4) : ∀ᵐ u ∂paperMeasure, u ≠ z := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
    filter_upwards [hn 0, hn q] with u hu hu'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusDistSq_nonneg _), abs_mul]
    have hp := invSqKer_nonneg u
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hj u hu)
      ((abs_sub _ _).trans (add_le_add (h _ (sub_ne_zero.mpr hu'.symm)) (h _ hq)))
      (abs_nonneg _) (by positivity)) (torusDistSq_nonneg q)).trans ?_
    calc
      _ = B * G * (torusDistSq q * (invSqKer u * invSqKer (q - u)) + invSqKer u) := by
        linear_combination B * G * invSqKer u * dist_mul_inv q hq
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (two_poles q u) _) (by positivity)
  apply hle.trans
  rw [integral_const_mul]
  have ht : Integrable (fun a => 8 * (invSqKer (q - a) + invSqKer a)) paperMeasure :=
    ((integrable_invSqKer_sub_left q).add
    integrable_invSqKer).const_mul 8
  rw [integral_add ht integrable_invSqKer, integral_const_mul,
    integral_add (integrable_invSqKer_sub_left q) integrable_invSqKer, integral_invSqKer_sub_left]
  unfold invSqKerMass
  linarith [mul_nonneg hg.le hb]

end

end Anderson4D.Prop36.Extract
