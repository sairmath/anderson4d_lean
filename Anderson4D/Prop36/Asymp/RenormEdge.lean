module

public import Anderson4D.DetParametrix.Paper41_Renorm.R322Taylor
public import Anderson4D.Prop36.Asymp.BubbleAverage
public import Anderson4D.Continuum.CellSingular

@[expose] public section

/-!
# The outgoing Green difference of an extracted block

Write `u = left - right` for the endpoint displacement and `q = left - next`.
After integrating the interior of the block, the outgoing edge is
`∫ J(u) (G(q-u) - G(q)) du` with no coupling factors. A moment of order
`d = 0` or `2` and a pointwise decay estimate of order `4+d` give decay of
order `2+d` for this edge. We keep the cancellation inside the integral.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

-- Extract.WeightedEdge opens the original Taylor namespace. Re-export the
-- ported R-322 definitions so both estimates use the same remainder.
namespace RenormTaylor

export Anderson4D (greenGradientCLM reductionRegionOneKernel reductionRegionOneKernel_memE
  r322GreenRemainder abs_r322GreenRemainder_le_of_reductionRegion_one)

end RenormTaylor

noncomputable section

open MeasureTheory Real

/-- Integrated outgoing difference, in the orientation of `diffFactor`. -/
def renormEdge (J : T4 → ℝ) (q : T4) : ℝ :=
  ∫ u, J u * (greenFn (q - u) - greenFn q) ∂paperMeasure

lemma diffFactor_displacement {m : ℕ} (xt : Fin (m + 2) → T4) (p : Fin m × Fin m) :
    let l := xt (varIdx p.1)
    let r := xt (varIdx p.2)
    let y := xt ⟨p.2.val + 2, by omega⟩
    diffFactor xt p = greenFn (l - y - (l - r)) - greenFn (l - y) := by
  dsimp [diffFactor]
  rw [show xt (varIdx p.1) - _ - (xt (varIdx p.1) - xt (varIdx p.2)) =
    xt (varIdx p.2) - xt ⟨p.2.val + 2, by omega⟩ by abel]

lemma measurable_renormEdge {J : T4 → ℝ} (hJ : Measurable J) :
    Measurable (renormEdge J) :=
  ((hJ.comp measurable_snd).mul
    ((measurable_greenFn.comp (measurable_fst.sub measurable_snd)).sub
      (measurable_greenFn.comp measurable_fst))).stronglyMeasurable.integral_prod_right.measurable

/-- Unnormalized estimates on a block before the outgoing edge. -/
structure BlockMoment (J : T4 → ℝ) (d : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  decay : ∀ u : T4, ‖u‖ ^ (4 + d) * |J u| ≤ A
  integrable : Integrable (fun u => ‖u‖ ^ d * |J u|) paperMeasure
  mass : (∫ u, ‖u‖ ^ d * |J u| ∂paperMeasure) ≤ A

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

private def smallGreen (r : ℝ) := {z : T4 | radius z ≤ r}.indicator greenFn

private lemma smallGreen_nonneg (r : ℝ) (v : T4) : 0 ≤ smallGreen r v :=
  Set.indicator_nonneg (fun _ _ => greenFn_nonneg _) _

private lemma smallGreen_mass : ∃ B : ℝ, 0 < B ∧ ∀ q : T4, q ≠ 0 →
    Integrable (fun u => smallGreen ‖q‖ (u - q)) paperMeasure ∧
      (∫ u, smallGreen ‖q‖ (u - q) ∂paperMeasure) ≤ B * ‖q‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_green_ball_bound
  refine ⟨B, hB, fun q hq => ?_⟩
  have hs : MeasurableSet {z : T4 | radius z ≤ ‖q‖} := measurable_radius measurableSet_Iic
  have hm := measurePreserving_sub_paper q
  refine ⟨(hm.integrable_comp (measurable_greenFn.indicator hs).aestronglyMeasurable).mpr
      (integrable_greenFn_paper.indicator hs), ?_⟩
  rw [hm.integral_comp (hm.measurable.measurableEmbedding
      (fun _ _ heq => sub_left_inj.mp heq)) (smallGreen ‖q‖), smallGreen, integral_indicator hs]
  exact hb _ (norm_pos_iff.mpr hq)

private lemma taylor_point {q : T4} (hq : q ≠ 0) (u : T4) (h : 2 * ‖u‖ ≤ ‖q‖) :
    |greenFn (q - u) - greenFn q + correction q u| ≤
      (6144 * greenLocalHessSingularBound * 4) * ‖q‖⁻¹ ^ 4 * ‖u‖ ^ 2 := by
  rw [show greenFn (q - u) - greenFn q + correction q u = -r322GreenRemainder q u by
        rw [correction, ite_eq_left h, r322GreenRemainder]; ring, abs_neg]
  have hH := greenLocalHessSingularBound_nonneg
  have hb : invSqKer q ≤ ‖q‖⁻¹ ^ 2 := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hq) 2) (sq_norm_le_torusDistSq q)
  refine (abs_r322GreenRemainder_le_of_reductionRegion_one q u h hq).trans ?_
  calc
    _ ≤ 6144 * greenLocalHessSingularBound * (‖q‖⁻¹ ^ 2) ^ 2 * (4 * ‖u‖ ^ 2) := by
      have := invSqKer_nonneg q
      have := torusDistSq_nonneg u
      gcongr
      exact torusDistSq_le_four_mul_sq_norm u
    _ = _ := by ring

private lemma crude_point {C : ℝ} (hC : 0 < C)
    (hG : ∀ z : T4, z ≠ 0 → |greenFn z| ≤ C * ‖z‖⁻¹ ^ 2)
    {q : T4} (hq : q ≠ 0) (u : T4) :
    |greenFn (q - u) - greenFn q| ≤
      5 * C * ‖q‖⁻¹ ^ 2 + smallGreen ‖q‖ (u - q) := by
  have h1 := hG q hq
  apply (abs_sub _ _).trans
  by_cases h : 2 * ‖q - u‖ ≤ ‖q‖
  · have hm : u - q ∈ {z : T4 | radius z ≤ ‖q‖} := by
      apply (radius_le_two_norm _).trans
      rwa [norm_sub_rev]
    rw [smallGreen, Set.indicator_of_mem hm, ← greenFn_memE.neg_invariant (u - q),
      neg_sub, abs_of_nonneg (greenFn_nonneg _)]
    linarith [show 0 ≤ C * ‖q‖⁻¹ ^ 2 by positivity]
  · have hp := norm_pos_iff.mpr hq
    have hu : ‖q‖ / 2 ≤ ‖q - u‖ := by linarith
    have hg : |greenFn (q - u)| ≤ C * (‖q‖ / 2)⁻¹ ^ 2 := by
      apply (hG _ (norm_pos_iff.mp ((half_pos hp).trans_le hu))).trans
      gcongr
    rw [inv_div, div_eq_mul_inv] at hg
    linarith [smallGreen_nonneg ‖q‖ (u - q)]

private lemma pointwise_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ}, d = 0 ∨ d = 2 → ∀ {J : T4 → ℝ} {A : ℝ},
      BlockMoment J d A → ∀ {q : T4}, q ≠ 0 → ∀ u : T4,
      |J u * (greenFn (q - u) - greenFn q + correction q u)| ≤
        K * ‖q‖⁻¹ ^ (2 + d) * (‖u‖ ^ d * |J u|) +
        (64 * A * ‖q‖⁻¹ ^ (4 + d)) * smallGreen ‖q‖ (u - q) := by
  obtain ⟨C, hC, hG⟩ := exists_greenFn_norm_bound
  let T := 6144 * greenLocalHessSingularBound * 4
  have hT : 0 ≤ T := by unfold T; have := greenLocalHessSingularBound_nonneg; positivity
  let K := T + 20 * C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro d hd J A hJ q hq u
  have hp := norm_pos_iff.mpr hq
  have hA := hJ.nonneg
  have hS := smallGreen_nonneg ‖q‖ (u - q)
  rw [abs_mul, ← mul_assoc (K * _), mul_comm |J u|]
  by_cases h : 2 * ‖u‖ ≤ ‖q‖
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (taylor_point hq u h).trans
    have hTK : T ≤ K := by unfold K; linarith
    change T * _ * _ ≤ _
    rcases hd with rfl | rfl
    · calc
        _ ≤ K * ‖q‖⁻¹ ^ 4 * ‖q‖ ^ 2 := by gcongr; linarith [norm_nonneg u]
        _ = _ := by norm_num; field_simp
    · gcongr
  · rw [correction, ite_eq_right h, add_zero]
    have hu : ‖q‖ ≤ 2 * ‖u‖ := le_of_not_ge h
    have hl : 5 * C * ‖q‖⁻¹ ^ 2 ≤ K * ‖q‖⁻¹ ^ (2 + d) * ‖u‖ ^ d := by
      rcases hd with rfl | rfl
      · norm_num
        gcongr
        unfold K; linarith
      · calc
          _ = 20 * C * ‖q‖⁻¹ ^ 4 * (‖q‖ / 2) ^ 2 := by field_simp; ring
          _ ≤ _ := by
            gcongr
            · unfold K; linarith
            · linarith
    have hj : |J u| ≤ 64 * A * ‖q‖⁻¹ ^ (4 + d) := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ |J u| * (2 * ‖u‖) ^ (4 + d) := by gcongr
        _ = (2 : ℝ) ^ (4 + d) * (‖u‖ ^ (4 + d) * |J u|) := by rw [mul_pow]; ring
        _ ≤ 64 * A := by
          apply mul_le_mul _ (hJ.decay u) (by positivity) (by norm_num)
          rcases hd with rfl | rfl <;> norm_num
    refine (mul_le_mul_of_nonneg_right (crude_point hC hG hq u) (abs_nonneg (J u))).trans ?_
    rw [add_mul, mul_comm (smallGreen _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hj hS)

/-- The same constant works for the mass estimate at small distances and
the second-moment estimate outside the block. The uncorrected integrand is
integrable for every nonzero outgoing displacement. -/
theorem exists_renormEdge_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ}, d = 0 ∨ d = 2 → ∀ {J : T4 → ℝ} {A : ℝ},
      Measurable J → MemEClassT4 J → Integrable J paperMeasure → BlockMoment J d A →
      ∀ {q : T4}, q ≠ 0 →
      Integrable (fun u => J u * (greenFn (q - u) - greenFn q)) paperMeasure ∧
      |renormEdge J q| ≤ K * A * ‖q‖⁻¹ ^ (2 + d) := by
  obtain ⟨K, hK, hb⟩ := pointwise_bound
  obtain ⟨B, hB, hs⟩ := smallGreen_mass
  refine ⟨K + 64 * B, by positivity, ?_⟩
  intro d hd J A hJ hE hi hm q hq
  have hp := norm_pos_iff.mpr hq
  have hA := hm.nonneg
  obtain ⟨hic, hc⟩ := correction_integral hJ hE hi q
  obtain ⟨his, hsm⟩ := hs q hq
  have hi₁ := hm.integrable.const_mul (K * ‖q‖⁻¹ ^ (2 + d))
  have hi₂ := his.const_mul (64 * A * ‖q‖⁻¹ ^ (4 + d))
  let f := fun u => J u * (greenFn (q - u) - greenFn q + correction q u)
  have hf : Measurable f := hJ.mul (((measurable_greenFn.comp
    (measurable_const.sub measurable_id)).sub measurable_const).add (measurable_correction q))
  have hpt : ∀ᵐ u ∂paperMeasure, ‖f u‖ ≤
      K * ‖q‖⁻¹ ^ (2 + d) * (‖u‖ ^ d * |J u|) +
        (64 * A * ‖q‖⁻¹ ^ (4 + d)) * smallGreen ‖q‖ (u - q) := by
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact hb hd hm hq u
  have hfint := (hi₁.add hi₂).mono' hf.aestronglyMeasurable hpt
  have hfsub : (fun u => J u * (greenFn (q - u) - greenFn q)) =
      f - (fun u => J u * correction q u) := by
    funext u
    simp [f, mul_add]
  refine ⟨hfsub.symm ▸ hfint.sub hic, ?_⟩
  rw [renormEdge, hfsub, integral_sub' hfint hic, hc, sub_zero, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi₁.add hi₂) hpt).trans
  rw [integral_add' hi₁ hi₂, integral_const_mul, integral_const_mul]
  calc
    _ ≤ K * ‖q‖⁻¹ ^ (2 + d) * A + (64 * A * ‖q‖⁻¹ ^ (4 + d)) * (B * ‖q‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hm.mass (by positivity))
        (mul_le_mul_of_nonneg_left hsm (by positivity))
    _ = _ := by
      rw [show 4 + d = 2 + d + 2 by omega, pow_add _ (2 + d)]
      field_simp

end

end Anderson4D.Prop36
