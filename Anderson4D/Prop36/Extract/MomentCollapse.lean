module

public import Anderson4D.Prop36.Extract.WeightedEdge
public import Anderson4D.Prop36.Extract.Compression

@[expose] public section

/-!
# Collapse controlled by the integrated second moment

A polynomial inverse-square bound supplies the cutoff in the critical
potential estimate. The sharper second moment supplies its coefficient.
After convolution with the incoming edge, the two endpoint distances
in the triangle inequality give potentials centered at zero and at x.
-/

set_option warningAsError true
set_option maxHeartbeats 1100000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Real Filter

attribute [local instance] volume_neg

theorem coarse_integrable {J : T4 → ℝ} {B : ℝ} (hm : Measurable J)
    (hj : ∀ u, u ≠ 0 → |J u| ≤ B * invSqKer u) :
    Integrable J paperMeasure ∧ Integrable (radialWeight J) paperMeasure := by
  have hn : ∀ᵐ u : T4 ∂paperMeasure, u ≠ 0 := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
  constructor
  · refine (integrable_invSqKer.const_mul B).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hn] with u hu
    rw [Real.norm_eq_abs]
    exact hj u hu
  · refine (integrable_const B).mono'
      (measurable_torusDistSq.mul hm.abs).aestronglyMeasurable ?_
    filter_upwards [hn] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (radialWeight_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (hj u hu) (torusDistSq_nonneg _)).trans
      (by rw [mul_left_comm, dist_mul_inv u hu, mul_one])

theorem collapsed_eq {H J : T4 → ℝ} {x : T4} (hi : Integrable (collapsed H J x) twoPoints) :
    (∫ p, collapsed H J x p ∂twoPoints) =
      ∫ q, H (x - q) * renormEdge J q ∂paperMeasure := by
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  unfold renormEdge
  rw [paperMeasure_eq_volume, ← integral_sub_left_eq_self (fun w => collapsed H J x (q, w))
    volume q, ← integral_const_mul]
  simp only [collapsed, sub_sub_cancel, mul_assoc]

private theorem incoming_point {H R : T4 → ℝ} (hh : UnitKernel H)
    (x q : T4) (hq : q ≠ 0) :
    ‖torusDistSq x * (H (x - q) * R q)‖ ≤
      8 * (invSqKer (x - q) * radialWeight R q + invSqKer (0 - q) * radialWeight R q) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (torusDistSq_nonneg _),
    zero_sub, invSqKer_neg, radialWeight]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh.2 _) (abs_nonneg _))
    (torusDistSq_nonneg x)).trans
  apply (mul_le_mul_of_nonneg_right (dist_sq_triangle x q)
    (mul_nonneg (invSqKer_nonneg _) (abs_nonneg _))).trans
  calc
    _ = 8 * (invSqKer (x - q) * (torusDistSq q * |R q|) +
          (torusDistSq (x - q) * invSqKer (x - q)) * |R q|) := by ring
    _ ≤ _ := by
      rw [← mul_assoc (invSqKer q), mul_comm (invSqKer q), dist_mul_inv q hq]
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (cancel_pole _) (abs_nonneg _)) _) (by norm_num)

theorem collapse_of_moment :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ A : ℝ} {J : T4 → ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ A →
      RealInput J → (∀ u : T4, u ≠ 0 → |J u| ≤ A * δ⁻¹ ^ 2 * invSqKer u) →
      (∫ u, radialWeight J u ∂paperMeasure) ≤ A →
      ∀ {H : T4 → ℝ}, UnitKernel H → ∀ {x : T4}, x ≠ 0 →
      Integrable (collapsed H J x) twoPoints →
        |∫ p, collapsed H J x p ∂twoPoints| ≤ K * A * (1 + |log δ|) * invSqKer x := by
  obtain ⟨C, hc, h⟩ := potential_bound
  obtain ⟨D, hd, hD⟩ := edge_coarse
  obtain ⟨E, he, hE⟩ := edge_second
  refine ⟨16 * C * (D + E), by positivity, ?_⟩
  intro δ A J hδ hδ' ha hm hj hb H hh x hx hi
  obtain ⟨hiJ, hw⟩ := coarse_integrable hm.1 hj
  have hn : ∀ᵐ q : T4 ∂paperMeasure, q ≠ 0 := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
  have h₁ : ∀ᵐ q ∂paperMeasure, radialWeight (renormEdge J) q ≤
      (D + E) * A * δ⁻¹ ^ 2 := by
    filter_upwards [hn] with q hq
    apply (hD (by positivity) hj q hq).trans
    rw [mul_assoc (D + E)]
    gcongr
    linarith
  have h₂ : ∀ᵐ q ∂paperMeasure, radialWeight (renormEdge J) q ≤
      (D + E) * (A * invSqKer q + edgeConv (radialWeight J) invSqKer q) := by
    filter_upwards [hE hm.1 hm.2 hiJ hw hb] with q hq
    exact hq.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd.le)
      (add_nonneg (mul_nonneg ha (invSqKer_nonneg _))
        (integral_nonneg fun _ => mul_nonneg (radialWeight_nonneg _ _) (invSqKer_nonneg _))))
  have ht := h hδ hδ' ha (add_pos hd he).le (radialWeight_nonneg J) hw hb
    (radialWeight_nonneg _) h₁ h₂
  obtain ⟨f, hf, hfx, hfm⟩ := ht x
  obtain ⟨g, hg, hg0, hgm⟩ := ht 0
  apply pole_le hx
  rw [collapsed_eq hi, ← abs_of_nonneg (torusDistSq_nonneg x), ← abs_mul, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.add hg).const_mul 8) ?_).trans ?_
  · filter_upwards [hn, hfx, hg0] with q hq hq' hq''
    exact (incoming_point hh x q hq).trans
      (mul_le_mul_of_nonneg_left (add_le_add hq' hq'') (by norm_num))
  · rw [integral_const_mul, integral_add' hf hg]
    exact (mul_le_mul_of_nonneg_left (add_le_add hfm hgm) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq
      (by ring)

end

end Anderson4D.Prop36.Extract
