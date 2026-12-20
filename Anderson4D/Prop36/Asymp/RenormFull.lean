module

public import Anderson4D.Prop36.Asymp.RenormDeficit

@[expose] public section

/-!
# The terminal edge when no slots survive

An entire single chain can collapse to one translation invariant kernel
between the two external points. The only root then contributes the paper
volume, and the external frequencies must sum to zero.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology Real

/-- The two external integrations after a complete collapse. -/
def fullEdgeIntegral (a b : Z4) (F : T4 → ℝ) : ℂ :=
  ∫ x, ∫ y, charT4 a x * charT4 b y * (F (x - y) : ℂ) ∂paperMeasure ∂paperMeasure

theorem fullEdgeIntegral_eq (a b : Z4) (F : T4 → ℝ) :
    fullEdgeIntegral a b F =
      (if a + b = 0 then (((2 * π) ^ dim : ℝ) : ℂ) else 0) * edgeCoeff F (-b) := by
  have hc (z : T4) : charT4 b (-z) = charT4 (-b) z := by
    unfold charT4
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, Pi.neg_apply, Pi.neg_apply,
      smul_neg, neg_smul]
  rw [← integral_charT4_paper, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [edgeCoeff, paperFourierCoeff, ← integral_const_mul]
  have hn : MeasurePreserving (MeasurableEquiv.neg T4) paperMeasure paperMeasure := by
    rw [paperMeasure_eq_volume]
    exact measurePreserving_pi
      (fun _ : Fin dim => (volume : Measure (AddCircle (2 * π))))
      (fun _ : Fin dim => (volume : Measure (AddCircle (2 * π))))
      (f := fun _ u => -u) fun _ => Measure.measurePreserving_neg _
  have hm := hn.comp (measurePreserving_sub_paper x)
  refine Eq.trans ?_ (hm.integral_comp (hm.measurable.measurableEmbedding
    ((MeasurableEquiv.neg T4).injective.comp (fun _ _ h => sub_left_inj.mp h)))
    (fun z => charT4 (a + b) x * (charT4 (-b) z * (F z : ℂ))))
  apply integral_congr_ae
  filter_upwards with y
  change _ = charT4 (a + b) x * (charT4 (-b) (-(y - x)) * (F (-(y - x)) : ℂ))
  rw [neg_sub, charT4_add, ← hc, mul_assoc (charT4 a x) (charT4 b x), ← mul_assoc (charT4 b x),
    ← charT4_point_add, ← sub_eq_add_neg, sub_sub_cancel, mul_assoc]

theorem scaledSpatial_of_fullEdge {ρ : SmoothCutoff} {m : Fin 1 → ℕ}
    (u : Fin 1 → Z4 × Z4) (Γ : ChainDiagram m) {F : ℝ → T4 → ℝ} {d : ℕ}
    (hf : FrequencyGrowth F d) (hd : 2 * d < m 0 - 1)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), diagramValue ρ ε m u Γ =
      fullEdgeIntegral (u 0).1 (u 0).2 (F ε)) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD, hb⟩ := hf
  let c : ℂ := if (u 0).1 + (u 0).2 = 0 then (((2 * π) ^ dim : ℝ) : ℂ) else 0
  let q := -(u 0).2
  apply scaledSpatial_tendsto_zero (z := d) (C := ‖c‖ * D * 2 ^ d * greenModeWeight q)
    (by simpa using hd)
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_one_le_abs_log, heq] with ε he he' hl heq'
  rw [heq', fullEdgeIntegral_eq, norm_mul]
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |log ε|)
    (show 1 + |log ε| ≤ 2 * |log ε| by linarith) d
  apply (mul_le_mul_of_nonneg_left ((hb he he').2 q) (norm_nonneg c)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD.le)
      (greenModeWeight_nonneg q)) (norm_nonneg c)).trans_eq
  rw [mul_pow]
  ring

end

end Anderson4D.Prop36
