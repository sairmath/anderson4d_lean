module

public import Anderson4D.Prop36.Asymp.ClusterDiameter
public import Anderson4D.Prop36.Asymp.SectorReduction

@[expose] public section

/-!
# Concentration of the normalized admissible weight

On every fixed small neighbourhood of the diagonal the total weight has
order at most L^(v−1). The complement costs at least one logarithm. Thus
a continuous test function vanishing on the full diagonal contributes
zero to the leading asymptotics, regardless of the number of histories.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (ρ : SmoothCutoff)

/-- All internal factors of the diagram after exterior integration. -/
def slotWeightFn (ε : ℝ) (w : Slot m → T4) : ℂ := greenProduct Γ w * etaProduct ρ ε Γ w

lemma measurable_slotWeightFn (ε : ℝ) : Measurable (slotWeightFn Γ ρ ε) := by
  unfold slotWeightFn
  simp_rw [etaProduct_eq_vertices, greenProduct]
  refine Measurable.mul ?_ ?_
  · exact Finset.measurable_prod _ fun s _ =>
      (measurable_greenFn.comp (by fun_prop : Measurable fun w : Slot m → T4 =>
        w s - w (ChainDiagram.nextSlot s))).complex_ofReal
  · exact Finset.measurable_prod _ fun s _ =>
      ((ρ.measurable_etaEpsT4 ε).comp
        (by fun_prop : Measurable fun w : Slot m → T4 => w s - w (Γ.partner s))).complex_ofReal

lemma integrable_slotWeightFn (hΓ : Γ.Admissible) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (slotWeightFn Γ ρ ε) := by
  obtain ⟨A, hA, hb⟩ := exists_slot_majorant Γ ρ
  exact (integrable_twoKindMajorant _ _ _ (slot_ne Γ) (slotGraph_uv Γ)
    (slotGraph_ir Γ hΓ) (zero_lt_one.trans_le hA) hε).mono'
    (measurable_slotWeightFn Γ ρ ε).aestronglyMeasurable (hb ε hε hε1)

variable [Nonempty (Slot m)]

lemma exists_slotMajorant_bound (hΓ : Γ.Admissible) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ w, slotMajorant Γ A ε w) ≤ C * |Real.log ε| ^ (Γ.vertices.card - 1) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_twoKindMajorant_le _ _ _
    (slot_ne Γ) (slotGraph_uv Γ) (slotGraph_ir Γ hΓ) A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_one_le_abs_log,
    eventually_smallScale_le (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hL hε2
  have hA0 := zero_lt_one.trans_le hA
  have hh := h ε hε hε2
  rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos (show 0 < ε from hε).le
    (by linarith))] at hh
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun w => twoKindMajorant_nonneg hA0.le w)
    (measurable_twoKindMajorant A ε).aestronglyMeasurable]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (slotExponent_le Γ)) hC)

lemma small_off_badCover {F : (Slot m → T4) → ℂ} (hF : Continuous F)
    (hz : ∀ z, F (fun _ => z) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Δ : ℕ, ∀ N w, w ∉ collisionSet → w ∉ badCover Γ N Δ → ‖F w‖ ≤ δ := by
  obtain ⟨s, hs, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) δ hδ
  let d := Fintype.card (Slot m) - 1
  obtain ⟨k, hk⟩ := exists_scale_succ_lt (div_pos hs (by positivity : (0 : ℝ) < 3 ^ d))
  obtain ⟨a⟩ := ‹Nonempty (Slot m)›
  refine ⟨k + 1, fun N w hw hb => ?_⟩
  have hd : dist w (fun _ => w a) < s :=
    (dist_pi_lt_iff hs).mpr fun x => (dist_le_of_not_bad Γ hw hb x a).trans_lt
      ((lt_div_iff₀' (by positivity : (0 : ℝ) < 3 ^ d)).mp hk)
  have h := hcont hd
  rw [hz, dist_zero_right] at h
  exact h.le

theorem diagonal_error_bound (hΓ : Γ.Admissible) {F : (Slot m → T4) → ℂ}
    (hF : Continuous F) (hz : ∀ z, F (fun _ => z) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ w, F w * slotWeightFn Γ ρ ε w‖ ≤
        δ * C * |Real.log ε| ^ (Γ.vertices.card - 1) +
          D * |Real.log ε| ^ (Γ.vertices.card - 2) := by
  obtain ⟨A, hA, hb⟩ := exists_slot_majorant Γ ρ
  obtain ⟨C, hC, h⟩ := exists_slotMajorant_bound Γ hΓ hA
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_univ _))
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨Δ, hΔ⟩ := small_off_badCover Γ hF hz hδ
  refine ⟨M * (badSectorConst Γ A Δ * (5 / Real.log 2) ^ (Γ.vertices.card - 2)), ?_⟩
  filter_upwards [self_mem_nhdsWithin, h,
    eventually_smallScale_le (show (0 : ℝ) < 1 / 2 by norm_num)] with ε he htot hε2
  have hε : 0 < ε := he
  have hA0 := zero_lt_one.trans_le hA
  let S := badCover Γ (etaCut A ε) Δ
  have hS : MeasurableSet S := measurableSet_badCover Γ _ _
  have hi : Integrable (slotMajorant Γ A ε) := integrable_twoKindMajorant _ _ _
    (slot_ne Γ) (slotGraph_uv Γ) (slotGraph_ir Γ hΓ) hA0 hε
  have hn : ∀ᵐ w : Slot m → T4, w ∉ collisionSet := ae_iff.mpr (by
    simpa only [not_not, Set.ofPred_mem_eq] using (volume_collisionSet (V := Slot m)))
  refine (norm_integral_le_of_norm_le
    ((hi.const_mul δ).add ((hi.indicator hS).const_mul M)) ?_).trans ?_
  · filter_upwards [hn, hb ε hε (by linarith)] with w hw hw'
    have hnn : 0 ≤ slotMajorant Γ A ε w := twoKindMajorant_nonneg hA0.le _
    rw [norm_mul, Pi.add_apply]
    by_cases hs : w ∈ S
    · rw [Set.indicator_of_mem hs]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul (hM _ (Set.mem_univ _)) hw' (norm_nonneg _) hM0)
    · rw [Set.indicator_of_notMem hs, mul_zero, add_zero]
      exact mul_le_mul (hΔ _ w hw hs) hw' (norm_nonneg _) hδ.le
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul δ) ((hi.indicator hS).const_mul M), integral_const_mul,
      integral_const_mul, integral_indicator hS, mul_assoc δ C, mul_assoc M]
    exact add_le_add (mul_le_mul_of_nonneg_left htot hδ.le)
      (mul_le_mul_of_nonneg_left (integral_badCover_le Γ hΓ hA hε hε2 Δ) hM0)

theorem tendsto_diagonal_error (hΓ : Γ.Admissible) (hv : 2 ≤ Γ.vertices.card)
    {F : (Slot m → T4) → ℂ} (hF : Continuous F) (hz : ∀ z, F (fun _ => z) = 0) :
    Tendsto (fun ε => (↑|Real.log ε| : ℂ)⁻¹ ^ (Γ.vertices.card - 1) *
      ∫ w, F w * slotWeightFn Γ ρ ε w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := diagonal_error_bound Γ ρ hΓ hF hz
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := η / (C + 1)
  have hd : 0 < δ := div_pos hη (by positivity)
  obtain ⟨D, hD⟩ := h δ hd
  have hlt : δ * C + 0 < η := by
    rw [add_zero]
    exact (mul_lt_mul_of_pos_left (lt_add_one C) hd).trans_eq (div_mul_cancel₀ _ (by positivity))
  have ht := (tendsto_const_nhds (x := δ * C)).add (tendsto_const_div_abs_log_nhdsGT_zero D)
  filter_upwards [eventually_abs_log_pos, hD, ht.eventually (gt_mem_nhds hlt)] with ε hL he hsmall
  rw [dist_zero_right, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_abs, inv_pow, inv_mul_lt_iff₀ (by positivity)]
  refine he.trans_lt (lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left
    (show δ * C + D / |Real.log ε| < η from hsmall) (by positivity)))
  rw [mul_add, mul_comm _ (δ * C), show Γ.vertices.card - 1 = Γ.vertices.card - 2 + 1 by omega,
    pow_succ, mul_assoc _ |Real.log ε| (D / _), mul_div_cancel₀ _ hL.ne', mul_comm D]

end

end Anderson4D.Prop36
