module

public import Anderson4D.Prop36.Asymp.RenormMultiplier

@[expose] public section

/-!
# Successive insertions on the same edge

An earlier extraction may have already modified the incoming kernel.
We propagate its inverse-square bound in position space and its Green
multiplier bound in frequency space. Only the first estimate needs the
logarithm from the absolute mass of the integrated outgoing difference.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

variable {F H J : T4 → ℝ}

lemma measurable_edgeConv (hH : Measurable H) (hF : Measurable F) :
    Measurable (edgeConv H F) :=
  ((hH.comp measurable_snd).mul (hF.comp
    (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right.measurable

lemma edgeConv_memE (hH : MemEClassT4 H) (hF : MemEClassT4 F) :
    MemEClassT4 (edgeConv H F) := by
  apply memE_of_invariant
  intro e he hs hf x
  unfold edgeConv
  rw [← he.integral_comp' (fun q => H q * F (e x - q))]
  simp only [← hs, hf _ hH, hf _ hF]

private def movingPole (x q : T4) : ℝ :=
  {z : T4 | torusDistSq z ≤ ‖x‖ ^ 2}.indicator invSqKer (q - x)

private lemma movingPole_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ x : T4, x ≠ 0 →
      Integrable (movingPole x) paperMeasure ∧
      (∫ q, movingPole x q ∂paperMeasure) ≤ D * ‖x‖ ^ 2 := by
  obtain ⟨D, hD, hd⟩ := setIntegral_invSqKer_ball_le
  refine ⟨D, hD, fun x hx => ?_⟩
  let S := {z : T4 | torusDistSq z ≤ ‖x‖ ^ 2}
  have hS : MeasurableSet S := measurable_torusDistSq measurableSet_Iic
  have hm := measurePreserving_sub_paper x
  refine ⟨(hm.integrable_comp (measurable_invSqKer.indicator hS).aestronglyMeasurable).mpr
    (integrable_invSqKer.indicator hS), ?_⟩
  unfold movingPole
  rw [hm.integral_comp (hm.measurable.measurableEmbedding
      (fun _ _ heq => sub_left_inj.mp heq)) (S.indicator invSqKer), integral_indicator hS]
  exact hd _ (norm_pos_iff.mpr hx)

private lemma insert_point {A B : ℝ} (hB : 0 ≤ B) (hH : BlockMoment H 0 A)
    (hf : ∀ z : T4, z ≠ 0 → |F z| ≤ B * invSqKer z)
    {x : T4} (hx : x ≠ 0) (q : T4) (hq : q ≠ x) :
    ‖H q * F (x - q)‖ ≤
      (4 * B * ‖x‖⁻¹ ^ 2) * |H q| + (16 * A * B * ‖x‖⁻¹ ^ 4) * movingPole x q := by
  have hp := norm_pos_iff.mpr hx
  have hxq := sub_ne_zero.mpr (Ne.symm hq)
  have hA := hH.nonneg
  rw [Real.norm_eq_abs, abs_mul]
  apply (mul_le_mul_of_nonneg_left (hf _ hxq) (abs_nonneg (H q))).trans
  by_cases h : 2 * ‖x - q‖ ≤ ‖x‖
  · apply le_add_of_nonneg_of_le (by positivity)
    have hq' : ‖x‖ / 2 ≤ ‖q‖ := by
      have := norm_add_le (x - q) q
      rw [sub_add_cancel] at this
      linarith
    have hh : |H q| ≤ 16 * A * ‖x‖⁻¹ ^ 4 := by
      calc
        _ ≤ A / (‖x‖ / 2) ^ 4 := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' 4)
            (abs_nonneg _)).trans (hH.decay q)
        _ = _ := by field_simp; norm_num
    have hs : q - x ∈ {z : T4 | torusDistSq z ≤ ‖x‖ ^ 2} := by
      apply (torusDistSq_le_four_mul_sq_norm _).trans
      rw [norm_sub_rev]
      nlinarith [pow_le_pow_left₀ (by positivity) h 2]
    rw [movingPole, Set.indicator_of_mem hs, invSqKer_sub_comm q x]
    exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hB
      (invSqKer_nonneg _))).trans_eq (by ring)
  · have hm : 0 ≤ movingPole x q := Set.indicator_nonneg (fun _ _ => invSqKer_nonneg _) _
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm |H q|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have ht : (‖x‖ / 2) ^ 2 ≤ torusDistSq (x - q) :=
      (pow_le_pow_left₀ (by positivity) (show ‖x‖ / 2 ≤ ‖x - q‖ by linarith) 2).trans
        (sq_norm_le_torusDistSq _)
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ht) hB).trans_eq (by field_simp; norm_num)

/-- Composition works also for absolute majorants and arbitrary signs on the
incoming edge. The section is integrable at every nonzero displacement. -/
theorem exists_edgeConv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {F H : T4 → ℝ} {A B : ℝ}, 0 ≤ B →
      Measurable F → Measurable H → BlockMoment H 0 A →
      (∀ z : T4, z ≠ 0 → |F z| ≤ B * invSqKer z) → ∀ x : T4, x ≠ 0 →
      Integrable (fun q => H q * F (x - q)) paperMeasure ∧
      (∫ q, |H q * F (x - q)| ∂paperMeasure) ≤ C * A * B * invSqKer x := by
  obtain ⟨D, hD, hd⟩ := movingPole_mass
  refine ⟨4 * (4 + 16 * D), by positivity, ?_⟩
  intro F H A B hB hF hH hm hf x hx
  have hp := norm_pos_iff.mpr hx
  have hA := hm.nonneg
  obtain ⟨hi, hb⟩ := hd x hx
  have hi₁ := (hm.integrable_zero hH).abs.const_mul (4 * B * ‖x‖⁻¹ ^ 2)
  have hi₂ := hi.const_mul (16 * A * B * ‖x‖⁻¹ ^ 4)
  have hpt : ∀ᵐ q ∂paperMeasure, ‖H q * F (x - q)‖ ≤
      (4 * B * ‖x‖⁻¹ ^ 2) * |H q| + (16 * A * B * ‖x‖⁻¹ ^ 4) * movingPole x q := by
    have hn : ∀ᵐ q ∂paperMeasure, q ≠ x := compl_mem_ae_iff.mpr (paperMeasure_singleton x)
    exact hn.mono (insert_point hB hm hf hx)
  have hInt := (hi₁.add hi₂).mono'
    (hH.mul (hF.comp (measurable_const.sub measurable_id))).aestronglyMeasurable hpt
  refine ⟨hInt, ?_⟩
  simp_rw [← Real.norm_eq_abs]
  apply (integral_mono_ae hInt.norm (hi₁.add hi₂) hpt).trans
  have hmass : (∫ q, |H q| ∂paperMeasure) ≤ A := by
    simpa only [pow_zero, one_mul] using hm.mass
  rw [integral_add' hi₁ hi₂, integral_const_mul, integral_const_mul]
  calc
    _ ≤ (4 * B * ‖x‖⁻¹ ^ 2) * A + (16 * A * B * ‖x‖⁻¹ ^ 4) * (D * ‖x‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = (4 + 16 * D) * A * B * ‖x‖⁻¹ ^ 2 := by field_simp
    _ ≤ (4 + 16 * D) * A * B * (4 * invSqKer x) :=
      mul_le_mul_of_nonneg_left (norm_inv_sq_le_invSqKer hx) (by positivity)
    _ = _ := by ring

/-- Bounds on an edge which can be used as input to the next insertion. -/
structure EdgeBounds (F : T4 → ℝ) (B D : ℝ) : Prop where
  nonneg : 0 ≤ B
  measurable : Measurable F
  symmetric : MemEClassT4 F
  integrable : Integrable F paperMeasure
  position : ∀ z : T4, z ≠ 0 → |F z| ≤ B * invSqKer z
  frequency : ∀ k : Z4, ‖edgeCoeff F k‖ ≤ D * greenModeWeight k

theorem exists_green_edgeBounds : ∃ B : ℝ, 0 < B ∧ EdgeBounds greenFn B 1 := by
  obtain ⟨B, hB, hb⟩ := greenFn_le
  refine ⟨B, hB, hB.le, measurable_greenFn, greenFn_memE, integrable_greenFn_paper, ?_, ?_⟩
  · intro u hu
    rw [abs_of_nonneg (greenFn_nonneg u), invSqKer, ← div_eq_mul_inv]
    exact hb u (mt (torusDistSq_eq_zero_iff _).mp hu)
  · intro k
    rw [edgeCoeff_green, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (greenModeWeight_nonneg _), one_mul]

/-- Iterate the insertion while keeping the improved Fourier bound. -/
theorem exists_insert_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {F J : T4 → ℝ} {ε A B D : ℝ}, 0 < ε → ε ≤ 1 →
      EdgeBounds F B D → Measurable J → MemEClassT4 J →
      BlockMoment J 0 (A * ε⁻¹ ^ 2) → BlockMoment J 2 A →
      EdgeBounds (edgeConv (renormEdge J) F) (C * A * B * (1 + |log ε|)) (2 * A * D) := by
  obtain ⟨C, hC, hc⟩ := exists_edgeConv_bound
  obtain ⟨K, hK, hk⟩ := exists_profile_of_moments
  obtain ⟨M, hM, hm⟩ := exists_renormEdge_mass
  refine ⟨C * M * K, by positivity, ?_⟩
  intro F J ε A B D hε hε1 hF hJ hE h0 h2
  have hi := h0.integrable_zero hJ
  have hA := h2.nonneg
  have hB := hF.nonneg
  have hR := measurable_renormEdge hJ
  refine ⟨by positivity, measurable_edgeConv hR hF.measurable,
    edgeConv_memE (renormEdge_memE hE) hF.symmetric,
    integrable_edgeConv (integrable_renormEdge hi) hF.integrable, ?_, ?_⟩
  · intro x hx
    have ha := hm hε hε1 (hk hJ hE h0 h2)
    have hb := hc hB hF.measurable hR ha hF.position x hx
    exact abs_integral_le_integral_abs.trans (hb.2.trans_eq (by ring))
  · intro k
    apply (norm_edgeCoeff_insert_le hF.integrable hi hE h2 k).trans
    rw [mul_assoc (2 * A)]
    exact mul_le_mul_of_nonneg_left (hF.frequency k) (by positivity)

variable (ρ : SmoothCutoff)

/-- The serial word `aabb` modifies the incoming Green kernel twice. Neither
pair costs a log in Fourier space. -/
theorem exists_serialPair_bounds :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      EdgeBounds (edgeConv (renormEdge (pairBlock ρ ε)) (collapsedGreen (pairBlock ρ ε)))
        (B * (1 + |log ε|) ^ 2) D := by
  obtain ⟨G, hG, hg⟩ := exists_green_edgeBounds
  obtain ⟨C, hC, hc⟩ := exists_insert_bounds
  obtain ⟨A, hA, ha⟩ := exists_pairBlock_moments ρ
  refine ⟨C * A * (C * A * G), 2 * A * (2 * A * 1), by positivity, by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨h0, h2⟩ := ha hε hε1
  have hm : Measurable (pairBlock ρ ε) := measurable_greenFn.mul (ρ.measurable_etaEpsT4 ε)
  have he : MemEClassT4 (pairBlock ρ ε) := greenFn_memE.mul (ρ.etaEpsT4_memE ε)
  have h₁ := hc hε hε1 hg hm he h0 h2
  have h₂ := hc hε hε1 h₁ hm he h0 h2
  rw [show C * A * (C * A * G * (1 + |log ε|)) * (1 + |log ε|) =
    C * A * (C * A * G) * (1 + |log ε|) ^ 2 by ring] at h₂
  exact h₂

end

end Anderson4D.Prop36
