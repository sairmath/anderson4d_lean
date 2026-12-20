module

public import Anderson4D.Prop36.Asymp.RenormCrossing

@[expose] public section

/-!
# Outgoing difference of a primitive block of four slots

The regularized inverse cube has mass of order `ε⁻²` and second moment
of order `1 + |log ε|`. This transfers the pointwise estimate on the
crossing pairing to its signed outgoing edge and to its incoming convolution.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

private lemma regularized_decay {ε : ℝ} (hε : 0 < ε) (u : T4) :
    ‖u‖ ^ 4 * regularizedInvCube ε u ≤ ε⁻¹ ^ 2 ∧
    ‖u‖ ^ 6 * regularizedInvCube ε u ≤ 1 := by
  let r := torusDistSq u + ε ^ 2
  have hr : ε ^ 2 ≤ r := le_add_of_nonneg_left (torusDistSq_nonneg _)
  have hp := (pow_pos hε 2).trans_le hr
  have hs : ‖u‖ ^ 2 ≤ r := (sq_norm_le_torusDistSq u).trans
    (le_add_of_nonneg_right (sq_nonneg _))
  change ‖u‖ ^ 4 * r⁻¹ ^ 3 ≤ _ ∧ ‖u‖ ^ 6 * r⁻¹ ^ 3 ≤ _
  constructor
  · calc
      _ ≤ r ^ 2 * r⁻¹ ^ 3 := by
        rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring]
        gcongr
      _ = r⁻¹ := by field_simp
      _ ≤ _ := by rw [inv_pow]; exact inv_anti₀ (pow_pos hε 2) hr
  · calc
      _ ≤ r ^ 3 * r⁻¹ ^ 3 := by
        rw [show ‖u‖ ^ 6 = (‖u‖ ^ 2) ^ 3 by ring]
        gcongr
      _ = _ := by field_simp

/-- No logarithm for the mass, at most one for the second moment. -/
theorem exists_regularized_moments :
    ∃ A : ℝ, 0 < A ∧ ∀ {J : T4 → ℝ} {ε C : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ C →
      Measurable J → (∀ u : T4, u ≠ 0 → |J u| ≤ C * regularizedInvCube ε u) →
      BlockMoment J 0 (A * C * ε⁻¹ ^ 2) ∧ BlockMoment J 2 (A * C * (1 + |log ε|)) := by
  obtain ⟨B, hB, hb⟩ := integral_regularizedInvCube_le
  obtain ⟨D, hD, hd⟩ := exists_critical_moment
  let A := 1 + B + D
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro J ε C hε hε1 hC hm hj
  have h4 (u : T4) (hu : u ≠ 0) : ‖u‖ ^ 4 * |J u| ≤ C * ε⁻¹ ^ 2 := by
    apply (mul_le_mul_of_nonneg_left (hj u hu) (by positivity : 0 ≤ ‖u‖ ^ 4)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (regularized_decay hε u).1 hC
  have h6 (u : T4) (hu : u ≠ 0) : ‖u‖ ^ 6 * |J u| ≤ C := by
    apply (mul_le_mul_of_nonneg_left (hj u hu) (by positivity : 0 ≤ ‖u‖ ^ 6)).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hC (regularized_decay hε u).2
  constructor
  · apply BlockMoment.of_majorant hm (by positivity) ((integrable_regularizedInvCube ε hε).const_mul C)
    · intro u hu
      simpa only [pow_zero, one_mul] using hj u hu
    · intro u hu
      exact (h4 u hu).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hC (by unfold A; linarith)) (by positivity))
    · rw [integral_const_mul]
      calc
        _ ≤ C * (B * ε⁻¹ ^ 2) := mul_le_mul_of_nonneg_left (hb ε hε) hC
        _ = B * C * ε⁻¹ ^ 2 := by ring
        _ ≤ _ := by gcongr; unfold A; linarith
  · exact (hd (d := 2) hε hε1 hC hm h4 h6).mono (by gcongr; unfold A; linarith)

variable (ρ : SmoothCutoff)

theorem exists_crossingBlock_moments :
    ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      BlockMoment (crossingBlock ρ ε) 0 (A * ε⁻¹ ^ 2) ∧
      BlockMoment (crossingBlock ρ ε) 2 (A * (1 + |log ε|)) := by
  obtain ⟨C, hC, hc⟩ := exists_crossingBlock_bound ρ
  obtain ⟨A, hA, ha⟩ := exists_regularized_moments
  refine ⟨A * C, by positivity, ?_⟩
  intro ε hε hε1
  exact ha hε hε1 hC.le (measurable_crossingBlock ρ ε) (fun u _ => hc hε hε1 u)

/-- The primitive crossing block costs at most one log, like the nested block. -/
theorem exists_crossingBlock_profile :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      RenormProfile (crossingBlock ρ ε) ε (B * (1 + |log ε|)) := by
  obtain ⟨A, hA, ha⟩ := exists_crossingBlock_moments ρ
  obtain ⟨K, hK, hk⟩ := exists_profile_of_moments
  refine ⟨K * A, by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨h0, h2⟩ := ha hε hε1
  rw [mul_assoc]
  exact hk (measurable_crossingBlock ρ ε) (crossingBlock_memE ρ ε)
    (h0.mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (abs_nonneg _))) (by positivity))) h2

end

end Anderson4D.Prop36
