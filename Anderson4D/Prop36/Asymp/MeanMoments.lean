module

public import Anderson4D.Prop36.Asymp.RenormGrowth

@[expose] public section

/-!
# Unscaled moments of the two terms of (4.3)

After removing one inverse logarithm, the regularized cube retains a
second inverse logarithm. It absorbs the critical integral in dimension four.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Real

def localPole (S ε : ℝ) (z : T4) :=
  ε⁻¹ ^ 4 * (invSqKer z * primitiveSupportIndicator S ε z)

private lemma local_moments {S : ℝ} (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ∀ d : ℕ,
      BlockMoment (localPole S ε) d ((S * ε) ^ d * (K * ε⁻¹ ^ 2)) := by
  obtain ⟨C, hC, hc⟩ := exists_integral_invSqKer_mul_primitiveSupportIndicator_le
  let K := (1 + C) * S ^ 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  intro ε he d
  have hm : Measurable (localPole S ε) :=
    measurable_const.mul (measurable_invSqKer.mul (measurable_primitiveSupportIndicator _ _))
  have hi := (integrable_invSqKer_mul_primitiveSupportIndicator S ε).const_mul
    ((S * ε) ^ d * ε⁻¹ ^ 4)
  apply BlockMoment.of_majorant hm (by positivity) hi
  · intro u _
    have hu := invSqKer_nonneg u
    unfold localPole
    by_cases hs : torusDistSq u ≤ (S * ε) ^ 2
    · have hb := le_of_sq_le_sq ((sq_norm_le_torusDistSq u).trans hs) (mul_pos hS he).le
      rw [primitiveSupportIndicator_eq_one hs, mul_one, abs_of_nonneg (by positivity), ← mul_assoc]
      gcongr
    · simp only [primitiveSupportIndicator_eq_zero hs, mul_zero, abs_zero, le_refl]
  · intro u hu
    have ha := invSqKer_nonneg u
    have ht := sq_norm_le_torusDistSq u
    have hp := (pow_pos (norm_pos_iff.mpr hu) 2).trans_le ht
    unfold localPole
    by_cases hs : torusDistSq u ≤ (S * ε) ^ 2
    · have hb := le_of_sq_le_sq (ht.trans hs) (mul_pos hS he).le
      rw [primitiveSupportIndicator_eq_one hs, mul_one, abs_of_nonneg (by positivity),
        add_comm 4 d, pow_add, mul_assoc]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _) ?_ (by positivity) (by positivity)
      calc
        _ = (‖u‖ ^ 2 * ‖u‖ ^ 2) * (ε⁻¹ ^ 4 * invSqKer u) := by ring
        _ ≤ ((S * ε) ^ 2 * torusDistSq u) * (ε⁻¹ ^ 4 * invSqKer u) := by
          gcongr
        _ = S ^ 2 * ε⁻¹ ^ 2 := by unfold invSqKer; field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold K
          exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    · rw [primitiveSupportIndicator_eq_zero hs, mul_zero, mul_zero, abs_zero, mul_zero]
      positivity
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hc _ _ hS he) (by positivity :
      0 ≤ (S * ε) ^ d * ε⁻¹ ^ 4)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = (C * S ^ 2) * ε⁻¹ ^ 2 := by field_simp
      _ ≤ _ := by unfold K; gcongr; linarith

private lemma combine {J U V : T4 → ℝ} {d : ℕ} {A B : ℝ}
    (hu : BlockMoment U d A) (hv : BlockMoment V d B) (hm : Measurable J)
    (h : ∀ x, x ≠ 0 → |J x| ≤ U x + V x) : BlockMoment J d (A + B) := by
  have ht (x : T4) (hx : x ≠ 0) (k : ℕ) :
      ‖x‖ ^ k * |J x| ≤ ‖x‖ ^ k * |U x| + ‖x‖ ^ k * |V x| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((h x hx).trans
      (add_le_add (le_abs_self _) (le_abs_self _))) (by positivity)
  apply BlockMoment.of_majorant hm (add_nonneg hu.nonneg hv.nonneg)
    (hu.integrable.add hv.integrable) (fun x hx => ht x hx _)
    (fun x hx => (ht x hx _).trans (add_le_add (hu.decay x) (hv.decay x)))
  rw [integral_add' hu.integrable hv.integrable]
  exact add_le_add hu.mass hv.mass

def envelope (S ε : ℝ) (x : T4) :=
  localPole S ε x + |log ε|⁻¹ * regularizedInvCube ε x

theorem envelope_moments {S : ℝ} (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε B : ℝ} {J : T4 → ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ |log ε| →
      0 ≤ B → Measurable J → (∀ x, x ≠ 0 → |J x| ≤ B * envelope S ε x) →
      BlockMoment J 0 (K * B * ε⁻¹ ^ 2) ∧ BlockMoment J 2 (K * B) := by
  obtain ⟨A, ha, hu⟩ := local_moments hS
  obtain ⟨D, hd, hv⟩ := exists_regularized_moments
  refine ⟨A + S ^ 2 * A + 2 * D, by positivity, ?_⟩
  intro ε B J he he' hl hb hm h
  have hp : 0 < |log ε| := by linarith
  have hh (x : T4) (hx : x ≠ 0) :
      |J x| ≤ B * localPole S ε x + (B * |log ε|⁻¹) * regularizedInvCube ε x := by
    rw [mul_assoc, ← mul_add]
    exact h x hx
  obtain ⟨h0, h2⟩ := hv he he' (C := 1) zero_le_one (measurable_regularizedInvCube ε)
    (fun x _ => by rw [abs_of_nonneg (regularizedInvCube_nonneg _ _), one_mul])
  have hB : 0 ≤ B * |log ε|⁻¹ := by positivity
  constructor
  · apply (combine ((hu he 0).const_mul hb) (h0.const_mul hB) hm hh).mono
    rw [pow_zero, one_mul, mul_one, mul_comm B (A * _), ← mul_assoc _ D]
    have hi : |log ε|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
    calc
      _ ≤ A * B * ε⁻¹ ^ 2 + (B * 1 * D) * ε⁻¹ ^ 2 := by
        rw [mul_right_comm A]
        gcongr
      _ ≤ _ := by
        rw [← add_mul]
        gcongr
        nlinarith [show 0 ≤ S ^ 2 * A * B by positivity]
  · apply (combine ((hu he 2).const_mul hb) (h2.const_mul hB) hm hh).mono
    have hi : |log ε|⁻¹ * (1 + |log ε|) ≤ 2 := by
      rw [inv_mul_le_iff₀ hp]; linarith
    calc
      _ = S ^ 2 * A * B + B * D * (|log ε|⁻¹ * (1 + |log ε|)) := by field_simp
      _ ≤ S ^ 2 * A * B + B * D * 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg ha.le hb]

end

end Anderson4D.Prop36.Extract
