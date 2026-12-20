module

public import Anderson4D.Prop36.Extract.Multiplier

@[expose] public section

/-!
# Fourier estimates before integrating the interior of a block

Simultaneous reflection of the block slots removes the linear phase.
Translation forces the total external frequency to vanish. No
pointwise choice of a kernel representative is required.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter

variable {I : Type} [Fintype I]

attribute [local instance] volume_neg

local instance : (volume : Measure (I → T4)).IsNegInvariant := by
  constructor
  unfold Measure.neg
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : I => (volume : Measure T4))
    (fun _ : I => (volume : Measure T4))
    (f := fun _ x => -x) fun _ => Measure.measurePreserving_neg _).map_eq

/-- Unpinned Fourier multiplier with one free Haar volume factor. -/
def blockMultiplier (P : (I → T4) → ℂ) (i j : I) (k : Z4) : ℂ :=
  (resolvent k : ℂ) * ∫ w, P w * (charT4 k (w j - w i) - 1)

theorem norm_blockMultiplier_le {P : (I → T4) → ℂ} {D : (I → T4) → ℝ}
    (i j : I) (he : ∀ w, P (-w) = P w) (hD : Integrable D)
    (hb : ∀ᵐ w, torusDistSq (w i - w j) * ‖P w‖ ≤ D w) (k : Z4) :
    ‖blockMultiplier P i j k‖ ≤ (∫ w, D w) / 2 := by
  let f := fun w => P w * (charT4 k (w j - w i) - 1)
  have h₀ : 0 ≤ ∫ w, D w := by
    apply integral_nonneg_of_ae
    filter_upwards [hb] with w hw
    exact (mul_nonneg (torusDistSq_nonneg _) (norm_nonneg _)).trans hw
  change ‖(resolvent k : ℂ) * ∫ w, f w‖ ≤ _
  by_cases hi : Integrable f
  · have h : ‖∫ w, (resolvent k : ℂ) * (f w + f (-w))‖ ≤ ∫ w, D w := by
      apply norm_integral_le_of_norm_le hD
      filter_upwards [hb] with w hw
      dsimp only [f, Pi.neg_apply]
      rw [he, show -w j - -w i = -(w j - w i) by abel, ← mul_add,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (resolvent_nonneg _)]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (phase_symm k _) (norm_nonneg _))
          (resolvent_nonneg k)).trans ?_
      rw [← torusDistSq_neg (w j - w i), neg_sub, resolvent,
        inv_mul_le_iff₀ (by have := freqSq_nonneg k; positivity)]
      have hd := (mul_nonneg (torusDistSq_nonneg _) (norm_nonneg _)).trans hw
      rw [add_mul, one_mul, mul_left_comm, mul_comm ‖P w‖]
      exact le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_left hw (freqSq_nonneg _))
    have hn : Integrable (fun w => f (-w)) := hi.comp_neg
    rw [integral_const_mul, integral_add hi hn, integral_neg_eq_self, mul_add,
      ← two_mul, norm_mul, Complex.norm_ofNat] at h
    linarith
  · rw [integral_undef hi, mul_zero, norm_zero]
    positivity

/-- The second external mode contributes its resolvent to the block
multiplier. The other resolvent has norm at most one. -/
theorem norm_full_le (P : (I → T4) → ℂ) (i j : I)
    (ht : ∀ w z, P (w + fun _ => z) = P w) (a b : Z4) :
    ‖∫ w, translatedGreenMode a (w i) *
      (translatedGreenMode b (w j) - translatedGreenMode b (w i)) * P w‖ ≤
        ‖blockMultiplier P i j b‖ := by
  let f := fun w => translatedGreenMode a (w i) *
    (translatedGreenMode b (w j) - translatedGreenMode b (w i)) * P w
  have hm (k : Z4) (z : T4) : translatedGreenMode k z = charT4 k z * resolvent k :=
    translatedGreenMode_eq k z
  by_cases hh : ∀ z, charT4 a z * charT4 b z = 1
  · have h : (∫ w, f w) = (resolvent a : ℂ) * blockMultiplier P i j b := by
      rw [blockMultiplier, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      have hphase : charT4 b (w j) = charT4 b (w j - w i) * charT4 b (w i) := by
        rw [← phase_add, sub_add_cancel]
      dsimp only [f]
      rw [hm, hm, hm, hphase]
      linear_combination
        ((resolvent a : ℂ) * resolvent b * P w * (charT4 b (w j - w i) - 1)) * hh (w i)
    change ‖∫ w, f w‖ ≤ _
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (resolvent_nonneg a)]
    exact mul_le_of_le_one_left (norm_nonneg _) (resolvent_le_one a)
  push Not at hh
  obtain ⟨z, hz⟩ := hh
  have h : charT4 a z * charT4 b z * (∫ w, f w) = 1 * ∫ w, f w := by
    rw [one_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add_right_eq_self f (fun _ => z))
    apply integral_congr_ae
    filter_upwards with w
    simp only [f, Pi.add_apply, ht, hm, phase_add]
    ring
  have hz' : (∫ w, f w) = 0 := by
    by_contra hn
    exact hz (mul_right_cancel₀ hn h)
  change ‖∫ w, f w‖ ≤ _
  rw [hz', norm_zero]
  exact norm_nonneg _

end

end Anderson4D.Prop36.Extract
