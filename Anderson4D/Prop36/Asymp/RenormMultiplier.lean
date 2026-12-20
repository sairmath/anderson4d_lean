module

public import Anderson4D.Prop36.Asymp.RenormFourier
public import Anderson4D.Prop36.Asymp.RenormPrimitive

@[expose] public section

/-!
# Uniform Fourier bounds for signed extractions

Evenness replaces the difference of characters by a squared chord. This
uses only the second moment already proved for the position estimates.
The outgoing Green multiplier absorbs the two powers of the frequency.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real
open scoped ComplexConjugate

variable {J : T4 → ℝ} {A : ℝ}

private theorem edgeCoeff_neg (hE : MemEClassT4 J) (k : Z4) :
    edgeCoeff J (-k) = edgeCoeff J k := by
  have hn : MeasurePreserving (MeasurableEquiv.neg T4) paperMeasure paperMeasure := by
    rw [paperMeasure_eq_volume]
    exact measurePreserving_pi
      (fun _ : Fin dim => (volume : Measure (AddCircle (2 * Real.pi))))
      (fun _ : Fin dim => (volume : Measure (AddCircle (2 * Real.pi))))
      (f := fun _ u => -u) fun _ => Measure.measurePreserving_neg _
  refine Eq.trans ?_ (hn.integral_comp' (fun u => charT4 k u * (J u : ℂ)))
  refine integral_congr_ae (.of_forall fun u => ?_)
  change charT4 (-k) u * (J u : ℂ) = charT4 k (-u) * (J (-u) : ℂ)
  rw [hE.neg_invariant]
  congr 1
  unfold charT4
  apply Finset.prod_congr rfl
  intro i _
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, Pi.neg_apply, Pi.neg_apply,
    smul_neg, neg_smul]

/-- Squared chord bound in the sup norm of the power-counting estimates. -/
private lemma chord_bound (k : Z4) (u : T4) :
    ‖charT4 k u + charT4 (-k) u - 2‖ ≤
      4 * (∑ i, (k i : ℝ) ^ 2) * ‖u‖ ^ 2 := by
  have hc : charT4 k u * charT4 (-k) u = 1 := by
    rw [← charT4_add, add_neg_cancel, charT4_zero]
  have he : charT4 k u + charT4 (-k) u - 2 =
      -((charT4 k u - 1) * (charT4 (-k) u - 1)) := by
    linear_combination hc
  rw [he, norm_neg, norm_mul, charT4_neg, ← map_one (starRingEnd ℂ),
    ← map_sub, RCLike.norm_conj, map_one, ← sq]
  let t := ∑ i, (k i : ℝ) * torusLift u i
  have hexp : charT4 k u = Complex.exp (Complex.I * (t : ℂ)) := by
    unfold charT4 t
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have heq : ((torusLift u i : ℝ) : AddCircle (2 * π)) = u i := AddCircle.coe_equivIco
    rw [← heq, AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [pi_ne_zero]
  have ht : t ^ 2 ≤ (∑ i, (k i : ℝ) ^ 2) * torusDistSq u :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (k i : ℝ)) (torusLift u)
  rw [hexp]
  calc
    _ ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) Real.norm_exp_I_mul_ofReal_sub_one_le 2
    _ = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ _ := ht.trans ((mul_le_mul_of_nonneg_left (torusDistSq_le_four_mul_sq_norm u)
      (show 0 ≤ ∑ i, (k i : ℝ) ^ 2 by positivity)).trans_eq (by ring))

theorem norm_edgeCoeff_sub_zero_le (hi : Integrable J paperMeasure) (hE : MemEClassT4 J)
    (hm : BlockMoment J 2 A) (k : Z4) :
    ‖edgeCoeff J k - edgeCoeff J 0‖ ≤ 2 * A * (∑ i, (k i : ℝ) ^ 2) := by
  let F := fun u => (charT4 k u + charT4 (-k) u - 2) * (J u : ℂ)
  let b := ∑ i, (k i : ℝ) ^ 2
  have hb : 0 ≤ b := by unfold b; positivity
  have he : (∫ u, F u ∂paperMeasure) = 2 * (edgeCoeff J k - edgeCoeff J 0) := by
    simp only [F, sub_mul, add_mul]
    have h₁ := integrable_edgeMode hi k
    have h₂ := integrable_edgeMode hi (-k)
    have h₃ : Integrable (fun u => charT4 k u * (J u : ℂ) + charT4 (-k) u * (J u : ℂ))
        paperMeasure := h₁.add h₂
    have h₄ : Integrable (fun u => (2 : ℂ) * (J u : ℂ)) paperMeasure :=
      hi.ofReal.const_mul (2 : ℂ)
    rw [integral_sub h₃ h₄, integral_add h₁ h₂,
      integral_const_mul, integral_complex_ofReal]
    change edgeCoeff J k + edgeCoeff J (-k) - 2 * _ = _
    rw [edgeCoeff_neg hE, edgeCoeff_zero]
    ring
  have h : ‖∫ u, F u ∂paperMeasure‖ ≤ 4 * b * A := by
    apply (norm_integral_le_of_norm_le (hm.integrable.const_mul (4 * b)) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm.mass (by positivity)
    · filter_upwards with u
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (chord_bound k u) (abs_nonneg _)
  rw [he, norm_mul, Complex.norm_ofNat] at h
  change _ ≤ 2 * A * b
  linarith

/-- Uniform in the Fourier mode, including the zero mode. -/
theorem norm_edgeCoeff_renormEdge_le (hi : Integrable J paperMeasure) (hE : MemEClassT4 J)
    (hm : BlockMoment J 2 A) (k : Z4) :
    ‖edgeCoeff (renormEdge J) k‖ ≤ 2 * A := by
  rw [edgeCoeff_renormEdge hi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (greenModeWeight_nonneg _), greenModeWeight, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  apply (norm_edgeCoeff_sub_zero_le hi hE hm k).trans
  linarith [hm.nonneg]

/-- The bound is multiplicative on an arbitrary incoming integrable edge. -/
theorem norm_edgeCoeff_insert_le {F : T4 → ℝ} (hF : Integrable F paperMeasure)
    (hi : Integrable J paperMeasure) (hE : MemEClassT4 J) (hm : BlockMoment J 2 A) (k : Z4) :
    ‖edgeCoeff (edgeConv (renormEdge J) F) k‖ ≤ 2 * A * ‖edgeCoeff F k‖ := by
  rw [edgeCoeff_conv (integrable_renormEdge hi) hF, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_edgeCoeff_renormEdge_le hi hE hm k) (norm_nonneg _)

theorem norm_edgeCoeff_collapsedGreen_le (hi : Integrable J paperMeasure) (hE : MemEClassT4 J)
    (hm : BlockMoment J 2 A) (k : Z4) :
    ‖edgeCoeff (collapsedGreen J) k‖ ≤ 2 * A * greenModeWeight k := by
  have h := norm_edgeCoeff_insert_le integrable_greenFn_paper hi hE hm k
  rw [edgeCoeff_green, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (greenModeWeight_nonneg _)] at h
  exact h

end

end Anderson4D.Prop36
