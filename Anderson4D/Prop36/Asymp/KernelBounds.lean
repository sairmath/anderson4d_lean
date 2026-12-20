module

public import Anderson4D.Continuum.GreenTaylor
public import Anderson4D.Continuum.FourPointFourier
public import Anderson4D.Continuum.CovariancePoissonDeterministic
public import Anderson4D.Continuum.PeriodizedCovariance

@[expose] public section

/-!
# Kernels of the admissible slot integral

The model kernel uses the Euclidean length of the principal lift. The Green
remainder is bounded by a constant times the inverse length. In particular
the relative error tends to zero. The periodized covariance has mass one
for the paper's measure and concentrates at the origin.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Filter Topology

/-- Euclidean radius on the principal cube (the Pi norm on `T4` is the sup norm). -/
def radius (z : T4) : ℝ := √(torusDistSq z)

lemma radius_nonneg (z : T4) : 0 ≤ radius z := Real.sqrt_nonneg _

lemma radius_sq (z : T4) : radius z ^ 2 = torusDistSq z :=
  Real.sq_sqrt (torusDistSq_nonneg z)

lemma norm_le_radius (z : T4) : ‖z‖ ≤ radius z :=
  Real.le_sqrt_of_sq_le (sq_norm_le_torusDistSq z)

lemma radius_le_two_norm (z : T4) : radius z ≤ 2 * ‖z‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [torusDistSq_le_four_mul_sq_norm z]⟩

lemma radius_pos {z : T4} (hz : z ≠ 0) : 0 < radius z :=
  (norm_pos_iff.mpr hz).trans_le (norm_le_radius _)

lemma measurable_radius : Measurable radius := measurable_torusDistSq.sqrt

/-- Principal part of the Green function. -/
def pole (z : T4) : ℝ := (4 * π ^ 2 * torusDistSq z)⁻¹

lemma measurable_pole : Measurable pole :=
  (measurable_const.mul measurable_torusDistSq).inv

lemma pole_nonneg (z : T4) : 0 ≤ pole z :=
  inv_nonneg.mpr (mul_nonneg (by positivity) (torusDistSq_nonneg z))

lemma abs_greenFn_sub_pole_le {z : T4} (hz : z ≠ 0) :
    |greenFn z - pole z| ≤ greenLocalImprovedBound * (radius z)⁻¹ := by
  have h := abs_greenLocalImprovedRemainder_le (torusLift_mem_Ico z)
    (mt (torusDistSq_eq_zero_iff z).mp hz)
  rw [greenLocalImprovedRemainder, greenLocalLift_torusLift] at h
  exact h

theorem abs_greenFn_sub_pole_relative {z : T4} (hz : z ≠ 0) :
    |greenFn z - pole z| ≤
      (4 * π ^ 2 * greenLocalImprovedBound) * radius z * pole z := by
  apply (abs_greenFn_sub_pole_le hz).trans_eq
  rw [pole, ← radius_sq]
  have hr := radius_pos hz
  field_simp

/-- Bound in the sup norm used by the power counting engine. -/
theorem exists_greenFn_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : T4, z ≠ 0 → |greenFn z| ≤ C * ‖z‖⁻¹ ^ 2 := by
  obtain ⟨C, hC, h⟩ := greenFn_le
  refine ⟨C, hC, fun z hz => ?_⟩
  rw [abs_of_nonneg (greenFn_nonneg _), inv_pow, ← div_eq_mul_inv]
  exact (h z (mt (torusDistSq_eq_zero_iff z).mp hz)).trans
    (div_le_div_of_nonneg_left hC.le (pow_pos (norm_pos_iff.mpr hz) 2)
      (sq_norm_le_torusDistSq z))

/-- Uniform bound with the support restriction built in. -/
theorem exists_eta_bound (ρ : SmoothCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ z : T4,
      |ρ.etaEpsT4 ε z| ≤ if ‖z‖ < 2 * ρ.radius * ε then C * ε⁻¹ ^ 4 else 0 := by
  obtain ⟨C, hC, h⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  refine ⟨C, hC, fun {ε} hε hε1 z => ?_⟩
  rw [abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
  split
  · rw [mul_comm]
    exact h hε hε1 z
  · rename_i hout
    exact le_of_eq (not_ne_iff.mp (mt
      (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε) hout))

/-- Exact mass via the constant mode of the absolutely convergent Fourier series. -/
theorem integral_eta_eq_one (ρ : SmoothCutoff) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, ρ.etaEpsT4 ε z ∂paperMeasure = 1 := by
  have hint (k : Z4) : Integrable
      (fun z => ρ.covarianceModeCoeff ε k * charT4 k z) paperMeasure := by
    refine (integrable_const ‖ρ.covarianceModeCoeff ε k‖).mono'
      (continuous_const.mul (continuous_charT4 k)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, norm_charT4, mul_one]
  have hsum : Summable fun k : Z4 =>
      ∫ z, ‖ρ.covarianceModeCoeff ε k * charT4 k z‖ ∂paperMeasure := by
    refine ((ρ.summable_norm_covarianceModeCoeff hε).mul_left
      (paperMeasure.real Set.univ)).congr fun k => ?_
    simp only [norm_mul, norm_charT4, mul_one, integral_const, smul_eq_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  refine integral_ofReal.symm.trans ?_
  change (∫ z, (ρ.etaEpsT4 ε z : ℂ) ∂paperMeasure) = 1
  simp_rw [← ρ.complexFourierCovarianceT4_eq_etaEpsT4 hε,
    SmoothCutoff.complexFourierCovarianceT4]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, tsum_eq_single 0]
  · rw [integral_const_mul, integral_charT4_paper, ite_eq_left rfl, SmoothCutoff.covarianceModeCoeff,
      ρ.symbol_zero, norm_one, one_pow, Complex.ofReal_one, mul_one]
    unfold NoiseModel.whiteNoiseFourierScale dim
    have h : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    norm_num [zpow_neg]
    field_simp
  · intro k hk
    rw [integral_const_mul, integral_charT4_paper, ite_eq_right hk, mul_zero]

lemma integrable_eta (ρ : SmoothCutoff) {ε : ℝ} (hε : 0 < ε) :
    Integrable (ρ.etaEpsT4 ε) paperMeasure := by
  by_contra h
  exact one_ne_zero ((integral_eta_eq_one ρ hε).symm.trans (integral_undef h))

end

end Anderson4D.Prop36
