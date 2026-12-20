module

public import Anderson4D.Prop36.Extract.Routing

@[expose] public section

/-!
# Fourier domination survives covariance insertions

Expand just one covariance at a time. Its Fourier coefficients are
nonnegative, so a comparison valid at every assignment of slot charges
persists under multiplication by any set of covariance edges.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset

variable {I : Type} [Fintype I] {F G : (I → T4) → ℂ} {B : ℝ}

def test (F : (I → T4) → ℂ) (k : I → Z4) : ℂ :=
  ∫ v, wave k v * F v ∂pointsMeasure I

/-- A comparison at every frequency, including the needed L¹ certificates. -/
structure Dominated (F G : (I → T4) → ℂ) (B : ℝ) : Prop where
  left : Integrable F (pointsMeasure I)
  right : Integrable G (pointsMeasure I)
  bound : ∀ k, ‖test F k‖ ≤ B * (test G k).re

theorem wave_add (k q : I → Z4) (v : I → T4) :
    wave (k + q) v = wave k v * wave q v := by
  simp only [wave, Pi.add_apply, charT4_add, prod_mul_distrib]

variable [DecidableEq I]

theorem wave_single (s : I) (q : Z4) (v : I → T4) :
    wave (Pi.single s q) v = charT4 q (v s) := by
  rw [wave, prod_eq_single_of_mem s (mem_univ _), Pi.single_eq_same]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi]
  simp [charT4]

theorem wave_shift (s t : I) (q : Z4) (k : I → Z4) (v : I → T4) :
    wave (k + Pi.single s q + Pi.single t (-q)) v =
      charT4 q (v s - v t) * wave k v := by
  have h : charT4 q (-v t) = charT4 (-q) (v t) := by
    apply mul_left_cancel₀ (show charT4 q (v t) ≠ 0 by
      exact norm_ne_zero_iff.mp (by rw [norm_charT4]; norm_num))
    rw [← phase_add, ← charT4_add, add_neg_cancel, add_neg_cancel]
    simp [charT4]
  rw [wave_add, wave_add, wave_single, wave_single, sub_eq_add_neg, phase_add, h]
  ring

variable (ρ : SmoothCutoff) {ε : ℝ} (s t : I)

def addCov (ε : ℝ) (F : (I → T4) → ℂ) (v : I → T4) : ℂ :=
  F v * ρ.etaEpsT4 ε (v s - v t)

private theorem coeff_nonneg (ε : ℝ) (q : Z4) :
    ρ.covarianceModeCoeff ε q = (‖ρ.covarianceModeCoeff ε q‖ : ℂ) := by
  have h : ρ.covarianceModeCoeff ε q =
      ((NoiseModel.whiteNoiseFourierScale ^ 2 * ‖ρ.symbol ε q‖ ^ 2 : ℝ) : ℂ) := by
    simp [SmoothCutoff.covarianceModeCoeff]
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

omit [DecidableEq I] in
theorem integrable_addCov (he : 0 < ε) (he' : ε ≤ 1) (hf : Integrable F (pointsMeasure I)) :
    Integrable (addCov ρ s t ε F) (pointsMeasure I) := by
  obtain ⟨C, _, hC⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  apply hf.mul_bdd (c := ε⁻¹ ^ dim * C)
  · exact ((ρ.measurable_etaEpsT4 ε).comp
      ((measurable_pi_apply s).sub (measurable_pi_apply t))).complex_ofReal.aestronglyMeasurable
  · filter_upwards with v
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
    exact hC he he' _

theorem test_addCov (he : 0 < ε) (hf : Integrable F (pointsMeasure I)) (k : I → Z4) :
    HasSum (fun q : Z4 => ρ.covarianceModeCoeff ε q *
      test F (k + Pi.single s q + Pi.single t (-q))) (test (addCov ρ s t ε F) k) := by
  let g := fun q v => ρ.covarianceModeCoeff ε q *
    (wave (k + Pi.single s q + Pi.single t (-q)) v * F v)
  have hi (q) : Integrable (g q) (pointsMeasure I) := by
    apply Integrable.const_mul
    apply hf.bdd_mul (c := 1) (continuous_wave _).aestronglyMeasurable
    exact Eventually.of_forall fun _ => (norm_wave _ _).le
  have hs : Summable fun q => ∫ v, ‖g q v‖ ∂pointsMeasure I := by
    simp only [g, norm_mul, norm_wave, one_mul, integral_const_mul]
    exact (ρ.summable_norm_covarianceModeCoeff he).mul_right _
  have ht (v : I → T4) : (∑' q, g q v) = wave k v * addCov ρ s t ε F v := by
    have h (q) : g q v = (ρ.covarianceModeCoeff ε q * charT4 q (v s - v t)) *
        (wave k v * F v) := by
      dsimp only [g]
      rw [wave_shift]
      ring
    rw [tsum_congr h, tsum_mul_right, addCov, ← ρ.complexFourierCovarianceT4_eq_etaEpsT4 he]
    unfold SmoothCutoff.complexFourierCovarianceT4
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [ht] at h
  simpa only [g, integral_const_mul, test] using h

theorem Dominated.addCov (h : Dominated F G B) (he : 0 < ε) (he' : ε ≤ 1) :
    Dominated (Extract.addCov ρ s t ε F) (Extract.addCov ρ s t ε G) B := by
  refine ⟨integrable_addCov ρ s t he he' h.left, integrable_addCov ρ s t he he' h.right, ?_⟩
  intro k
  have hf := test_addCov ρ s t he h.left k
  have hg := test_addCov ρ s t he h.right k
  refine le_of_tendsto_of_tendsto' hf.norm
    ((Complex.continuous_re.continuousAt.tendsto.comp hg).const_mul B) ?_
  intro T
  simp only [Function.comp_apply, Complex.re_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  conv_rhs => rw [coeff_nonneg ρ ε q, Complex.re_ofReal_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h.bound _) (norm_nonneg (ρ.covarianceModeCoeff ε q))

omit [DecidableEq I] in
theorem Dominated.integral (h : Dominated F G B) (hB : 0 ≤ B) :
    ‖∫ v, F v ∂pointsMeasure I‖ ≤ B * ‖∫ v, G v ∂pointsMeasure I‖ := by
  have hh := (h.bound 0).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hB)
  simpa [test, wave, charT4] using hh

theorem Dominated.covariances (h : Dominated F G B) (he : 0 < ε) (he' : ε ≤ 1)
    (p : I → I) (S : Finset I) :
    Dominated (fun v => F v * ∏ i ∈ S, (ρ.etaEpsT4 ε (v i - v (p i)) : ℂ))
      (fun v => G v * ∏ i ∈ S, (ρ.etaEpsT4 ε (v i - v (p i)) : ℂ)) B := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    have ht := ih.addCov ρ i (p i) he he'
    unfold Extract.addCov at ht
    simpa only [prod_insert hi, mul_comm, mul_assoc, mul_left_comm] using ht

/-- The surviving matching, with all its internal and cross edges. -/
theorem dominated_by_survivor {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m)
    (ha : Γ.Admissible) (he : 0 < ε) (he' : ε ≤ 1)
    {f : (Slot m → T4) → ℂ} (hB : 0 ≤ B)
    (hf : Dominated f (fun v => boundaryModes hm u v * greenProduct Γ v) B) :
    ‖∫ v, f v * etaProduct ρ ε Γ v ∂pointsMeasure (Slot m)‖ ≤
      B * ‖diagramValue ρ ε m u Γ‖ := by
  rw [diagramValue_admissible hm u ρ he ha]
  simp_rw [etaProduct_eq_prod]
  exact (hf.covariances ρ he he' Γ.partner Γ.etaReps).integral hB

end

end Anderson4D.Prop36.Extract
