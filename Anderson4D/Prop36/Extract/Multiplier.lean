module

public import Anderson4D.Prop36.LimitAssembly
public import Anderson4D.DetParametrix.Core.ReductionBase

@[expose] public section

/-!
# Fourier cancellation for a single extracted block

The outgoing Green difference gives the Fourier transform of the block
minus its value at zero. Parity removes the linear term. Multiplication
by one Green coefficient then gives a bound uniform in the routed mode.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter

def freqSq (k : Z4) : ℝ := ∑ i, (k i : ℝ) ^ 2

def resolvent (k : Z4) : ℝ := (1 + freqSq k)⁻¹

theorem freqSq_nonneg (k : Z4) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem resolvent_nonneg (k : Z4) : 0 ≤ resolvent k :=
  inv_nonneg.mpr (add_nonneg zero_le_one (freqSq_nonneg k))

theorem resolvent_le_one (k : Z4) : resolvent k ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (freqSq_nonneg k))

theorem phase_add (k : Z4) (x y : T4) :
    charT4 k (x + y) = charT4 k x * charT4 k y := by
  unfold charT4
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply, AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private theorem phase_sq (k : Z4) (z : T4) :
    ‖charT4 k z - 1‖ ^ 2 ≤ freqSq k * torusDistSq z := by
  have he : charT4 k z =
      Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * torusLift z i : ℝ) : ℂ)) := by
    unfold charT4
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hc : ((torusLift z i : ℝ) : AddCircle (2 * Real.pi)) = z i :=
      AddCircle.coe_equivIco
    rw [← hc, AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  have h : ‖charT4 k z - 1‖ ≤ |∑ i, (k i : ℝ) * torusLift z i| := by
    rw [he]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem phase_symm (k : Z4) (z : T4) :
    ‖(charT4 k z - 1) + (charT4 k (-z) - 1)‖ ≤ freqSq k * torusDistSq z := by
  have h : charT4 k z * charT4 k (-z) = 1 := by
    rw [← phase_add, add_neg_cancel]
    simp [charT4]
  rw [show (charT4 k z - 1) + (charT4 k (-z) - 1) =
      (charT4 k (-z) * (charT4 k z - 1) ^ 2) by
        linear_combination (2 - charT4 k z) * h,
    norm_mul, norm_charT4, one_mul, norm_pow]
  exact phase_sq k z

/-- One factor per extraction on a live edge. -/
def multiplier (J : T4 → ℝ) (k : Z4) : ℂ :=
  (resolvent k : ℂ) * ∫ z, (J z : ℂ) * (charT4 k z - 1) ∂paperMeasure

theorem volume_neg : (volume : Measure T4).IsNegInvariant := by
  constructor
  unfold Measure.neg
  exact (measurePreserving_pi
    (fun _ : Fin dim => (volume : Measure (AddCircle (2 * Real.pi))))
    (fun _ : Fin dim => (volume : Measure (AddCircle (2 * Real.pi))))
    (f := fun _ x => -x) fun _ => Measure.measurePreserving_neg _).map_eq

attribute [local instance] volume_neg

variable {J D : T4 → ℝ}

theorem norm_multiplier_le (hJ : Integrable J paperMeasure) (he : ∀ z, J (-z) = J z)
    (hD : Integrable D paperMeasure) (hb : ∀ᵐ z ∂paperMeasure, torusDistSq z * ‖J z‖ ≤ D z)
    (k : Z4) : ‖multiplier J k‖ ≤ (∫ z, D z ∂paperMeasure) / 2 := by
  let f := fun z => (J z : ℂ) * (charT4 k z - 1)
  have hf : Integrable f paperMeasure := by
    apply hJ.ofReal.mul_bdd (c := 2) ((continuous_charT4 k).sub continuous_const).aestronglyMeasurable
    filter_upwards with z
    exact (norm_sub_le _ _).trans (by simp [norm_charT4]; norm_num)
  have hn : Integrable (fun z => f (-z)) paperMeasure := by
    rw [paperMeasure_eq_volume] at hf ⊢
    exact hf.comp_neg
  have hi : (∫ z, f (-z) ∂paperMeasure) = ∫ z, f z ∂paperMeasure := by
    rw [paperMeasure_eq_volume]
    exact integral_neg_eq_self _ _
  have h : ‖∫ z, (resolvent k : ℂ) * (f z + f (-z)) ∂paperMeasure‖ ≤
      ∫ z, D z ∂paperMeasure := by
    apply norm_integral_le_of_norm_le hD
    filter_upwards [hb] with z hz
    dsimp only [f]
    rw [he, ← mul_add, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs (resolvent k), abs_of_nonneg (resolvent_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (phase_symm k z) (norm_nonneg _)) (resolvent_nonneg k)).trans ?_
    rw [resolvent, inv_mul_le_iff₀ (by have := freqSq_nonneg k; positivity)]
    have hd := (mul_nonneg (torusDistSq_nonneg z) (norm_nonneg _)).trans hz
    rw [add_mul, one_mul, mul_left_comm, mul_comm ‖J z‖]
    exact le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_left hz (freqSq_nonneg _))
  rw [integral_const_mul, integral_add hf hn, hi, mul_add, ← two_mul,
    norm_mul, Complex.norm_ofNat] at h
  change ‖(resolvent k : ℂ) * ∫ z, f z ∂paperMeasure‖ ≤ _
  linarith

/-- Internal density of a two-slot block before the outgoing difference. -/
def pairKernel (ρ : SmoothCutoff) (ε : ℝ) (z : T4) : ℝ :=
  greenFn z * ρ.etaEpsT4 ε z

variable (ρ : SmoothCutoff) {ε : ℝ}

theorem pairKernel_even (ε : ℝ) (z : T4) : pairKernel ρ ε (-z) = pairKernel ρ ε z := by
  rw [pairKernel, greenFn_memE.neg_invariant, (ρ.etaEpsT4_memE ε).neg_invariant]
  rfl

theorem pairKernel_integrable (hε : 0 < ε) (h₁ : ε ≤ 1) :
    Integrable (pairKernel ρ ε) paperMeasure := by
  obtain ⟨C, _, hC⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  apply integrable_greenFn_paper.mul_bdd (c := ε⁻¹ ^ dim * C)
    (ρ.measurable_etaEpsT4 ε).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
  exact hC hε h₁ z

theorem eta_integrable (hε : 0 < ε) (h₁ : ε ≤ 1) :
    Integrable (ρ.etaEpsT4 ε) paperMeasure := by
  obtain ⟨C, _, hC⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  refine (integrable_const (ε⁻¹ ^ dim * C)).mono'
    (ρ.measurable_etaEpsT4 ε).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
  exact hC hε h₁ z

theorem eta_mass_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ z, ρ.etaEpsT4 ε z ∂paperMeasure ≤ B := by
  obtain ⟨C, hC, hη⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  have hr := ρ.radius_pos
  refine ⟨(4 * ρ.radius) ^ 4 * C, by positivity, fun ε he he' => ?_⟩
  let S := Metric.closedBall (0 : T4) (2 * ρ.radius * ε)
  have hs : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hs' : paperMeasure.real S ≤ (2 * (2 * ρ.radius * ε)) ^ 4 := by
    rw [measureReal_def, paperMeasure_eq_volume]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (volume_closedBall_T4_le 0 (by positivity))
  have h : ρ.etaEpsT4 ε ≤ S.indicator (fun _ => ε⁻¹ ^ dim * C) := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hη he he' z
    · rw [Set.indicator_of_notMem hz]
      exact le_of_eq (by
        by_contra hn
        apply hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero he hn).le)
  refine (integral_mono (eta_integrable ρ he he')
    ((integrable_const _).indicator hs) h).trans ?_
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ ε⁻¹ ^ dim * C)).trans_eq ?_
  unfold dim
  field_simp
  ring

/-- The bound holds even when the mode depends on the cutoff scale. -/
theorem pair_multiplier_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k,
      ‖multiplier (pairKernel ρ ε) k‖ ≤ B := by
  obtain ⟨C, hc, hG⟩ := greenFn_le
  obtain ⟨A, ha, hη⟩ := eta_mass_bound ρ
  refine ⟨C * A / 2, by positivity, fun ε he he' k => ?_⟩
  refine (norm_multiplier_le (pairKernel_integrable ρ he he') (pairKernel_even ρ ε)
    ((eta_integrable ρ he he').const_mul C) ?_ k).trans ?_
  · filter_upwards with z
    rw [pairKernel, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (greenFn_nonneg z) (ρ.etaEpsT4_nonneg _ _)), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (ρ.etaEpsT4_nonneg _ _)
    by_cases hz : torusDistSq z = 0
    · rw [hz, zero_mul]
      exact hc.le
    rw [mul_comm]
    exact (le_div_iff₀ (lt_of_le_of_ne (torusDistSq_nonneg _) (Ne.symm hz))).mp (hG _ hz)
  · rw [integral_const_mul]
    gcongr
    exact hη _ he he'

end

end Anderson4D.Prop36.Extract
