module

public import Anderson4D.Prop36.CoefficientProduct
public import Anderson4D.Continuum.CovariancePoissonDeterministic

@[expose] public section

/-!
# Fourier comparison under insertion of covariance edges

Test both integrands against every product character. A covariance edge
shifts two frequencies in opposite directions. Its Fourier coefficients
are nonnegative, so the same comparison holds after inserting the edge.
Absolute convergence is needed only for the covariance series.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

variable {V : Type} [Fintype V]

/-- A product character with one frequency at each point. -/
def pointMode (k : V → Z4) (v : V → T4) : ℂ := ∏ i, charT4 (k i) (v i)

lemma pointMode_add (k l : V → Z4) (v : V → T4) :
    pointMode (k + l) v = pointMode k v * pointMode l v := by
  simp only [pointMode, Pi.add_apply, charT4_add, Finset.prod_mul_distrib]

lemma pointMode_zero (v : V → T4) : pointMode 0 v = 1 := by
  simp [pointMode]

lemma norm_pointMode (k : V → Z4) (v : V → T4) : ‖pointMode k v‖ = 1 := by
  simp [pointMode, norm_prod, norm_charT4]

lemma continuous_pointMode (k : V → Z4) : Continuous (pointMode k) :=
  continuous_finsetProd _ fun i _ => (continuous_charT4 _).comp (continuous_apply i)

lemma exists_pointMode (i : V) (q : Z4) :
    ∃ k : V → Z4, ∀ v, pointMode k v = charT4 q (v i) := by
  classical
  refine ⟨fun j => if j = i then q else 0, fun v => ?_⟩
  rw [pointMode, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma charT4_point_add (q : Z4) (x y : T4) :
    charT4 q (x + y) = charT4 q x * charT4 q y := by
  unfold charT4
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply,
    Pi.add_apply, smul_add, AddCircle.toCircle_add]
  rfl

lemma exists_pointMode_sub (a b : V) (q : Z4) :
    ∃ k : V → Z4, ∀ v, pointMode k v = charT4 q (v a - v b) := by
  obtain ⟨ka, ha⟩ := exists_pointMode a q
  obtain ⟨kb, hb⟩ := exists_pointMode b (-q)
  refine ⟨ka + kb, fun v => ?_⟩
  rw [pointMode_add, ha, hb, sub_eq_add_neg, charT4_point_add]
  congr 1
  unfold charT4
  apply Finset.prod_congr rfl
  intro i _
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, Pi.neg_apply, Pi.neg_apply,
    smul_neg, neg_smul]

/-- The real part on the right preserves the sign needed for positive sums. -/
structure ModeBound (f g : (V → T4) → ℂ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  left : Integrable f (pointsMeasure V)
  right : Integrable g (pointsMeasure V)
  bound : ∀ k : V → Z4,
    ‖∫ v, pointMode k v * f v ∂pointsMeasure V‖ ≤
      B * (∫ v, pointMode k v * g v ∂pointsMeasure V).re

variable {f g : (V → T4) → ℂ} {B : ℝ}

theorem ModeBound.integral (h : ModeBound f g B) :
    ‖∫ v, f v ∂pointsMeasure V‖ ≤ B * ‖∫ v, g v ∂pointsMeasure V‖ := by
  have ht := h.bound 0
  simp only [pointMode_zero, one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h.nonneg)

lemma integrable_pointMode_mul (hf : Integrable f (pointsMeasure V)) (k : V → Z4) :
    Integrable (fun v => pointMode k v * f v) (pointsMeasure V) :=
  hf.bdd_mul (continuous_pointMode k).aestronglyMeasurable
    (.of_forall fun v => (norm_pointMode k v).le)

theorem ModeBound.shift (h : ModeBound f g B) (k : V → Z4) :
    ModeBound (fun v => pointMode k v * f v) (fun v => pointMode k v * g v) B := by
  refine ⟨h.nonneg, integrable_pointMode_mul h.left k,
    integrable_pointMode_mul h.right k, fun l => ?_⟩
  simpa only [pointMode_add, mul_assoc] using h.bound (l + k)

lemma ModeBound.scale (h : ModeBound f g B) {c : ℂ} {d A : ℝ} (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hc : ‖c‖ ≤ A * d) :
    ModeBound (fun v => c * f v) (fun v => (d : ℂ) * g v) (A * B) := by
  refine ⟨mul_nonneg hA h.nonneg, h.left.const_mul c, h.right.const_mul _, fun k => ?_⟩
  simp_rw [mul_left_comm (pointMode k _) c, mul_left_comm (pointMode k _) (d : ℂ)]
  rw [integral_const_mul, integral_const_mul, norm_mul, Complex.re_ofReal_mul]
  exact (mul_le_mul hc (h.bound k) (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable (ρ : SmoothCutoff) {ε : ℝ}

private lemma eta_hasSum (hε : 0 < ε) (x : T4) :
    HasSum (fun q => ρ.covarianceModeCoeff ε q * charT4 q x) (ρ.etaEpsT4 ε x : ℂ) := by
  rw [← ρ.complexFourierCovarianceT4_eq_etaEpsT4 hε]
  apply Summable.hasSum
  apply Summable.of_norm
  simp only [norm_mul, norm_charT4, mul_one]
  exact ρ.summable_norm_covarianceModeCoeff hε

private lemma integrable_eta_mul (hε : 0 < ε) (a b : V)
    (hf : Integrable f (pointsMeasure V)) :
    Integrable (fun v => (ρ.etaEpsT4 ε (v a - v b) : ℂ) * f v) (pointsMeasure V) := by
  have hm : Measurable (fun v : V → T4 => (ρ.etaEpsT4 ε (v a - v b) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((ρ.measurable_etaEpsT4 ε).comp
      (show Measurable (fun v : V → T4 => v a - v b) by fun_prop))
  refine hf.bdd_mul hm.aestronglyMeasurable
    (c := ∑' q, ‖ρ.covarianceModeCoeff ε q‖) ?_
  filter_upwards with v
  rw [← (eta_hasSum ρ hε (v a - v b)).tsum_eq]
  apply (norm_tsum_le_tsum_norm ?_).trans
  · simp only [norm_mul, norm_charT4, mul_one, le_refl]
  · simp only [norm_mul, norm_charT4, mul_one]
    exact ρ.summable_norm_covarianceModeCoeff hε

private lemma eta_integral_hasSum (hε : 0 < ε) (a b : V)
    (hf : Integrable f (pointsMeasure V)) :
    HasSum (fun q => ρ.covarianceModeCoeff ε q *
      ∫ v, charT4 q (v a - v b) * f v ∂pointsMeasure V)
      (∫ v, (ρ.etaEpsT4 ε (v a - v b) : ℂ) * f v ∂pointsMeasure V) := by
  simp_rw [← integral_const_mul, ← mul_assoc]
  apply hasSum_integral_of_dominated_convergence
    (fun q v => ‖ρ.covarianceModeCoeff ε q‖ * ‖f v‖)
  · intro q
    exact (continuous_const.mul ((continuous_charT4 q).comp
      ((continuous_apply a).sub (continuous_apply b)))).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · intro q
    filter_upwards with v
    simp only [norm_mul, norm_charT4, mul_one, le_refl]
  · exact .of_forall fun v => (ρ.summable_norm_covarianceModeCoeff hε).mul_right _
  · simp_rw [tsum_mul_right]
    exact hf.norm.const_mul _
  · exact .of_forall fun v => (eta_hasSum ρ hε _).mul_right _

/-- Add one arbitrary covariance edge, even between different chains. -/
theorem ModeBound.covariance (h : ModeBound f g B) (hε : 0 < ε) (a b : V) :
    ModeBound (fun v => (ρ.etaEpsT4 ε (v a - v b) : ℂ) * f v)
      (fun v => (ρ.etaEpsT4 ε (v a - v b) : ℂ) * g v) B := by
  refine ⟨h.nonneg, integrable_eta_mul ρ hε a b h.left, integrable_eta_mul ρ hε a b h.right,
    fun k => ?_⟩
  have hs := h.shift k
  have hl := eta_integral_hasSum ρ hε a b hs.left
  have hr := eta_integral_hasSum ρ hε a b hs.right
  simp_rw [mul_left_comm (pointMode k _) (ρ.etaEpsT4 ε _ : ℂ)]
  apply le_of_tendsto_of_tendsto hl.norm ((Complex.continuous_re.tendsto _ |>.comp hr).const_mul B)
  filter_upwards with s
  simp only [Function.comp_apply, Complex.re_sum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q _
  obtain ⟨l, hl'⟩ := exists_pointMode_sub a b q
  simp_rw [← hl']
  let c := NoiseModel.whiteNoiseFourierScale ^ 2 * ‖ρ.symbol ε q‖ ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  rw [show ρ.covarianceModeCoeff ε q = (c : ℂ) by simp [c, SmoothCutoff.covarianceModeCoeff],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, Complex.re_ofReal_mul]
  have hb := h.bound (l + k)
  simp only [pointMode_add, mul_assoc] at hb
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)

end

end Anderson4D.Prop36
