module

public import Anderson4D.Prop36.Asymp.TorusShell

@[expose] public section

/-!
# The separated part of a two-edge bubble

For a shift of size at most a fixed fraction of the shell's inner radius,
replace the shifted product of two periodic Green functions by the square
of the pole. The error is bounded by integrable radial terms of orders
three and five, with one factor of the shift in the latter.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Filter Topology

lemma abs_radius_sub_le (z w : T4) : |radius z - radius w| ≤ radius (z - w) := by
  let f (x : T4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => ‖x i‖)
  have hf (x : T4) : ‖f x‖ = radius x := by
    rw [← Real.sqrt_sq (norm_nonneg (f x)), EuclideanSpace.real_norm_sq_eq, radius,
      torusDistSq_eq_sum_norm_sq]
  rw [← hf z, ← hf w]
  refine (abs_norm_sub_norm_le (f z) (f w)).trans (Real.le_sqrt_of_sq_le ?_)
  rw [EuclideanSpace.real_norm_sq_eq, torusDistSq_eq_sum_norm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  change (‖z i‖ - ‖w i‖) ^ 2 ≤ ‖z i - w i‖ ^ 2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _

private lemma inv_sq_shift {r s d : ℝ} (hr : 0 < r) (hd : |r - s| ≤ d)
    (hsmall : d ≤ r / 2) :
    |s⁻¹ ^ 2 - r⁻¹ ^ 2| ≤ 6 * d * r⁻¹ ^ 3 := by
  have hd0 := (abs_nonneg _).trans hd
  have hs : r / 2 ≤ s := by linarith [(abs_le.mp hd).2]
  have hs0 : 0 < s := by linarith
  have hi : s⁻¹ ≤ 2 * r⁻¹ := by
    simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (half_pos hr) hs
  calc
    |s⁻¹ ^ 2 - r⁻¹ ^ 2| = |r - s| * r⁻¹ * s⁻¹ * (s⁻¹ + r⁻¹) := by
      rw [sq_sub_sq, show s⁻¹ - r⁻¹ = (r - s) * r⁻¹ * s⁻¹ by field_simp]
      simp only [abs_mul, abs_of_pos (inv_pos.mpr hr), abs_of_pos (inv_pos.mpr hs0),
        abs_of_pos (show 0 < s⁻¹ + r⁻¹ by positivity), mul_comm]
    _ ≤ d * r⁻¹ * (2 * r⁻¹) * (2 * r⁻¹ + r⁻¹) := by gcongr
    _ = _ := by ring

/-- A pointwise estimate uniform over the shifts. The two coefficients are
independent of the shell and of the shift bound `d`. -/
theorem exists_bubble_error :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (z w : T4) (d : ℝ), z ≠ 0 →
      radius (z - w) ≤ d → d ≤ radius z / 2 →
      |greenFn z * greenFn w - pole z ^ 2| ≤
        A * (radius z)⁻¹ ^ 3 + B * d * (radius z)⁻¹ ^ 5 := by
  obtain ⟨C, hC, hG⟩ := greenFn_le
  let P := (4 * π ^ 2)⁻¹
  have hP : 0 < P := by unfold P; positivity
  have hB := greenLocalImprovedBound_pos
  refine ⟨2 * C * greenLocalImprovedBound + P * greenLocalImprovedBound, 6 * C * P,
    by positivity, by positivity, fun z w d hz hd hs => ?_⟩
  have hr := radius_pos hz
  have hw := (abs_radius_sub_le z w).trans hd
  have hw' : radius z / 2 ≤ radius w := by linarith [(abs_le.mp hw).2]
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [sub_zero] at hd
    linarith
  have hi : (radius w)⁻¹ ≤ 2 * (radius z)⁻¹ := by
    simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (half_pos hr) hw'
  have hGz : |greenFn z| ≤ C * (radius z)⁻¹ ^ 2 := by
    rw [abs_of_nonneg (greenFn_nonneg _), inv_pow, radius_sq, ← div_eq_mul_inv]
    exact hG z (mt (torusDistSq_eq_zero_iff _).mp hz)
  have hGw : |greenFn w - pole z| ≤ greenLocalImprovedBound * (2 * (radius z)⁻¹) +
      P * (6 * d * (radius z)⁻¹ ^ 3) := by
    refine (abs_sub_le _ (pole w) _).trans (add_le_add
      ((abs_greenFn_sub_pole_le hw0).trans (mul_le_mul_of_nonneg_left hi hB.le)) ?_)
    rw [pole_eq_inv_sq, pole_eq_inv_sq, ← mul_sub, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left (inv_sq_shift hr hw hs) hP.le
  rw [show greenFn z * greenFn w - pole z ^ 2 =
    greenFn z * (greenFn w - pole z) + pole z * (greenFn z - pole z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (pole_nonneg _)]
  apply (add_le_add (mul_le_mul hGz hGw (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (abs_greenFn_sub_pole_le hz) (pole_nonneg z))).trans_eq
  rw [pole_eq_inv_sq]
  unfold P
  ring

/-- A pointwise comparison, also usable after averaging the shifts against
probability densities, gives a uniform additive error on every small shell. -/
theorem shell_error_bound {a b A B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {f : T4 → ℝ} (hf : Measurable f)
    (herr : ∀ z ∈ shell a b, |f z - pole z ^ 2| ≤
      A * (radius z)⁻¹ ^ 3 + B * a * (radius z)⁻¹ ^ 5) :
    IntegrableOn f (shell a b) paperMeasure ∧
    |(∫ z in shell a b, f z ∂paperMeasure) - log (b / a) / (8 * π ^ 2)| ≤
      A * (2 * π ^ 2 * π) + B * (2 * π ^ 2) := by
  have h3 := (integrableOn_shell_inv_pow (b := b) ha 3).const_mul A
  have h5 := (integrableOn_shell_inv_pow (b := b) ha 5).const_mul (B * a)
  have h := h3.add h5
  have hpt : ∀ᵐ z ∂(paperMeasure.restrict (shell a b)),
      ‖f z - pole z ^ 2‖ ≤ A * (radius z)⁻¹ ^ 3 + B * a * (radius z)⁻¹ ^ 5 := by
    filter_upwards [ae_restrict_mem (measurableSet_torusShell a b)] with z hz
    rw [Real.norm_eq_abs]
    exact herr z hz
  have hi : IntegrableOn (fun z => f z - pole z ^ 2) (shell a b) paperMeasure :=
    h.mono' (hf.sub (measurable_pole.pow_const 2)).aestronglyMeasurable hpt
  have hp := integrableOn_shell_pole_sq (b := b) ha
  have hfi : IntegrableOn f (shell a b) paperMeasure := by
    have hsum : IntegrableOn ((f - (fun z => pole z ^ 2)) + (fun z => pole z ^ 2))
        (shell a b) paperMeasure := hi.add hp
    rwa [sub_add_cancel] at hsum
  refine ⟨hfi, ?_⟩
  rw [← integral_shell_pole_sq ha hab hb, ← integral_sub hfi hp, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le h hpt).trans
  simp only [Pi.add_apply]
  rw [integral_add h3 h5, integral_const_mul, integral_const_mul,
    integral_shell_inv_cube ha hab hb, integral_shell_inv_fifth ha hab hb]
  apply add_le_add
  · gcongr
    linarith
  · have hb0 := ha.trans_le hab
    calc
      _ ≤ B * a * (2 * π ^ 2 * a⁻¹) := by gcongr; exact sub_le_self _ (by positivity)
      _ = _ := by field_simp

/-- Uniform logarithmic asymptotic on a shell, before integrating any
covariance edges. The arbitrary measurable displacement can depend on `z`. -/
theorem exists_shifted_bubble_shell_bound :
    ∃ C : ℝ, ∀ {a b : ℝ}, 0 < a → a ≤ b → b < π → ∀ w : T4 → T4,
      Measurable w → (∀ z ∈ shell a b, radius (z - w z) ≤ a / 2) →
      IntegrableOn (fun z => greenFn z * greenFn (w z)) (shell a b) paperMeasure ∧
      |(∫ z in shell a b, greenFn z * greenFn (w z) ∂paperMeasure) -
        log (b / a) / (8 * π ^ 2)| ≤ C := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_bubble_error
  refine ⟨A * (2 * π ^ 2 * π) + B * (2 * π ^ 2), ?_⟩
  intro a b ha hab hb w hw hshift
  refine shell_error_bound ha hab hb hA.le hB.le
    (measurable_greenFn.mul (measurable_greenFn.comp hw)) fun z hz => ?_
  apply (h z (w z) (a / 2) (ne_zero_of_mem_shell ha hz) (hshift z hz)
    (by linarith [show a < radius z from hz.1])).trans
  have := radius_nonneg z
  gcongr
  linarith

/-- A bounded error about the shell logarithm does not change the limit. -/
theorem tendsto_bubble_of_error {f : ℝ → ℝ} {c b D : ℝ} (hc : 0 < c) (hb : 0 < b)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |f ε - log (b / (c * ε)) / (8 * π ^ 2)| ≤ D) :
    Tendsto (fun ε => f ε / |log ε|) (𝓝[>] 0) (𝓝 (1 / (8 * π ^ 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_abs_log_nhdsGT_zero (D + |log (b / c) / (8 * π ^ 2)|))
  filter_upwards [h, eventually_abs_log_pos, self_mem_nhdsWithin,
    eventually_smallScale_le (show (0 : ℝ) < 1 by norm_num)] with ε herr hlog hε hε1
  have he : 0 < ε := hε
  have hratio : log (b / (c * ε)) = log (b / c) + |log ε| := by
    rw [← div_div, Real.log_div (by positivity) he.ne',
      abs_of_nonpos (Real.log_nonpos he.le hε1), sub_eq_add_neg]
  rw [hratio] at herr
  rw [Real.norm_eq_abs, div_sub' hlog.ne', abs_div, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  rw [show f ε - |log ε| * (1 / (8 * π ^ 2)) =
    (f ε - (log (b / c) + |log ε|) / (8 * π ^ 2)) + log (b / c) / (8 * π ^ 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add herr le_rfl)

/-- The normalized two-edge integral on the separated region. -/
theorem tendsto_shifted_bubble_shell {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hbπ : b < π)
    (w : ℝ → T4 → T4) (hw : ∀ ε > 0, Measurable (w ε))
    (hs : ∀ ε > 0, ∀ z ∈ shell (c * ε) b, radius (z - w ε z) ≤ c * ε / 2) :
    Tendsto (fun ε => (∫ z in shell (c * ε) b, greenFn z * greenFn (w ε z)
      ∂paperMeasure) / |log ε|) (𝓝[>] 0) (𝓝 (1 / (8 * π ^ 2))) := by
  obtain ⟨C, hC⟩ := exists_shifted_bubble_shell_bound
  apply tendsto_bubble_of_error (D := C) hc hb
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le (div_pos hb hc)] with ε hε hεb
  have he : 0 < ε := hε
  have he' : c * ε ≤ b := (le_div_iff₀' hc).mp hεb
  exact (hC (mul_pos hc he) he' hbπ _ (hw ε he) (hs ε he)).2

end

end Anderson4D.Prop36
