module

public import Anderson4D.Prop36.Asymp.RenormNested
public import Anderson4D.Continuum.CellChainComplete

@[expose] public section

/-!
# The primitive four-slot block

For the crossing word `abab` the positions are `u, p.1, p.2, 0`. Both
covariances are internal, and the three Green factors are unmodified.
The local triple convolution gives order `ε⁻⁶` inside the cutoff. Outside,
all three Green displacements are comparable to `u` on the support.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Set

variable (ρ : SmoothCutoff) {ε : ℝ}

def crossingDensity (ε : ℝ) (u : T4) (p : T4 × T4) : ℝ :=
  greenFn (u - p.1) * greenFn (p.1 - p.2) * greenFn p.2 *
    (ρ.etaEpsT4 ε p.1 * ρ.etaEpsT4 ε (u - p.2))

def crossingBlock (ε : ℝ) (u : T4) : ℝ :=
  ∫ p, crossingDensity ρ ε u p ∂paperMeasure.prod paperMeasure

lemma measurable_crossingDensity (ε : ℝ) :
    Measurable (fun p : T4 × (T4 × T4) => crossingDensity ρ ε p.1 p.2) := by
  have hg := measurable_greenFn
  have he := ρ.measurable_etaEpsT4 ε
  unfold crossingDensity
  fun_prop

lemma measurable_crossingBlock (ε : ℝ) : Measurable (crossingBlock ρ ε) :=
  (measurable_crossingDensity ρ ε).stronglyMeasurable.integral_prod_right.measurable

lemma crossingBlock_memE (ε : ℝ) : MemEClassT4 (crossingBlock ρ ε) := by
  apply memE_of_invariant
  intro e he hs hf u
  have hp : MeasurePreserving (e.prodCongr e) (paperMeasure.prod paperMeasure)
      (paperMeasure.prod paperMeasure) := he.prod he
  rw [crossingBlock, ← hp.integral_comp']
  refine integral_congr_ae (.of_forall fun p => ?_)
  change crossingDensity ρ ε (e u) (e p.1, e p.2) = crossingDensity ρ ε u p
  simp only [crossingDensity, ← hs, hf _ greenFn_memE, hf _ (ρ.etaEpsT4_memE ε)]

private def triple (u : T4) (p : T4 × T4) :=
  invSqKer (u - p.1) * invSqKer (p.1 - p.2) * invSqKer (p.2 - 0)

private lemma integrable_triple (u : T4) :
    Integrable (triple u) (paperMeasure.prod paperMeasure) :=
  integrable_localTripleProduct u 0

private lemma ae_regular (u : T4) :
    ∀ᵐ p ∂paperMeasure.prod paperMeasure, u - p.1 ≠ 0 ∧ p.1 - p.2 ≠ 0 ∧ p.2 ≠ 0 := by
  have hn (x : T4) : ∀ᵐ y ∂paperMeasure, y ≠ x := compl_mem_ae_iff.mpr (paperMeasure_singleton x)
  apply (Measure.ae_prod_iff_ae_ae (by
    simp only [ne_eq]
    exact (measurableSet_eq_fun (measurable_const.sub measurable_fst) measurable_const).compl.inter
      ((measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl))).mpr
  filter_upwards [hn u] with x hx
  filter_upwards [hn x, hn 0] with y hy hy0
  exact ⟨sub_ne_zero.mpr (Ne.symm hx), sub_ne_zero.mpr (Ne.symm hy), hy0⟩

private lemma exists_triple_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : T4,
      ∀ᵐ p ∂paperMeasure.prod paperMeasure,
        ‖crossingDensity ρ ε u p‖ ≤ K * ε⁻¹ ^ 8 * triple u p := by
  obtain ⟨G, hG, hg⟩ := greenFn_le
  obtain ⟨E, hE, he⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  have h (x : T4) (hx : x ≠ 0) : greenFn x ≤ G * invSqKer x := by
    rw [invSqKer, ← div_eq_mul_inv]
    exact hg x (mt (torusDistSq_eq_zero_iff _).mp hx)
  refine ⟨G ^ 3 * E ^ 2, by positivity, ?_⟩
  intro ε hε hε1 u
  filter_upwards [ae_regular u] with p hp
  have hg₁ := greenFn_nonneg (u - p.1)
  have hg₂ := greenFn_nonneg (p.1 - p.2)
  have hg₃ := greenFn_nonneg p.2
  have he₁ := ρ.etaEpsT4_nonneg ε p.1
  have he₂ := ρ.etaEpsT4_nonneg ε (u - p.2)
  have hi₁ := invSqKer_nonneg (u - p.1)
  have hi₂ := invSqKer_nonneg (p.1 - p.2)
  have hi₃ := invSqKer_nonneg p.2
  rw [crossingDensity, Real.norm_eq_abs, abs_of_nonneg (by positivity), triple, sub_zero]
  calc
    _ ≤ G * invSqKer (u - p.1) * (G * invSqKer (p.1 - p.2)) * (G * invSqKer p.2) *
        (ε⁻¹ ^ 4 * E * (ε⁻¹ ^ 4 * E)) := by
      gcongr
      · exact h _ hp.1
      · exact h _ hp.2.1
      · exact h _ hp.2.2
      · exact he hε hε1 _
      · exact he hε hε1 _
    _ = _ := by ring

theorem integrable_crossingDensity (hε : 0 < ε) (hε1 : ε ≤ 1) (u : T4) :
    Integrable (crossingDensity ρ ε u) (paperMeasure.prod paperMeasure) := by
  obtain ⟨K, _, hk⟩ := exists_triple_bound ρ
  exact ((integrable_triple u).const_mul (K * ε⁻¹ ^ 8)).mono'
    ((measurable_crossingDensity ρ ε).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hk hε hε1 u)

private lemma exists_crossing_inner :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : T4,
      ‖u‖ ≤ 8 * ρ.radius * ε → |crossingBlock ρ ε u| ≤ K * ε⁻¹ ^ 6 := by
  obtain ⟨A, hA, ha⟩ := exists_triple_bound ρ
  obtain ⟨B, hB, hb⟩ := localTripleCellIntegral_le_scale
  have hr := ρ.radius_pos
  refine ⟨A * B * (10 * ρ.radius) ^ 2, by positivity, ?_⟩
  intro ε hε hε1 u hu
  let r := 10 * ρ.radius * ε
  let S := Metric.ball (0 : T4) r
  have hr' : 0 < r := by unfold r; positivity
  have hx : u ∈ S := by
    rw [show S = Metric.ball 0 r from rfl, Metric.mem_ball, dist_zero_right]
    unfold r
    linarith [mul_pos hr hε]
  have h0 : (0 : T4) ∈ S := Metric.mem_ball_self hr'
  have hm : MeasurableSet S := measurableSet_ball
  have h4 : dist (0 : T4) 0 ≤ 4 * r := by rw [dist_self]; positivity
  have hs : ∀ p, crossingDensity ρ ε u p ≠ 0 → p ∈ S ×ˢ S := by
    intro p hp
    have hη := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2)
    have h1 := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hη.1
    have h2 := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hη.2
    have h3 := norm_sub_le u (u - p.2)
    rw [sub_sub_cancel] at h3
    simp only [S, mem_prod, Metric.mem_ball, dist_zero_right, r]
    constructor <;> linarith [mul_pos hr hε]
  have ht := (integrable_triple u).indicator (hm.prod hm)
  rw [crossingBlock, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ht.const_mul (A * ε⁻¹ ^ 8)) ?_).trans ?_
  · filter_upwards [ha hε hε1 u] with p hp
    by_cases hmem : p ∈ S ×ˢ S
    · rwa [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, not_ne_iff.mp (mt (hs p) hmem), norm_zero, mul_zero]
  · rw [integral_const_mul, integral_indicator (hm.prod hm), ← Measure.prod_restrict]
    have hi : Integrable (triple u) ((paperMeasure.restrict S).prod (paperMeasure.restrict S)) :=
      (integrable_triple u).mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    rw [integral_prod _ hi]
    calc
      _ ≤ A * ε⁻¹ ^ 8 * (B * r ^ 2) := mul_le_mul_of_nonneg_left
        (hb r hr' 0 0 0 0 u 0 hx h0 h4 h4 h4) (by positivity)
      _ = _ := by unfold r; field_simp

private lemma exists_crossing_outer :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ∀ u : T4,
      8 * ρ.radius * ε < ‖u‖ → |crossingBlock ρ ε u| ≤ K * ‖u‖⁻¹ ^ 6 := by
  obtain ⟨C, hC, hc⟩ := exists_greenFn_norm_bound
  refine ⟨(4 * C) ^ 3, by positivity, ?_⟩
  intro ε hε u hu
  have hr := mul_pos ρ.radius_pos hε
  have hp : 0 < ‖u‖ := by linarith
  have hg (x : T4) (hx : ‖u‖ / 2 ≤ ‖x‖) :
      |greenFn x| ≤ 4 * C * ‖u‖⁻¹ ^ 2 := by
    apply (hc x (norm_pos_iff.mp ((half_pos hp).trans_le hx))).trans
    calc
      _ ≤ C * (‖u‖ / 2)⁻¹ ^ 2 := by gcongr
      _ = _ := by rw [inv_div, div_eq_mul_inv]; ring
  have hm := measurePreserving_sub_paper u
  have hi : Integrable (fun v => ρ.etaEpsT4 ε (v - u)) paperMeasure :=
    (hm.integrable_comp (ρ.measurable_etaEpsT4 ε).aestronglyMeasurable).mpr (integrable_eta ρ hε)
  have hint := ((integrable_eta ρ hε).mul_prod hi).const_mul ((4 * C) ^ 3 * ‖u‖⁻¹ ^ 6)
  rw [crossingBlock, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
  · filter_upwards with p
    have he : ρ.etaEpsT4 ε (p.2 - u) = ρ.etaEpsT4 ε (u - p.2) := by
      rw [← (ρ.etaEpsT4_memE ε).neg_invariant (u - p.2), neg_sub]
    rw [he, crossingDensity, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (ρ.etaEpsT4_nonneg _ _) (ρ.etaEpsT4_nonneg _ _))]
    by_cases hz : ρ.etaEpsT4 ε p.1 * ρ.etaEpsT4 ε (u - p.2) = 0
    · rw [hz, mul_zero, mul_zero]
    apply mul_le_mul_of_nonneg_right _
      (mul_nonneg (ρ.etaEpsT4_nonneg _ _) (ρ.etaEpsT4_nonneg _ _))
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hz
    have h1 := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε ha
    have h2 := ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hb
    have h3 := norm_add_le (u - p.1) p.1
    have h4 := norm_add_le (u - p.2) p.2
    have h5 := norm_sub_le p.1 (p.1 - p.2)
    rw [sub_add_cancel] at h3 h4
    rw [sub_sub_cancel] at h5
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (4 * C * ‖u‖⁻¹ ^ 2) * (4 * C * ‖u‖⁻¹ ^ 2) * (4 * C * ‖u‖⁻¹ ^ 2) :=
        mul_le_mul (mul_le_mul (hg _ (by linarith)) (hg _ (by linarith))
          (abs_nonneg _) (by positivity)) (hg _ (by linarith)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul, integral_prod_mul (ρ.etaEpsT4 ε) (fun v => ρ.etaEpsT4 ε (v - u)),
      hm.integral_comp (hm.measurable.measurableEmbedding (fun _ _ h => sub_left_inj.mp h))
        (ρ.etaEpsT4 ε), integral_eta_eq_one ρ hε, mul_one, mul_one]

private lemma convert_inv_sixth {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ C * a ^ 2) : a⁻¹ ^ 6 ≤ C ^ 3 * b⁻¹ ^ 3 := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ hb.le h 3).trans_eq (by ring)

/-- Pointwise primitive bound with no logarithmic loss. -/
theorem exists_crossingBlock_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : T4,
      |crossingBlock ρ ε u| ≤ K * regularizedInvCube ε u := by
  obtain ⟨A, hA, ha⟩ := exists_crossing_inner ρ
  obtain ⟨B, hB, hb⟩ := exists_crossing_outer ρ
  let S := 8 * ρ.radius
  have hS : 0 < S := mul_pos (by norm_num) ρ.radius_pos
  refine ⟨A * (4 * S ^ 2 + 1) ^ 3 + B * (4 + S⁻¹ ^ 2) ^ 3, by positivity, ?_⟩
  intro ε hε hε1 u
  have hd := torusDistSq_le_four_mul_sq_norm u
  have hp := add_pos_of_nonneg_of_pos (torusDistSq_nonneg u) (pow_pos hε 2)
  have hm := regularizedInvCube_nonneg ε u
  rw [add_mul]
  rcases le_or_gt ‖u‖ (S * ε) with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (ha hε hε1 u h).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply convert_inv_sixth hε hp
    nlinarith [pow_le_pow_left₀ (norm_nonneg u) h 2]
  · apply le_add_of_nonneg_of_le (by positivity)
    apply (hb hε u h).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply convert_inv_sixth ((mul_pos hS hε).trans h) hp
    have h' : ε ≤ S⁻¹ * ‖u‖ := (le_inv_mul_iff₀ hS).mpr h.le
    nlinarith [pow_le_pow_left₀ hε.le h' 2]

end

end Anderson4D.Prop36
