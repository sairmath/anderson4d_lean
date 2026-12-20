module

public import Anderson4D.Prop36.Asymp.RenormPair
public import Anderson4D.Continuum.PrimitiveSymmetry

@[expose] public section

/-!
# Critical mass and convolution of the outgoing edge

An inverse fourth power outside the cutoff contributes at most one log.
Convolving the difference with the incoming Green edge then leaves an
inverse square, the input bound used at the next extraction.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

lemma norm_inv_sq_le_invSqKer {u : T4} (hu : u ≠ 0) :
    ‖u‖⁻¹ ^ 2 ≤ 4 * invSqKer u := by
  have hp := norm_pos_iff.mpr hu
  have ht := (pow_pos hp 2).trans_le (sq_norm_le_torusDistSq u)
  rw [inv_pow, invSqKer, ← div_eq_mul_inv, le_div_iff₀ ht, inv_mul_le_iff₀ (by positivity),
    mul_comm _ (4 : ℝ)]
  exact torusDistSq_le_four_mul_sq_norm u

/-- Integrate a critical bound with a locally integrable core. The exponent
`d` allows the same argument for the mass and for a weighted moment. -/
theorem exists_critical_moment :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε A : ℝ} {J : T4 → ℝ} {d : ℕ}, 0 < ε → ε ≤ 1 → 0 ≤ A →
      Measurable J → (∀ u : T4, u ≠ 0 → ‖u‖ ^ (2 + d) * |J u| ≤ A * ε⁻¹ ^ 2) →
      (∀ u : T4, u ≠ 0 → ‖u‖ ^ (4 + d) * |J u| ≤ A) →
      BlockMoment J d (K * A * (1 + |log ε|)) := by
  obtain ⟨B, hB, hb⟩ := setIntegral_invSqKer_ball_le
  obtain ⟨F, hF, hf⟩ := setIntegral_invSqKer_sq_annulus_le
  let K := 4 * B + 16 * F + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro ε A J d hε hε1 hA hm hn ho
  let S := {u : T4 | torusDistSq u ≤ ε ^ 2}
  let T := {u : T4 | ε ^ 2 ≤ torusDistSq u}
  have hS : MeasurableSet S := measurable_torusDistSq measurableSet_Iic
  have hT : MeasurableSet T := measurable_torusDistSq measurableSet_Ici
  have hi : Integrable (T.indicator fun u => invSqKer u ^ 2) paperMeasure := by
    refine (integrable_const ((ε ^ 2)⁻¹ ^ 2)).mono'
      ((measurable_invSqKer.pow_const 2).indicator hT).aestronglyMeasurable ?_
    filter_upwards with u
    by_cases hu : u ∈ T
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (invSqKer_nonneg u) (inv_anti₀ (pow_pos hε 2) hu) 2
    · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
  have h₁ := (integrable_invSqKer.indicator hS).const_mul (4 * A * ε⁻¹ ^ 2)
  have h₂ := hi.const_mul (16 * A)
  apply BlockMoment.of_majorant hm (by positivity) (h₁.add h₂)
  · intro u hu
    have hp := norm_pos_iff.mpr hu
    have hv := norm_inv_sq_le_invSqKer hu
    simp only [Pi.add_apply]
    rcases le_total (torusDistSq u) (ε ^ 2) with hs | ht
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
      rw [Set.indicator_of_mem (show u ∈ S from hs)]
      calc
        _ = ‖u‖⁻¹ ^ 2 * (‖u‖ ^ (2 + d) * |J u|) := by rw [pow_add]; field_simp
        _ ≤ (4 * invSqKer u) * (A * ε⁻¹ ^ 2) :=
          mul_le_mul hv (hn u hu) (by positivity) (by have := invSqKer_nonneg u; positivity)
        _ = _ := by ring
    · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ => invSqKer_nonneg _) _)) ?_
      rw [Set.indicator_of_mem (show u ∈ T from ht)]
      calc
        _ = (‖u‖⁻¹ ^ 2) ^ 2 * (‖u‖ ^ (4 + d) * |J u|) := by rw [pow_add]; field_simp
        _ ≤ (4 * invSqKer u) ^ 2 * A :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2) (ho u hu) (by positivity)
            (sq_nonneg _)
        _ = _ := by ring
  · intro u hu
    apply (ho u hu).trans
    exact (le_mul_of_one_le_left hA (show 1 ≤ K by unfold K; linarith)).trans
      (le_mul_of_one_le_right (mul_nonneg hK.le hA) (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul,
      integral_indicator hS, integral_indicator hT]
    calc
      _ ≤ 4 * A * ε⁻¹ ^ 2 * (B * ε ^ 2) + 16 * A * (F * (1 + |log ε|)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb ε hε) (by positivity))
          (mul_le_mul_of_nonneg_left (hf ε hε hε1) (by positivity))
      _ = 4 * B * A + 16 * F * A * (1 + |log ε|) := by field_simp
      _ ≤ _ := by
        unfold K
        linarith [mul_nonneg (mul_nonneg hB.le hA) (abs_nonneg (log ε)),
          mul_nonneg hA (abs_nonneg (log ε))]

/-- Invariance under all the coordinate symmetries used by the paper. -/
lemma memE_of_invariant {H : T4 → ℝ}
    (h : ∀ e : T4 ≃ᵐ T4, MeasurePreserving e paperMeasure paperMeasure →
      (∀ x y, e (x - y) = e x - e y) →
      (∀ f, MemEClassT4 f → ∀ x, f (e x) = f x) → ∀ x, H (e x) = H x) :
    MemEClassT4 H where
  perm_invariant σ x := by
    have hp := h _ (measurePreserving_permuteT4 σ)
      (fun a b => by simp only [permuteT4MeasurableEquiv_apply, permuteT4_sub])
      (fun f hf a => by rw [permuteT4MeasurableEquiv_apply]; exact hf.perm_invariant σ a) x
    rw [permuteT4MeasurableEquiv_apply] at hp
    exact hp
  even_coord i x := h _ (measurePreserving_coordinateFlipT4 i)
    (coordinateFlipT4_sub i) (fun _ hf => hf.even_coord i) x

theorem renormEdge_memE {J : T4 → ℝ} (hJ : MemEClassT4 J) :
    MemEClassT4 (renormEdge J) := by
  apply memE_of_invariant
  intro e he hs hf q
  unfold renormEdge
  rw [← he.integral_comp' (fun u => J u * (greenFn (e q - u) - greenFn (e q)))]
  simp only [← hs, hf _ hJ, hf _ greenFn_memE]

/-- The incoming Green edge followed by the extracted block and its difference. -/
def collapsedGreen (J : T4 → ℝ) (x : T4) : ℝ :=
  ∫ q, renormEdge J q * greenFn (x - q) ∂paperMeasure

lemma measurable_collapsedGreen {J : T4 → ℝ} (hJ : Measurable J) :
    Measurable (collapsedGreen J) :=
  (((measurable_renormEdge hJ).comp measurable_snd).mul
    (measurable_greenFn.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right.measurable

lemma collapsedGreen_memE {J : T4 → ℝ} (hJ : MemEClassT4 J) :
    MemEClassT4 (collapsedGreen J) := by
  apply memE_of_invariant
  intro e he hs hf x
  unfold collapsedGreen
  rw [← he.integral_comp' (fun q => renormEdge J q * greenFn (e x - q))]
  simp only [← hs, hf _ (renormEdge_memE hJ), hf _ greenFn_memE]

/-- The mass of the integrated outgoing edge costs at most a single log. -/
theorem exists_renormEdge_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ {J : T4 → ℝ} {ε K : ℝ}, 0 < ε → ε ≤ 1 →
      RenormProfile J ε K → BlockMoment (renormEdge J) 0 (B * K * (1 + |log ε|)) := by
  obtain ⟨B, hB, hb⟩ := exists_critical_moment
  refine ⟨B, hB, ?_⟩
  intro J ε K hε hε1 h
  apply hb hε hε1 h.nonneg (measurable_renormEdge h.measurable)
  · intro u hu
    rw [mul_comm, ← le_div_iff₀ (pow_pos (norm_pos_iff.mpr hu) _), div_eq_mul_inv, ← inv_pow]
    exact h.near _ hu
  · intro u hu
    rw [mul_comm, ← le_div_iff₀ (pow_pos (norm_pos_iff.mpr hu) _), div_eq_mul_inv, ← inv_pow]
    exact h.far _ hu

/-- After the incoming convolution one obtains a Green-type edge again.
This form can be iterated when the block lies inside another extraction. -/
theorem exists_collapsedGreen_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {J : T4 → ℝ} {ε K : ℝ}, 0 < ε → ε ≤ 1 →
      RenormProfile J ε K → ∀ x : T4, x ≠ 0 →
      Integrable (fun q => renormEdge J q * greenFn (x - q)) paperMeasure ∧
      |collapsedGreen J x| ≤ B * K * (1 + |log ε|) * invSqKer x := by
  obtain ⟨B, hB, hb⟩ := exists_renormEdge_mass
  obtain ⟨C, hC, hc⟩ := exists_renormEdge_bound
  obtain ⟨G, hG, hg⟩ := greenFn_le
  refine ⟨(4 * C + G) * B, by positivity, ?_⟩
  intro J ε K hε hε1 h x hx
  have hK := h.nonneg
  let A := B * K * (1 + |log ε|)
  have hA : 0 ≤ A := by unfold A; positivity
  have hm := hb hε hε1 h
  have hmeas := measurable_renormEdge h.measurable
  have hi := hm.integrable_zero hmeas
  obtain ⟨hid, hbd⟩ := hc (.inl rfl) hmeas (renormEdge_memE h.symmetric) hi hm hx
  have hic := hi.mul_const (greenFn x)
  have eq : (fun q => renormEdge J q * greenFn (x - q)) =
      (fun q => renormEdge J q * (greenFn (x - q) - greenFn x)) +
      (fun q => renormEdge J q * greenFn x) := by
    funext q
    simp only [Pi.add_apply, mul_sub, sub_add_cancel]
  refine ⟨eq.symm ▸ hid.add hic, ?_⟩
  rw [collapsedGreen, eq, integral_add' hid hic, integral_mul_const]
  have hm' : |∫ q, renormEdge J q ∂paperMeasure| ≤ A := by
    apply (abs_integral_le_integral_abs).trans
    simpa only [pow_zero, one_mul] using hm.mass
  have hg' : |greenFn x| ≤ G * invSqKer x := by
    rw [abs_of_nonneg (greenFn_nonneg _), invSqKer, ← div_eq_mul_inv]
    exact hg x (mt (torusDistSq_eq_zero_iff _).mp hx)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  calc
    _ ≤ C * A * ‖x‖⁻¹ ^ 2 + A * (G * invSqKer x) :=
      add_le_add hbd (mul_le_mul hm' hg' (abs_nonneg _) hA)
    _ ≤ C * A * (4 * invSqKer x) + A * (G * invSqKer x) := by
      gcongr
      exact norm_inv_sq_le_invSqKer hx
    _ = _ := by unfold A; ring

end

end Anderson4D.Prop36
