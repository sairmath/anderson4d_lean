module

public import Anderson4D.Prop36.Extract.Multiplier

@[expose] public section

/-!
# Integrating an extracted block against a Fourier mode

Write the two endpoints as a base point and a displacement. This
separates the phase defect from the remaining chain. The adjoint
identity moves the difference to an incoming mode for a prefix block.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter

abbrev pairMeasure := paperMeasure.prod paperMeasure

theorem mode_eq (k : Z4) (z : T4) :
    translatedGreenMode k z = charT4 k z * resolvent k :=
  translatedGreenMode_eq k z

theorem norm_mode_le (k : Z4) (z : T4) : ‖translatedGreenMode k z‖ ≤ 1 := by
  rw [mode_eq, norm_mul, norm_charT4, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (resolvent_nonneg _)]
  exact resolvent_le_one k

theorem mode_integrable (k : Z4) : Integrable (translatedGreenMode k) paperMeasure := by
  simp_rw [show translatedGreenMode k = fun z => charT4 k z * (resolvent k : ℂ) from
    funext (mode_eq k)]
  exact ((continuous_charT4 k).mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem green_symm (x y : T4) : greenFn (x - y) = greenFn (y - x) := by
  rw [← greenFn_memE.neg_invariant (x - y), neg_sub]

theorem mode_integral (k : Z4) (x : T4) :
    (∫ u, (greenFn (u - x) : ℂ) * charT4 k u ∂paperMeasure) = translatedGreenMode k x := by
  simp_rw [mul_comm (greenFn _ : ℂ)]
  rfl

theorem mode_green_integrable (k : Z4) (x : T4) :
    Integrable (fun u => charT4 k u * (greenFn (u - x) : ℂ)) paperMeasure := by
  refine (integrable_greenFn_sub x).ofReal.bdd_mul (c := 1)
    (continuous_charT4 k).aestronglyMeasurable ?_
  filter_upwards with u
  exact (norm_charT4 k u).le

/-- No integrability hypothesis is needed here, since the transformed
integrand is a tensor product and the shear is invertible. -/
theorem integrate_defect (F : T4 → ℂ) (J : T4 → ℝ) (k : Z4) :
    (∫ p : T4 × T4, F p.1 * (J (p.2 - p.1) : ℂ) *
      (translatedGreenMode k p.2 - translatedGreenMode k p.1) ∂pairMeasure) =
      (∫ u, F u * charT4 k u ∂paperMeasure) * multiplier J k := by
  have hp : MeasurePreserving (MeasurableEquiv.shearSubRight T4).symm pairMeasure
      pairMeasure := by
    unfold pairMeasure
    rw [paperMeasure_eq_volume]
    exact measurePreserving_prod_add_right _ _
  rw [← hp.integral_comp', multiplier, ← mul_assoc, ← integral_mul_const,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  change F p.1 * (J (p.2 + p.1 - p.1) : ℂ) *
    (translatedGreenMode k (p.2 + p.1) - translatedGreenMode k p.1) = _
  rw [add_sub_cancel_right, mode_eq, mode_eq, phase_add]
  ring

variable {J : T4 → ℝ}

private theorem integrable_leg {F : T4 → ℂ} (hF : Integrable F paperMeasure)
    (hJ : Integrable J paperMeasure) (k : Z4) (j : T4 × T4 → T4) (hj : Measurable j) :
    Integrable (fun p : T4 × T4 =>
      F p.1 * (J (p.2 - p.1) : ℂ) * translatedGreenMode k (j p)) pairMeasure := by
  have h : Integrable (fun p : T4 × T4 => F p.1 * (J (p.2 - p.1) : ℂ)) pairMeasure := by
    have hp : MeasurePreserving (MeasurableEquiv.shearSubRight T4) pairMeasure pairMeasure := by
      unfold pairMeasure
      rw [paperMeasure_eq_volume]
      exact measurePreserving_prod_sub _ _
    exact (hp.integrable_comp_emb (MeasurableEquiv.shearSubRight T4).measurableEmbedding).mpr
      (hF.mul_prod hJ.ofReal)
  apply h.mul_bdd (c := 1)
  · simp_rw [mode_eq]
    exact (((continuous_charT4 _).measurable.comp hj).mul measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun p => norm_mode_le _ _

theorem integrate_prefix (hJ : Integrable J paperMeasure) (he : ∀ z, J (-z) = J z)
    (k : Z4) (x : T4) :
    (∫ p : T4 × T4, translatedGreenMode k p.1 * (J (p.1 - p.2) : ℂ) *
      ((greenFn (p.2 - x) : ℂ) - greenFn (p.1 - x)) ∂pairMeasure) =
      translatedGreenMode k x * multiplier J k := by
  let F := fun u => (greenFn (u - x) : ℂ)
  let f := fun p : T4 × T4 => F p.1 * (J (p.2 - p.1) : ℂ)
  have h₁ := integrable_leg (integrable_greenFn_sub x).ofReal hJ k _ measurable_fst
  have h₂ := integrable_leg (integrable_greenFn_sub x).ofReal hJ k _ measurable_snd
  let g := fun p : T4 × T4 => f p * translatedGreenMode k p.2
  let t := fun p : T4 × T4 => f p * translatedGreenMode k p.1
  calc
    _ = ∫ p, (g p.swap - t p) ∂pairMeasure := by
      apply integral_congr_ae
      filter_upwards with p
      have ha : J (p.2 - p.1) = J (p.1 - p.2) := by rw [← he (p.2 - p.1), neg_sub]
      dsimp [g, t, f, F]
      rw [ha]
      ring
    _ = ∫ p, (g p - t p) ∂pairMeasure := by
      have hi : Integrable (fun p : T4 × T4 => g p.swap) pairMeasure := h₂.swap
      have ht : Integrable t pairMeasure := h₁
      have hg : Integrable g pairMeasure := h₂
      rw [integral_sub hi ht, integral_sub hg ht, integral_prod_swap]
    _ = _ := by
      simp only [g, t, f, ← mul_sub]
      rw [integrate_defect, mode_integral]

theorem integrate_suffix (he : ∀ z, J (-z) = J z) (k : Z4) (x : T4) :
    (∫ p : T4 × T4, (greenFn (x - p.1) : ℂ) * (J (p.1 - p.2) : ℂ) *
      (translatedGreenMode k p.2 - translatedGreenMode k p.1) ∂pairMeasure) =
      translatedGreenMode k x * multiplier J k := by
  have ha (u v : T4) : J (u - v) = J (v - u) := by rw [← he (u - v), neg_sub]
  simp_rw [green_symm x]
  conv_lhs => enter [2, p]; rw [ha]
  rw [integrate_defect (fun u => (greenFn (u - x) : ℂ)), mode_integral]

/-- With no surviving slots the last integration is a scalar. -/
theorem integrate_full (he : ∀ z, J (-z) = J z) (a b : Z4) :
    (∫ p : T4 × T4, translatedGreenMode a p.1 * (J (p.1 - p.2) : ℂ) *
      (translatedGreenMode b p.2 - translatedGreenMode b p.1) ∂pairMeasure) =
      (∫ u, translatedGreenMode a u * charT4 b u ∂paperMeasure) * multiplier J b := by
  conv_lhs => enter [2, p]; rw [← he, neg_sub]
  exact integrate_defect _ _ _

end

end Anderson4D.Prop36.Extract
