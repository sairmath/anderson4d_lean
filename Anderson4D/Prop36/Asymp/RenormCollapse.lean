module

public import Anderson4D.Prop36.Asymp.RenormSpatial

@[expose] public section

/-!
# Integrating out an extracted pair of endpoints

After isolating the two displacements `q = left - next` and `z = left - right`,
the incoming kernel depends on `x - q`, where `x = previous - next`. The
remaining variables may include all other chains and both external points.
Fubini uses joint integrability before the collapse.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

/-- Take the signed inner integral first, retaining integrability of the
marginal. No value of a section at zero displacement is prescribed. -/
theorem integral_insert_section {W : Type} [MeasurableSpace W] {μ : Measure W} [SFinite μ]
    (K : W → ℂ) (x : W → T4) (F J : T4 → ℝ)
    {f : W × T4 × T4 → ℂ} (hi : Integrable f (μ.prod (paperMeasure.prod paperMeasure)))
    (he : ∀ w q z, f (w, q, z) = K w *
      ((F (x w - q) * (J z * (greenFn (q - z) - greenFn q)) : ℝ) : ℂ)) :
    Integrable (fun w => K w * (edgeConv (renormEdge J) F (x w) : ℂ)) μ ∧
    (∫ p, f p ∂μ.prod (paperMeasure.prod paperMeasure)) =
      ∫ w, K w * (edgeConv (renormEdge J) F (x w) : ℂ) ∂μ := by
  have h : (fun w => ∫ p, f (w, p) ∂paperMeasure.prod paperMeasure) =ᵐ[μ]
      fun w => K w * (edgeConv (renormEdge J) F (x w) : ℂ) := by
    filter_upwards [hi.prod_right_ae] with w hw
    rw [integral_prod _ hw, edgeConv, ← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp_rw [he, integral_const_mul, integral_complex_ofReal, integral_const_mul, renormEdge]
    rw [mul_comm (F _)]
  exact ⟨hi.integral_prod_left.congr h, (integral_prod _ hi).trans (integral_congr_ae h)⟩

variable {r : ℕ} {m n : Fin r → ℕ} {ρ : SmoothCutoff} {ε : ℝ}

/-- Exact terminal reduction in the original order of the three integrations.
The coordinate map can depend on the extracted pair and its neighbors. -/
theorem diagramValue_eq_terminalSpatial_of_insert (hε : 0 < ε)
    (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4) (Δ : ChainDiagram n) (Γ : ChainDiagram m)
    (L R : Fin r → T4 → ℝ) (H : Slot m → T4 → ℝ)
    (K : Positions m → ℂ) (x : Positions m → T4) (F J : T4 → ℝ)
    {e : Positions m × T4 × T4 → Positions n}
    (hp : MeasurePreserving e ((spatialMeasure m).prod (paperMeasure.prod paperMeasure))
      (spatialMeasure n))
    (h₁ : ∀ w q z, diagramTerm ρ ε n u Δ (e (w, q, z)) = K w *
      ((F (x w - q) * (J z * (greenFn (q - z) - greenFn q)) : ℝ) : ℂ))
    (h₂ : ∀ w, terminalTerm hm u Γ ρ ε L R H w =
      K w * (edgeConv (renormEdge J) F (x w) : ℂ)) :
    diagramValue ρ ε n u Δ = terminalSpatial hm u Γ ρ ε L R H := by
  have hl := fieldMomentLaw canonicalNoiseModel ρ hε
  have hi := integrable_diagramTerm u hl (flatIntegrable_of_fieldMomentLaw n hl) Δ
  have he := integral_map hp.measurable.aemeasurable (f := diagramTerm ρ ε n u Δ)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at he
  obtain ⟨ht, hc⟩ := integral_insert_section K x F J (hp.integrable_comp_of_integrable hi) h₁
  have hh := funext h₂
  rw [← hh] at ht hc
  exact (integral_spatial _ hi).symm.trans (he.trans (hc.trans (integral_spatial _ ht)))

end

end Anderson4D.Prop36
