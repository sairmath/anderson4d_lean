module

public import Anderson4D.Prop36.GreenMajorant
public import Anderson4D.Prop36.JointIntegrability
public import Anderson4D.Prop36.FieldScales

@[expose] public section

/-!
# Reduction of the moment formula and C3 to the raw Gaussian field law

The Green majorant and the diagonal bound on the field covariance give the
single-chain deterministic input at every nonzero scale. The zero-scale
case of regularity uses the vanishing coupling.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {M : NoiseModel} {ρ : SmoothCutoff} {ε : ℝ}

/-- Joint integrability in the assembled spatial variables, with no upper
restriction on the smoothing scale. -/
theorem integrable_detIntegrand (h : FieldMomentLaw M ρ ε) {n : ℕ}
    (κ : PartialPairing (Fin n)) :
    Integrable (fun x => (detIntegrand ρ ε n κ x : ℂ)) (pointsMeasure (Fin (n + 2))) := by
  let B := ∏ _i ∈ κ.pairSupport.filter (fun i => i < κ i), ρ.etaEpsT4 ε 0
  apply ((integrable_greenMajorant (n + 1)).mul_const B).mono'
    (measurable_detIntegrand ρ ε κ).complex_ofReal.aestronglyMeasurable
  filter_upwards with x
  rw [Complex.norm_real]
  refine (norm_detIntegrand_le ρ ε κ x).trans (mul_le_mul_of_nonneg_left ?_
    (greenMajorant_nonneg x))
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_eta_le_diagonal h _

private theorem measurePreserving_assemble (n : ℕ) :
    MeasurePreserving (fun p : T4 × T4 × (Fin n → T4) => assemble p.1 p.2.1 p.2.2)
      (paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin n))))
      (pointsMeasure (Fin (n + 2))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => T4) 0
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T4) (Fin.last n)
  have he : MeasurePreserving e (pointsMeasure (Fin (n + 2)))
      (paperMeasure.prod (pointsMeasure (Fin (n + 1)))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => paperMeasure) 0
  have hd : MeasurePreserving d (pointsMeasure (Fin (n + 1)))
      (paperMeasure.prod (pointsMeasure (Fin n))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => paperMeasure) (Fin.last n)
  have heq : (fun p : T4 × T4 × (Fin n → T4) => assemble p.1 p.2.1 p.2.2) =
      e.symm ∘ Prod.map id d.symm := by
    funext p i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e, d]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [e, d, assemble]
      · simp [e, d, assemble, show k.val ≠ n by omega]
  rw [heq]
  exact he.symm.comp ((MeasurePreserving.id paperMeasure).prod hd.symm)

variable {r : ℕ} (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)

theorem flatIntegrable_of_fieldMomentLaw (h : FieldMomentLaw M ρ ε) :
    FlatIntegrable ρ ε m := by
  intro j κ
  exact (measurePreserving_assemble (m j)).integrable_comp_of_integrable
    (integrable_detIntegrand h κ)

/-- The diagram expansion at a fixed scale under the raw Isserlis law. -/
theorem integral_prod_pmCoeff_of_fieldMomentLaw (h : FieldMomentLaw M ρ ε) (lam : ℝ) :
    (∫ ω, ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) * ∑ Γ, diagramValue ρ ε m modes Γ :=
  integral_prod_pmCoeff_of_flat modes h (flatIntegrable_of_fieldMomentLaw m h) lam

/-- C3 for all real parameters from the law at positive scales only. -/
theorem integrable_prod_pmCoeff_of_fieldMomentLaw
    (h : ∀ δ : ℝ, 0 < δ → FieldMomentLaw M ρ δ) (lam ε : ℝ) (hm : ∀ j, 1 ≤ m j) :
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) := by
  by_cases he : ε = 0
  · subst ε
    exact integrable_prod_pmCoeff_zero_scale M ρ lam m modes hm
  · have hl := fieldMomentLaw_of_ne_zero M ρ ε h he
    exact integrable_prod_pmCoeff_of_flat modes hl (flatIntegrable_of_fieldMomentLaw m hl) lam

end

end Anderson4D.Prop36
