module

public import Anderson4D.Prop36.SpatialProduct
public import Anderson4D.Prop36.WickBound

@[expose] public section

/-!
# Joint integrability for the moment expansion

Use the uniform Wick product estimate in the noise variable first.
The remaining majorant is a constant times a product of integrable
deterministic factors, one per chain.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram

variable {M : NoiseModel} {ρ : SmoothCutoff} {ε : ℝ}
  {r : ℕ} {m : Fin r → ℕ} (modes : Fin r → Z4 × Z4)

/-- The cross covariances are bounded at a fixed smoothing scale. -/
theorem integrable_diagramTerm (h : FieldMomentLaw M ρ ε) (hf : FlatIntegrable ρ ε m)
    (Γ : ChainDiagram m) :
    Integrable (diagramTerm ρ ε m modes Γ) (spatialMeasure m) := by
  unfold diagramTerm
  apply (integrable_internalTerm hf modes Γ.internal).mul_bdd
    (c := ∏ _s ∈ Γ.crossReps, ρ.etaEpsT4 ε 0)
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro s _
    have hv (t : Slot m) : Measurable fun p : Positions m => p.2.2 t :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    exact ((ρ.measurable_etaEpsT4 ε).comp ((hv s).sub (hv (Γ.partner s)))).complex_ofReal
  · filter_upwards with p
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro s _
    rw [Complex.norm_real]
    exact norm_eta_le_diagonal h _

private def chainTuple (p : Positions m) (j : Fin r) : Fin (m j + 2) → T4 :=
  assemble (p.1 j) (p.2.1 j) (fun i => p.2.2 ⟨j, i⟩)

private theorem measurable_chainTuple (j : Fin r) :
    Measurable fun p : Positions m => chainTuple p j := by
  have hx : Measurable fun p : Positions m => p.1 j := (measurable_pi_apply _).comp measurable_fst
  have hy : Measurable fun p : Positions m => p.2.1 j :=
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  have hv : Measurable fun p : Positions m => fun i => p.2.2 ⟨j, i⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply (⟨j, i⟩ : Slot m)).comp
      (measurable_snd.comp measurable_snd)
  exact (measurable_assemble_prod (m j)).comp (hx.prodMk (hy.prodMk hv))

private theorem measurable_eval {U V W : Type} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (f : V → U → ℝ) (g : W → V)
    (hf : Measurable fun p : U × V => f p.2 p.1) (hg : Measurable g) :
    Measurable fun q : U × W => f (g q.2) q.1 :=
  hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))

private theorem measurable_wick_product (κ : ∀ j, PartialPairing (Fin (m j))) :
    Measurable fun q : M.Ω × Positions m =>
      ∏ j, wickAt M ρ ε (κ j) (chainTuple q.2 j) q.1 := by
  apply Finset.measurable_prod
  intro j _
  exact measurable_eval (wickAt M ρ ε (κ j)) (fun p : Positions m => chainTuple p j)
    (measurable_wickAt M ρ ε (κ j)) (measurable_chainTuple j)

/-- Joint integrability follows from the single-chain deterministic input. -/
theorem jointIntegrable_of_flat (h : FieldMomentLaw M ρ ε) (hf : FlatIntegrable ρ ε m) :
    JointIntegrable M ρ ε m modes := by
  intro κ
  let W (p : Positions m) (ω : M.Ω) := ∏ j, wickAt M ρ ε (κ j) (chainTuple p j) ω
  let D := internalTerm ρ ε m modes κ
  have hi : Integrable D (spatialMeasure m) := integrable_internalTerm hf modes κ
  have hm : AEStronglyMeasurable (fun q : M.Ω × Positions m => D q.2 * (W q.2 q.1 : ℂ))
      (volume.prod (spatialMeasure m)) :=
    (hi.comp_snd volume).aestronglyMeasurable.mul
      (measurable_wick_product (M := M) (ρ := ρ) (ε := ε) κ).complex_ofReal.aestronglyMeasurable
  simp_rw [jointTerm_eq (modes := modes)]
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards with p
    exact (integrable_prod_wickAt κ (chainTuple p) h).ofReal.const_mul (D p)
  · obtain ⟨B, hB⟩ := exists_integral_norm_prod_wickAt_le κ h
    apply (hi.norm.mul_const B).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards with p
    change ‖∫ ω, ‖D p * (W p ω : ℂ)‖‖ ≤ ‖D p‖ * B
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => norm_nonneg _))]
    simp only [norm_mul, Complex.norm_real, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB (chainTuple p)) (norm_nonneg (D p))

/-- Integrability of all products under the two single-field inputs. -/
theorem integrable_prod_pmCoeff_of_flat (h : FieldMomentLaw M ρ ε)
    (hf : FlatIntegrable ρ ε m) (lam : ℝ) :
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) :=
  integrable_prod_pmCoeff_of_joint (jointIntegrable_of_flat modes h hf) lam

/-- Exact expansion at every scale with the raw Isserlis law and integrable
single-chain deterministic kernels. -/
theorem integral_prod_pmCoeff_of_flat (h : FieldMomentLaw M ρ ε)
    (hf : FlatIntegrable ρ ε m) (lam : ℝ) :
    (∫ ω, ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) * ∑ Γ, diagramValue ρ ε m modes Γ :=
  integral_prod_pmCoeff_of_joint h (jointIntegrable_of_flat modes h hf)
    (integrable_diagramTerm modes h hf) lam

end

end Anderson4D.Prop36
