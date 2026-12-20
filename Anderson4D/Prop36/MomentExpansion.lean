module

public import Anderson4D.Prop36.CoefficientProduct
public import Anderson4D.Prop36.WickMoment

@[expose] public section

/-!
# From joint integrability to the diagram formula

The only exchanges of integrals with sums are on integrable families.
In particular the sum over internal pairings stays inside the two
external integrations until almost-everywhere integrability of all the
internal sections has been established.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram

variable {r : ℕ}

/-- Spatial arguments of the joint integral, grouped in integration order. -/
abbrev Positions (m : Fin r → ℕ) := (Fin r → T4) × (Fin r → T4) × (Slot m → T4)

/-- Joint spatial measure in the moment formula. -/
abbrev spatialMeasure (m : Fin r → ℕ) : Measure (Positions m) :=
  (pointsMeasure (Fin r)).prod ((pointsMeasure (Fin r)).prod (pointsMeasure (Slot m)))

variable {M : NoiseModel} {ρ : SmoothCutoff} {ε : ℝ}
  {m : Fin r → ℕ} {modes : Fin r → Z4 × Z4}

theorem integral_spatial (f : Positions m → ℂ) (hf : Integrable f (spatialMeasure m)) :
    (∫ p, f p ∂spatialMeasure m) =
      ∫ x, ∫ y, ∫ v, f (x, y, v) ∂pointsMeasure (Slot m)
        ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r) := by
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  exact integral_prod _ hx

private theorem integral_spatial_sum {α : Type} [Fintype α] (f : α → Positions m → ℂ)
    (hf : ∀ a, Integrable (f a) (spatialMeasure m)) :
    (∫ p, ∑ a, f a p ∂spatialMeasure m) =
      ∫ x, ∫ y, ∑ a, ∫ v, f a (x, y, v) ∂pointsMeasure (Slot m)
        ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r) := by
  rw [integral_spatial _ (integrable_finsetSum _ (fun a _ => hf a))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun a => (hf a).prod_right_ae)] with x hx
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun a => (hx a).prod_right_ae)] with y hy
  exact integral_finsetSum _ (fun a _ => hy a)

/-- The common deterministic factor of all cross matchings of a fixed family. -/
def internalTerm (ρ : SmoothCutoff) (ε : ℝ) (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)
    (κ : ∀ j, PartialPairing (Fin (m j))) (p : Positions m) : ℂ :=
  ∏ j, charT4 (modes j).1 (p.1 j) * charT4 (modes j).2 (p.2.1 j) *
    (detIntegrand ρ ε (m j) (κ j)
      (assemble (p.1 j) (p.2.1 j) (fun i => p.2.2 ⟨j, i⟩)) : ℂ)

/-- The integrand of `diagramValue` on the product space. -/
def diagramTerm (ρ : SmoothCutoff) (ε : ℝ) (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) (p : Positions m) : ℂ :=
  internalTerm ρ ε m modes Γ.internal p *
    ∏ s ∈ Γ.crossReps, (ρ.etaEpsT4 ε (p.2.2 s - p.2.2 (Γ.partner s)) : ℂ)

/-- Split off the deterministic factor from a family of chain integrands. -/
theorem jointTerm_eq (κ : ∀ j, PartialPairing (Fin (m j))) (p : Positions m) (ω : M.Ω) :
    jointTerm M ρ ε m modes κ ω p.1 p.2.1 p.2.2 =
      internalTerm ρ ε m modes κ p *
        ((∏ j, wickAt M ρ ε (κ j)
          (assemble (p.1 j) (p.2.1 j) (fun i => p.2.2 ⟨j, i⟩)) ω : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod, internalTerm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [chainTerm, randIntegrand, Complex.ofReal_mul, ← mul_assoc]

/-- At fixed positions Wick's identity gives all completions of the internal pairs. -/
theorem integral_jointTerm (h : FieldMomentLaw M ρ ε)
    (κ : ∀ j, PartialPairing (Fin (m j))) (p : Positions m) :
    (∫ ω, jointTerm M ρ ε m modes κ ω p.1 p.2.1 p.2.2) =
      ∑ π : CrossMatching κ, diagramTerm ρ ε m modes (join π) p := by
  simp_rw [jointTerm_eq (modes := modes) κ p]
  rw [integral_const_mul, integral_complex_ofReal, integral_prod_wickAt _ _ h,
    Complex.ofReal_sum, Finset.mul_sum]
  simp only [diagramTerm, internal_join, Complex.ofReal_prod, assemble_varIdx]

/-- Joint integrability for each family of internal pairings. -/
def JointIntegrable (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ)
    (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4) : Prop :=
  ∀ κ, Integrable (fun q : M.Ω × Positions m =>
    jointTerm M ρ ε m modes κ q.1 q.2.1 q.2.2.1 q.2.2.2)
    (volume.prod (spatialMeasure m))

private def totalTerm (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ)
    (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4) (q : M.Ω × Positions m) : ℂ :=
  ∑ κ, jointTerm M ρ ε m modes κ q.1 q.2.1 q.2.2.1 q.2.2.2

private theorem JointIntegrable.total (hj : JointIntegrable M ρ ε m modes) :
    Integrable (totalTerm M ρ ε m modes) (volume.prod (spatialMeasure m)) :=
  integrable_finsetSum _ (fun κ _ => hj κ)

private theorem JointIntegrable.prod_ae (hj : JointIntegrable M ρ ε m modes) (lam : ℝ) :
    ∀ᵐ ω : M.Ω, (∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) *
        ∫ p, totalTerm M ρ ε m modes (ω, p) ∂spatialMeasure m := by
  filter_upwards [ae_all_iff.mpr (fun κ => (hj κ).prod_right_ae)] with ω hω
  rw [prod_pmCoeff]
  exact congrArg (_ * ·) (integral_spatial_sum _ hω).symm

/-- C3 integrability reduced to joint integrability before the spatial integration. -/
theorem integrable_prod_pmCoeff_of_joint (hj : JointIntegrable M ρ ε m modes) (lam : ℝ) :
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) := by
  apply (hj.total.integral_prod_left.const_mul ((lamEps lam ε : ℂ) ^ (∑ j, m j))).congr
  exact (hj.prod_ae lam).mono fun _ he => he.symm

/-- Exact coefficient moment expansion from the raw Gaussian moments and
the two joint integrability assertions. -/
theorem integral_prod_pmCoeff_of_joint (h : FieldMomentLaw M ρ ε)
    (hj : JointIntegrable M ρ ε m modes)
    (hd : ∀ Γ, Integrable (diagramTerm ρ ε m modes Γ) (spatialMeasure m)) (lam : ℝ) :
    (∫ ω, ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) * ∑ Γ, diagramValue ρ ε m modes Γ := by
  rw [integral_congr_ae (hj.prod_ae lam), integral_const_mul,
    ← integral_prod _ hj.total, integral_prod_symm _ hj.total]
  congr 1
  calc
    _ = ∫ p, ∑ Γ, diagramTerm ρ ε m modes Γ p ∂spatialMeasure m := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun κ => (hj κ).prod_left_ae)] with p hp
      unfold totalTerm
      rw [integral_finsetSum _ (fun κ _ => hp κ), sum_join]
      exact Finset.sum_congr rfl fun κ _ => integral_jointTerm h κ p
    _ = _ := by
      rw [integral_finsetSum _ (fun Γ _ => hd Γ)]
      exact Finset.sum_congr rfl fun Γ _ => integral_spatial _ (hd Γ)

end

end Anderson4D.Prop36
