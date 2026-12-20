module

public import Anderson4D.Prop36.FieldLaw
public import Anderson4D.Prop36.MomentReduction
public import Anderson4D.Prop36.Statement

@[expose] public section

/-!
# Finite product moments of the random parametrix coefficients

At positive scale the coupling powers factor out and every perfect
matching of the chain slots contributes its diagram value exactly once.
The regularity statements apply at every real scale, as required by the
fixed-truncation interface.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable (M : NoiseModel) (ρ : SmoothCutoff) (lam : ℝ) {r : ℕ}

/-- The Wick contraction formula at fixed positions and positive scale. -/
theorem integral_prod_wickAt_of_pos {ε : ℝ} (hε : 0 < ε) {m : Fin r → ℕ}
    (κ : ∀ j, PartialPairing (Fin (m j))) (xt : ∀ j, Fin (m j + 2) → T4) :
    (∫ ω, ∏ j, wickAt M ρ ε (κ j) (xt j) ω) =
      ∑ π : ChainDiagram.CrossMatching κ, ∏ s ∈ (ChainDiagram.join π).crossReps,
        ρ.etaEpsT4 ε (xt s.1 (varIdx s.2) -
          xt ((ChainDiagram.join π).partner s).1 (varIdx ((ChainDiagram.join π).partner s).2)) :=
  integral_prod_wickAt κ xt (fieldMomentLaw M ρ hε)

/-- Integrability of every finite product of positive-order coefficients,
including the empty product, with no restriction on the smoothing scale. -/
theorem integrable_prod_pmCoeff (ε : ℝ) (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)
    (hm : ∀ j, 1 ≤ m j) :
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) :=
  integrable_prod_pmCoeff_of_fieldMomentLaw m modes (fun _ => fieldMomentLaw M ρ) lam ε hm

/-- C3 in the exact types of the two regularity fields of `Prop36Corrected`. -/
theorem coefficient_regularity :
    (∀ (ε : ℝ) (m : ℕ), 1 ≤ m → ∀ α β : Z4, Measurable (pmCoeff M ρ lam ε m α β)) ∧
    (∀ (ε : ℝ) {n : ℕ} (family : Fin n → (Z4 × Z4) × ℕ), (∀ j, 1 ≤ (family j).2) →
      Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (family j).2
        (family j).1.1 (family j).1.2 ω)) := by
  refine ⟨fun ε m _ => measurable_pmCoeff M ρ lam ε m, ?_⟩
  intro ε n family hm
  exact integrable_prod_pmCoeff M ρ lam ε (fun j => (family j).2) (fun j => (family j).1) hm

/-- Package M. The diagram formula holds for arbitrary orders and modes
at every positive scale. -/
theorem integral_prod_pmCoeff {ε : ℝ} (hε : 0 < ε)
    (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4) :
    (∫ ω, ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) * ∑ Γ : ChainDiagram m, diagramValue ρ ε m modes Γ :=
  integral_prod_pmCoeff_of_fieldMomentLaw m modes (fieldMomentLaw M ρ hε) lam

end

end Anderson4D.Prop36
