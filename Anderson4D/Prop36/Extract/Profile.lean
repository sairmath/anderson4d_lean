module

public import Anderson4D.Prop36.Extract.Multiplier

@[expose] public section

/-!
# Slot integral with arbitrary extractions

Both external variables can be integrated before the internal variables.
The resulting chain profiles retain the differences. In particular, a
terminal extraction produces a difference of two translated Green modes.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory

variable {r n : ℕ} {m : Fin r → ℕ} (ρ : SmoothCutoff) (ε : ℝ)

def profile (κ : PartialPairing (Fin n)) (u : Z4 × Z4) (z : Fin n → T4) : ℂ :=
  ∫ y, ∫ x, charT4 u.1 x * charT4 u.2 y *
    (detIntegrand ρ ε n κ (assemble x y z) : ℂ) ∂paperMeasure ∂paperMeasure

def density (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (v : Slot m → T4) : ℂ :=
  (∏ j, profile ρ ε (Γ.internal j) (u j) (fun i => v ⟨j, i⟩)) *
    ∏ s ∈ Γ.crossReps, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ)

variable (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m)

private theorem density_eq (v : Slot m → T4) :
    density ρ ε u Γ v =
      ∫ y, ∫ x, diagramTerm ρ ε m u Γ (x, y, v) ∂pointsMeasure (Fin r)
        ∂pointsMeasure (Fin r) := by
  let f := fun (j : Fin r) (x y : T4) => charT4 (u j).1 x * charT4 (u j).2 y *
    (detIntegrand ρ ε (m j) (Γ.internal j) (assemble x y fun i => v ⟨j, i⟩) : ℂ)
  have hx (y : Fin r → T4) :
      (∫ x, ∏ j, f j (x j) (y j) ∂pointsMeasure (Fin r)) =
        ∏ j, ∫ x, f j x (y j) ∂paperMeasure :=
    integral_fintype_prod_eq_prod (fun j x => f j x (y j)) (μ := fun _ => paperMeasure)
  simp only [density, diagramTerm, integral_mul_const]
  congr 1
  change _ = ∫ y, ∫ x, ∏ j, f j (x j) (y j) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)
  simp_rw [hx]
  exact (integral_fintype_prod_eq_prod (fun j y => ∫ x, f j x y ∂paperMeasure)
    (μ := fun _ => paperMeasure)).symm

theorem density_integrable (hε : 0 < ε) :
    Integrable (density ρ ε u Γ) (pointsMeasure (Slot m)) := by
  have h := fieldMomentLaw canonicalNoiseModel ρ hε
  have hi := integrable_diagramTerm u h (flatIntegrable_of_fieldMomentLaw m h) Γ
  rw [show density ρ ε u Γ = _ from funext (density_eq ρ ε u Γ)]
  exact hi.integral_prod_right.integral_prod_right

theorem diagramValue_eq (hε : 0 < ε) :
    diagramValue ρ ε m u Γ = ∫ v, density ρ ε u Γ v ∂pointsMeasure (Slot m) := by
  have h := fieldMomentLaw canonicalNoiseModel ρ hε
  have hi := integrable_diagramTerm u h (flatIntegrable_of_fieldMomentLaw m h) Γ
  refine (integral_spatial _ hi).symm.trans ?_
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi.integral_prod_right]
  simp_rw [density_eq]

/-- External integration when the final edge is unchanged. -/
theorem profile_green (κ : PartialPairing (Fin n)) (k : Z4 × Z4)
    (z : Fin n → T4) (a b : T4) (c : ℝ)
    (h : ∀ x y, detIntegrand ρ ε n κ (assemble x y z) =
      greenFn (x - a) * greenFn (y - b) * c) :
    profile ρ ε κ k z =
      translatedGreenMode k.1 a * translatedGreenMode k.2 b * (c : ℂ) := by
  have hp (x y : T4) : charT4 k.1 x * charT4 k.2 y *
      (detIntegrand ρ ε n κ (assemble x y z) : ℂ) =
        charT4 k.1 x * (greenFn (x - a) : ℂ) * (charT4 k.2 y * greenFn (y - b)) * c := by
    rw [h]
    push_cast
    ring
  simp only [profile, hp, integral_mul_const, integral_const_mul, translatedGreenMode]

/-- External integration for a terminal extracted interval. -/
theorem profile_difference (κ : PartialPairing (Fin n)) (k : Z4 × Z4)
    (z : Fin n → T4) (a b d : T4) (c : ℝ)
    (h : ∀ x y, detIntegrand ρ ε n κ (assemble x y z) =
      greenFn (x - a) * (greenFn (y - b) - greenFn (y - d)) * c) :
    profile ρ ε κ k z = translatedGreenMode k.1 a *
      (translatedGreenMode k.2 b - translatedGreenMode k.2 d) * (c : ℂ) := by
  have hp (x y : T4) : charT4 k.1 x * charT4 k.2 y *
      (detIntegrand ρ ε n κ (assemble x y z) : ℂ) =
        charT4 k.1 x * (greenFn (x - a) : ℂ) *
        (charT4 k.2 y * greenFn (y - b) - charT4 k.2 y * greenFn (y - d)) * c := by
    rw [h]
    push_cast
    ring
  have hi (t : T4) :
      Integrable (fun y => charT4 k.2 y * (greenFn (y - t) : ℂ)) paperMeasure := by
    refine (integrable_greenFn_sub t).ofReal.bdd_mul (c := 1)
      (continuous_charT4 _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun _ => (norm_charT4 _ _).le
  simp only [profile, hp, integral_mul_const, integral_const_mul, integral_sub (hi b) (hi d),
    translatedGreenMode]

end

end Anderson4D.Prop36.Extract
