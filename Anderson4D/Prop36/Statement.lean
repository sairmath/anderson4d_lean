module

public import Anderson4D.Parametrix.Random
public import Anderson4D.Continuum.FourPointCoefficient
public import Anderson4D.Prop36.Table

@[expose] public section

/-!
# The corrected Proposition 3.6 (blueprint node S1)

Deng–Shen's Proposition 3.6 as printed (frozen in `Main/External.lean` as
`Prop36WithConstant`) asks for the Wick-factorisation error (3.26) to be
`O(λ_ε^r / |log ε|)`.  That is false for every coupling: already for
`r = 3`, orders `(1, 1, 2)` and all modes zero,
`E[P̂₁(0,0)² P̂₂(0,0)] = 2 (2π)⁴ λ_ε⁴` exactly, while (3.26) demands
`≤ C' λ_ε³ / |log ε|`.  The sharp rates are
`O(λ_ε^r |log ε|^{-1/2})` for odd `r` and `O(λ_ε^r |log ε|^{-1})` for even
`r ≥ 4`; the main theorem only uses the normalised `o(1)` form.

The corrected statement below is what the proof of the main theorem
consumes:

* one explicit global coefficient table `coeffTable lam` (no choice per
  truncation level), obeying the coefficient bound with constant one and
  the antidiagonal sums (3.28);
* measurability of every coefficient and integrability of every finite
  product, at every `ε`;
* the normalised Wick factorisation `λ_ε^{-r} (E∏ − Σ_{pairings} ∏ E[··]) → 0`
  for every fixed family of orders and modes (the mode quantifiers are
  outside the limit);
* the normalised covariance limit `λ_ε^{-2} E[P̂ P̂] → X_λ · Ĥ` for every
  fixed pair of orders and modes.
-/

namespace Anderson4D

noncomputable section

open MeasureTheory Filter Topology

/-- The full-pairing (Wick) sum of raw pair moments for a family of
`r` coefficient indices `(modes, order)`. -/
def prop36WickSum (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ) {r : ℕ}
    (family : Fin r → (Z4 × Z4) × ℕ) : ℂ :=
  ∑ κ ∈ Finset.univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
    ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
      ∫ ω, pmCoeff M ρ lam ε (family i).2 (family i).1.1 (family i).1.2 ω *
        pmCoeff M ρ lam ε (family (κ i)).2 (family (κ i)).1.1
          (family (κ i)).1.2 ω

/-- **The corrected Proposition 3.6 (blueprint S1)** at one coupling. -/
structure Prop36Corrected (M : NoiseModel) (ρ : SmoothCutoff) (lam : ℝ) : Prop where
  /-- Coefficient bound with constant one. -/
  coeff_bound : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
    |Prop36.coeffTable lam m₁ m₂| ≤
      (lam / (Real.sqrt 2 * Real.pi)) ^ (m₁ + m₂ - 2)
  /-- The antidiagonal sums (3.28). -/
  sum_identity : ∀ m : ℕ, 2 ≤ m →
    (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
        Prop36.coeffTable lam p.1 p.2) =
      if Even m then (lam / (Real.sqrt 2 * Real.pi)) ^ (m - 2) else 0
  /-- Every positive-order coefficient is measurable, at every `ε`. -/
  measurable : ∀ (ε : ℝ) (m : ℕ), 1 ≤ m → ∀ α β : Z4,
    Measurable (pmCoeff M ρ lam ε m α β)
  /-- Every finite product of positive-order coefficients is integrable,
  at every `ε`. -/
  integrable : ∀ (ε : ℝ) {r : ℕ} (family : Fin r → (Z4 × Z4) × ℕ),
    (∀ j, 1 ≤ (family j).2) →
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam ε (family j).2
      (family j).1.1 (family j).1.2 ω)
  /-- Normalised Wick factorisation (corrected (3.26)). -/
  wick : ∀ {r : ℕ} (family : Fin r → (Z4 × Z4) × ℕ),
    (∀ j, 1 ≤ (family j).2) →
    Tendsto
      (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
        ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2
            (family j).1.1 (family j).1.2 ω) -
          prop36WickSum M ρ lam ε family))
      (𝓝[>] 0) (𝓝 0)
  /-- Normalised covariance limit (corrected (3.27)). -/
  covariance : ∀ (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → ∀ α₁ β₁ α₂ β₂ : Z4,
    Tendsto
      (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
        ∫ ω, pmCoeff M ρ lam ε m₁ α₁ β₁ ω * pmCoeff M ρ lam ε m₂ α₂ β₂ ω)
      (𝓝[>] 0)
      (𝓝 ((Prop36.coeffTable lam m₁ m₂ : ℂ) * fourPointHCoeff α₁ β₁ α₂ β₂))

/-- The geometric bound in the form used by the truncation tail, with
the same constant one for every model and cutoff. -/
theorem Prop36Corrected.coeff_bound_one {M : NoiseModel} {ρ : SmoothCutoff} {lam : ℝ}
    (h : Prop36Corrected M ρ lam) (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    |Prop36.coeffTable lam m₁ m₂| ≤ 1 * (1 * lam) ^ (m₁ + m₂ - 2) := by
  have hbase : 0 ≤ lam / (Real.sqrt 2 * Real.pi) := by
    simpa using (abs_nonneg _).trans (h.coeff_bound 1 2 le_rfl (by decide))
  have hden : 1 ≤ Real.sqrt 2 * Real.pi := by
    apply one_le_mul_of_one_le_of_one_le
    · simp
    · linarith [Real.pi_gt_three]
  rw [one_mul, one_mul]
  refine (h.coeff_bound m₁ m₂ h₁ h₂).trans (pow_le_pow_left₀ hbase ?_ _)
  exact (le_mul_of_one_le_right hbase hden).trans_eq (div_mul_cancel₀ _ (by positivity))

/-- The corrected Proposition 3.6 for every positive coupling. -/
def Prop36CorrectedFamily (M : NoiseModel) (ρ : SmoothCutoff) : Prop :=
  ∀ lam : ℝ, 0 < lam → Prop36Corrected M ρ lam

end

end Anderson4D
