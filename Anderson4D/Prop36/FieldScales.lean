module

public import Anderson4D.Prop36.WickMoment
public import Anderson4D.Continuum.CovarianceSymmetry
public import Anderson4D.Continuum.CovarianceDilationPositivity

@[expose] public section

/-!
# Extending the field law beyond positive scales

The global sign symmetry of the cutoff makes both the random field and
its covariance even in the scale. At zero the coupling itself kills every
positive-order coefficient.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ)

theorem symbol_neg_scale (k : Z4) : ρ.symbol (-ε) k = ρ.symbol ε k := by
  unfold SmoothCutoff.symbol fourierR4
  rw [← integral_neg_eq_self (fun x : R4 =>
    Complex.exp (-Complex.I * (∑ i, x i * (-ε * (k i : ℝ)))) * (ρ x : ℂ)) volume]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ρ.memE.neg_invariant, Pi.neg_apply, neg_mul, mul_neg, neg_neg]

theorem xiEps_neg_scale : M.xiEps ρ (-ε) = M.xiEps ρ ε := by
  funext ω z
  simp only [NoiseModel.xiEps, symbol_neg_scale]

theorem etaEpsT4_neg_scale : ρ.etaEpsT4 (-ε) = ρ.etaEpsT4 ε := by
  funext z
  unfold SmoothCutoff.etaEpsT4
  apply tsum_congr
  intro k
  let v : R4 := fun i => ε⁻¹ * (torusLift z i + 2 * Real.pi * (k i : ℝ))
  have hv : (fun i => (-ε)⁻¹ * (torusLift z i + 2 * Real.pi * (k i : ℝ))) = -v := by
    funext i
    simp [v]
  have hp : (-ε⁻¹) ^ dim = ε⁻¹ ^ dim := by unfold dim; ring
  rw [hv, ρ.eta_memE.neg_invariant, inv_neg, hp]

/-- To use the Isserlis law at arbitrary nonzero scale, it suffices to
prove it for positive parameters. -/
theorem fieldMomentLaw_of_ne_zero
    (h : ∀ δ : ℝ, 0 < δ → FieldMomentLaw M ρ δ) (hε : ε ≠ 0) : FieldMomentLaw M ρ ε := by
  rcases lt_or_gt_of_ne hε with hlt | hgt
  · have hn := h (-ε) (neg_pos.mpr hlt)
    unfold FieldMomentLaw at *
    rwa [xiEps_neg_scale, etaEpsT4_neg_scale] at hn
  · exact h ε hgt

/-- Every positive-order coefficient vanishes at zero scale, regardless
of the value of the totalized internal integral. -/
theorem pmCoeff_zero_scale (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (α β : Z4) (ω : M.Ω) :
    pmCoeff M ρ lam 0 m α β ω = 0 := by
  have hne : m ≠ 0 := by omega
  simp [pmCoeff, parametrixP, randRI, lamEps, zero_pow hne]

theorem integrable_prod_pmCoeff_zero_scale {r : ℕ} (lam : ℝ)
    (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4) (hm : ∀ j, 1 ≤ m j) :
    Integrable (fun ω => ∏ j, pmCoeff M ρ lam 0 (m j) (modes j).1 (modes j).2 ω) := by
  have he (j : Fin r) (ω : M.Ω) :=
    pmCoeff_zero_scale M ρ lam (hm j) (modes j).1 (modes j).2 ω
  simp_rw [he]
  exact integrable_const _

end

end Anderson4D.Prop36
