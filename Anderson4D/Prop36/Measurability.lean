module

public import Anderson4D.Parametrix.Measurability
public import Anderson4D.Continuum.CovariancePoissonDeterministic

@[expose] public section

/-!
# Measurability of the finite-order Fourier coefficients

Keep the sum over pairings inside the two external integrals as in
`pmCoeff`. Joint measurability then suffices even at parameters where a
totalized Bochner integral returns zero.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ) {m : ℕ}

/-- Measurability on the full tuple, including the extracted differences. -/
theorem measurable_detIntegrand (κ : PartialPairing (Fin m)) :
    Measurable (detIntegrand ρ ε m κ) := by
  have hg (i j : Fin (m + 2)) :
      Measurable fun x : Fin (m + 2) → T4 => greenFn (x i - x j) :=
    measurable_greenFn.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hd (ps : List (Fin m × Fin m)) :
      Measurable fun x : Fin (m + 2) → T4 => (ps.map (diffFactor x)).prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, diffFactor]
      exact ((hg _ _).sub (hg _ _)).mul ih
  unfold detIntegrand
  refine Measurable.mul (Measurable.mul ?_ (hd _)) ?_
  · apply Finset.measurable_prod
    intro e _
    split
    · exact measurable_const
    · exact hg _ _
  · apply Finset.measurable_prod
    intro i _
    exact (ρ.measurable_etaEpsT4 ε).comp
      ((measurable_pi_apply (varIdx i)).sub (measurable_pi_apply (varIdx (κ i))))

/-- Joint measurability of the Wick factor in the noise sample and positions. -/
theorem measurable_wickAt (κ : PartialPairing (Fin m)) :
    Measurable fun p : M.Ω × (Fin (m + 2) → T4) => wickAt M ρ ε κ p.2 p.1 := by
  have hx (i : Fin m) :
      Measurable fun p : M.Ω × (Fin (m + 2) → T4) => p.2 (varIdx i) :=
    (measurable_pi_apply _).comp measurable_snd
  unfold wickAt
  apply Finset.measurable_sum
  intro π _
  refine Measurable.mul (measurable_const.mul ?_) ?_
  · apply Finset.measurable_prod
    intro i _
    exact (ρ.measurable_etaEpsT4 ε).comp ((hx i.val).sub (hx (π i).val))
  · apply Finset.measurable_prod
    intro i _
    exact (M.measurable_xiEps_joint ρ ε).comp (measurable_fst.prodMk (hx i.val))

/-- The two external variables can be kept as parameters in the internal integral. -/
theorem measurable_randRI (κ : PartialPairing (Fin m)) :
    Measurable fun p : (M.Ω × T4) × T4 => randRI M ρ lam ε m κ p.1.2 p.2 p.1.1 := by
  have hx : Measurable fun p : ((M.Ω × T4) × T4) × (Fin m → T4) =>
      assemble p.1.1.2 p.1.2 p.2 :=
    (measurable_assemble_prod m).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hraw : StronglyMeasurable fun p : ((M.Ω × T4) × T4) × (Fin m → T4) =>
      randIntegrand M ρ ε κ (assemble p.1.1.2 p.1.2 p.2) p.1.1.1 := by
    unfold randIntegrand
    exact (((measurable_detIntegrand ρ ε κ).comp hx).mul
      ((measurable_wickAt M ρ ε κ).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hx))).stronglyMeasurable
  unfold randRI
  exact measurable_const.mul (hraw.integral_prod_right
    (ν := Measure.pi fun _ => paperMeasure)).measurable

/-- C3 measurability, for all real parameters and even order zero. -/
theorem measurable_pmCoeff (m : ℕ) (α β : Z4) :
    Measurable (pmCoeff M ρ lam ε m α β) := by
  have hp : Measurable fun p : (M.Ω × T4) × T4 =>
      parametrixP M ρ lam ε m p.1.2 p.2 p.1.1 := by
    unfold parametrixP
    exact Finset.measurable_sum _ fun κ _ => measurable_randRI M ρ lam ε κ
  have hraw : StronglyMeasurable fun p : (M.Ω × T4) × T4 =>
      charT4 α p.1.2 * charT4 β p.2 * (parametrixP M ρ lam ε m p.1.2 p.2 p.1.1 : ℂ) :=
    ((((continuous_charT4 α).measurable.comp (measurable_snd.comp measurable_fst)).mul
      ((continuous_charT4 β).measurable.comp measurable_snd)).mul
        (Complex.measurable_ofReal.comp hp)).stronglyMeasurable
  exact ((hraw.integral_prod_right (ν := paperMeasure)).integral_prod_right
    (ν := paperMeasure)).measurable

end

end Anderson4D.Prop36
