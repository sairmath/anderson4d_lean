module

public import Anderson4D.Prop36.WickMoment
public import Anderson4D.Continuum.PeriodizedCovariance

@[expose] public section

/-!
# Spatially uniform first moments of products of Wick factors

At a fixed smoothing scale the covariance is bounded by its diagonal.
Duplicate the family of chains to bound the second moment by a finite
sum of powers of this bound. This gives a spatially uniform majorant
without taking a supremum of the random field.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram

variable {M : NoiseModel} {ρ : SmoothCutoff} {ε : ℝ}

/-- Cauchy-Schwarz for two translates, using just the raw second moments. -/
theorem norm_eta_le_diagonal (h : FieldMomentLaw M ρ ε) (z : T4) :
    ‖ρ.etaEpsT4 ε z‖ ≤ ρ.etaEpsT4 ε 0 := by
  let X := fun x ω => M.xiEps ρ ε ω x
  have hi (x y : T4) : Integrable (fun ω => X x ω * X y ω) := by
    simpa only [gaussianListProduct_cons, gaussianListProduct_nil, mul_one] using
      (show Integrable (fun ω => gaussianListProduct X [x, y] ω) from h.integrable_listProduct _)
  have he (x y : T4) : (∫ ω, X x ω * X y ω) = ρ.etaEpsT4 ε (x - y) := by
    simpa [X] using h.integral_listProduct [x, y]
  have hh := integral_mono ((hi z 0).add (hi z 0)) ((hi z z).add (hi 0 0))
    (show (fun ω => X z ω * X 0 ω) + (fun ω => X z ω * X 0 ω) ≤
      (fun ω => X z ω * X z ω) + (fun ω => X 0 ω * X 0 ω) from by
      intro ω
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (X z ω - X 0 ω)])
  simp only [Pi.add_def] at hh
  rw [integral_add (hi z 0) (hi z 0), integral_add (hi z z) (hi 0 0),
    he, he, he, sub_self, sub_self, sub_zero] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg ε z)]
  linarith

variable {r : ℕ} {m : Fin r → ℕ} (κ : ∀ j, PartialPairing (Fin (m j)))

/-- Uniform bound on the absolute value of the expectation. -/
theorem exists_norm_integral_prod_wickAt_le (h : FieldMomentLaw M ρ ε) :
    ∃ B : ℝ, ∀ xt : ∀ j, Fin (m j + 2) → T4,
      ‖∫ ω, ∏ j, wickAt M ρ ε (κ j) (xt j) ω‖ ≤ B := by
  refine ⟨∑ π : CrossMatching κ, ∏ _s ∈ (join π).crossReps, ρ.etaEpsT4 ε 0, fun xt => ?_⟩
  rw [integral_prod_wickAt κ xt h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_eta_le_diagonal h _

private def twice (r : ℕ) : Fin (r + r) → Fin r :=
  Fin.addCases (motive := fun _ => Fin r) id id

private theorem prod_twice (f : Fin r → ℝ) : (∏ j, f (twice r j)) = (∏ j, f j) ^ 2 := by
  rw [Fin.prod_univ_add]
  simp only [twice, Fin.addCases_left, Fin.addCases_right, id_eq, sq]

/-- Uniform bound on the expectation of the absolute value, suitable for
Tonelli's theorem. -/
theorem exists_integral_norm_prod_wickAt_le (h : FieldMomentLaw M ρ ε) :
    ∃ B : ℝ, ∀ xt : ∀ j, Fin (m j + 2) → T4,
      (∫ ω, ‖∏ j, wickAt M ρ ε (κ j) (xt j) ω‖) ≤ B := by
  let κ' : ∀ j, PartialPairing (Fin ((m ∘ twice r) j)) := fun j => κ (twice r j)
  obtain ⟨B, hB⟩ := exists_norm_integral_prod_wickAt_le κ' h
  refine ⟨1 + B, fun xt => ?_⟩
  let W := fun ω => ∏ j, wickAt M ρ ε (κ j) (xt j) ω
  let xt' : ∀ j, Fin ((m ∘ twice r) j + 2) → T4 := fun j => xt (twice r j)
  have he : (fun ω => ∏ j, wickAt M ρ ε (κ' j) (xt' j) ω) = fun ω => W ω ^ 2 :=
    funext fun ω => prod_twice (fun j => wickAt M ρ ε (κ j) (xt j) ω)
  have hi := integrable_prod_wickAt κ' xt' h
  have hb := hB xt'
  rw [he] at hi hb
  calc
    _ ≤ ∫ ω, (1 : ℝ) + W ω ^ 2 := by
      apply integral_mono (integrable_prod_wickAt κ xt h).norm ((integrable_const 1).add hi)
      intro ω
      change ‖W ω‖ ≤ 1 + W ω ^ 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (W ω + 1), sq_nonneg (W ω - 1)]
    _ ≤ _ := by
      rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
      exact add_le_add_right ((le_abs_self _).trans hb) _

end

end Anderson4D.Prop36
