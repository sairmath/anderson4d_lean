module

public import Anderson4D.Continuum.FourPointFourier

@[expose] public section

/-!
# Integration of the external legs of a slot diagram

For any integrable real weight on internal positions, move both families
of external variables to the inside and replace each decorated Green leg
by its translated Fourier mode. The absolute integral in the external
variables is exactly the absolute value of the internal weight.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {r : ℕ}

/-- Reference measure for one family of external points. -/
abbrev legMeasure (r : ℕ) : Measure (Fin r → T4) := Measure.pi fun _ => paperMeasure

/-- One family of decorated Green legs. -/
def legs (a : Fin r → Z4) (z x : Fin r → T4) : ℂ :=
  ∏ j, greenModeFactor (a j) (z j) (x j)

lemma measurable_legs {X : Type*} [MeasurableSpace X] (a : Fin r → Z4)
    {z x : X → Fin r → T4} (hz : Measurable z) (hx : Measurable x) :
    Measurable fun w => legs a (z w) (x w) := by
  refine Finset.measurable_prod (f := fun j w => greenModeFactor (a j) (z w j) (x w j))
    Finset.univ fun j _ => ?_
  have h1 : Measurable (fun w => x w j) := (measurable_pi_apply j).comp hx
  have h2 : Measurable (fun w => z w j) := (measurable_pi_apply j).comp hz
  exact ((continuous_charT4 (a j)).measurable.comp h1).mul
    (measurable_greenFn.comp (h1.sub h2)).complex_ofReal

lemma integrable_legs (a : Fin r → Z4) (z : Fin r → T4) :
    Integrable (legs a z) (legMeasure r) :=
  Integrable.fintype_prod (μ := fun _ => paperMeasure)
    (f := fun j => greenModeFactor (a j) (z j)) fun _ => integrable_greenModeFactor _ _

lemma integral_norm_legs (a : Fin r → Z4) (z : Fin r → T4) :
    ∫ x, ‖legs a z x‖ ∂legMeasure r = 1 := by
  simp only [legs, norm_prod]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin r => T4)
    (fun j x => ‖greenModeFactor (a j) (z j) x‖)]
  simp only [integral_norm_greenModeFactor, Finset.prod_const_one]

lemma integral_legs (a : Fin r → Z4) (z : Fin r → T4) :
    ∫ x, legs a z x ∂legMeasure r = ∏ j, translatedGreenMode (a j) (z j) :=
  integral_fintype_prod_eq_prod (E := fun _ : Fin r => T4)
    (μ := fun _ => paperMeasure) (fun j => greenModeFactor (a j) (z j))

lemma norm_integral_legs_le (a : Fin r → Z4) (z : Fin r → T4) :
    ‖∏ j, translatedGreenMode (a j) (z j)‖ ≤ 1 := by
  rw [← integral_legs]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_norm_legs a z)

/-- External Fubini for a diagram with arbitrary internal variables `w`,
first slots `s w` and last slots `t w`. -/
theorem integral_external_legs {W : Type*} [MeasurableSpace W]
    {μ : Measure W} [SFinite μ] {K : W → ℝ} (hK : Integrable K μ)
    {s t : W → Fin r → T4} (hs : Measurable s) (ht : Measurable t)
    (a b : Fin r → Z4) :
    (∫ x, ∫ y, ∫ w, K w • (legs a (s w) x * legs b (t w) y)
      ∂μ ∂legMeasure r ∂legMeasure r) =
    ∫ w, K w • ((∏ j, translatedGreenMode (a j) (s w j)) *
      ∏ j, translatedGreenMode (b j) (t w j)) ∂μ := by
  let ν := (legMeasure r).prod (legMeasure r)
  let f := fun (w : W) (p : (Fin r → T4) × (Fin r → T4)) =>
    K w • (legs a (s w) p.1 * legs b (t w) p.2)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) :=
      hK.aestronglyMeasurable.comp_fst.smul
        ((measurable_legs a (hs.comp measurable_fst) (measurable_fst.comp measurable_snd)).mul
          (measurable_legs b (ht.comp measurable_fst)
            (measurable_snd.comp measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    constructor
    · exact .of_forall fun w =>
        ((integrable_legs a (s w)).mul_prod (integrable_legs b (t w))).smul (K w)
    · have he (w : W) : (∫ p, ‖f w p‖ ∂ν) = ‖K w‖ := by
        simp only [f, norm_smul, norm_mul, ν, integral_const_mul]
        rw [integral_prod_mul (fun x => ‖legs a (s w) x‖) (fun y => ‖legs b (t w) y‖),
          integral_norm_legs, integral_norm_legs, mul_one, mul_one]
      simpa only [Function.uncurry_apply_pair, he] using hK.norm
  refine (integral_prod _ hi.integral_prod_right).symm.trans ?_
  refine (integral_integral_swap hi).symm.trans ?_
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only [f, ν]
  rw [integral_smul, integral_prod_mul (legs a (s w)) (legs b (t w)),
    integral_legs, integral_legs]

end

end Anderson4D.Prop36
