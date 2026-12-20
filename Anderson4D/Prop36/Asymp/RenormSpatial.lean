module

public import Anderson4D.Prop36.Asymp.RenormTerminal

@[expose] public section

/-!
# External positions of a terminal diagram

Translate the two endpoint families by their incident slots. The integrals
in the translated variables are independent Fourier coefficients. Both
ends use the orientation external minus internal, as in `greenModeFactor`.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4)
  (Γ : ChainDiagram m) (ρ : SmoothCutoff) (ε : ℝ)
  (L R : Fin r → T4 → ℝ) (F : Slot m → T4 → ℝ)

/-- Density with the exterior variables still present. -/
def terminalTerm (p : Positions m) : ℂ :=
  (∏ j, charT4 (u j).1 (p.1 j) * (L j (p.1 j - p.2.2 (startSlot hm j)) : ℂ)) *
  (∏ j, charT4 (u j).2 (p.2.1 j) * (R j (p.2.1 j - p.2.2 (endSlot hm j)) : ℂ)) *
  (slotForest Γ).density F p.2.2 * etaProduct ρ ε Γ p.2.2

/-- Same order of integration as in `diagramValue`. -/
def terminalSpatial : ℂ :=
  ∫ x, ∫ y, ∫ v, terminalTerm hm u Γ ρ ε L R F (x, y, v)
    ∂pointsMeasure (Slot m) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)

private def legCoords : Positions m →+ Positions m where
  toFun p := (fun j => p.1 j - p.2.2 (startSlot hm j),
    (fun j => p.2.1 j - p.2.2 (endSlot hm j)), p.2.2)
  map_zero' := by simp [funext_iff]
  map_add' := by
    intro p q
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel

private lemma legCoords_preserving :
    MeasurePreserving (legCoords hm) (spatialMeasure m) (spatialMeasure m) ∧
    MeasurableEmbedding (legCoords hm) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (pointsMeasure (Fin r)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  let _ : (pointsMeasure (Slot m)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  let _ : ((pointsMeasure (Fin r)).prod (pointsMeasure (Slot m))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : (spatialMeasure m).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e := fun p : Positions m => ((fun j => p.1 j + p.2.2 (startSlot hm j)),
    (fun j => p.2.1 j + p.2.2 (endSlot hm j)), p.2.2)
  have h₁ : Function.LeftInverse e (legCoords hm) := by intro p; simp [legCoords, e]
  have h₂ : Function.RightInverse e (legCoords hm) := by intro p; simp [legCoords, e]
  have hc : Continuous (legCoords hm) := by
    simp only [legCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    fun_prop
  have he : Measurable e := by unfold e; fun_prop
  let b : Positions m ≃ᵐ Positions m := ⟨⟨legCoords hm, e, h₁, h₂⟩, hc.measurable, he⟩
  exact ⟨AddMonoidHom.measurePreserving hc h₂.surjective rfl, b.measurableEmbedding⟩

private def legFactor (a : Fin r → Z4) (x : Fin r → T4) : ℂ :=
  ∏ j, charT4 (a j) (x j) * (L j (x j) : ℂ)

private def slotFactor (v : Slot m → T4) : ℂ :=
  terminalModes hm u 1 1 v * (slotForest Γ).density F v * etaProduct ρ ε Γ v

private lemma terminalTerm_eq (p : Positions m) :
    terminalTerm hm u Γ ρ ε L R F p =
      (fun w : Positions m => legFactor L (fun j => (u j).1) w.1 *
        (legFactor R (fun j => (u j).2) w.2.1 * slotFactor hm u Γ ρ ε F w.2.2))
        (legCoords hm p) := by
  have he (q : Z4) (x y : T4) (z : ℂ) :
      charT4 q x * z = (charT4 q (x - y) * z) * charT4 q y := by
    rw [mul_right_comm (charT4 _ _) z, ← charT4_point_add, sub_add_cancel]
  unfold terminalTerm
  have hl (j : Fin r) := he (u j).1 (p.1 j) (p.2.2 (startSlot hm j))
    (L j (p.1 j - p.2.2 (startSlot hm j)) : ℂ)
  have hr (j : Fin r) := he (u j).2 (p.2.1 j) (p.2.2 (endSlot hm j))
    (R j (p.2.1 j - p.2.2 (endSlot hm j)) : ℂ)
  simp_rw [hl, hr]
  simp only [legFactor, slotFactor, legCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    terminalModes, Pi.one_apply, mul_one, prod_mul_distrib]
  ring

theorem integral_terminalTerm :
    (∫ p, terminalTerm hm u Γ ρ ε L R F p ∂spatialMeasure m) =
      terminalIntegral hm u Γ ρ ε (fun j => edgeCoeff (L j) (u j).1)
        (fun j => edgeCoeff (R j) (u j).2) F := by
  obtain ⟨hp, he⟩ := legCoords_preserving hm
  let l := fun j => (u j).1
  let t := fun j => (u j).2
  simp_rw [terminalTerm_eq]
  rw [hp.integral_comp he (fun w => legFactor L l w.1 *
      (legFactor R t w.2.1 * slotFactor hm u Γ ρ ε F w.2.2)),
    spatialMeasure, integral_prod_mul (legFactor L l)
      (fun w : (Fin r → T4) × (Slot m → T4) => legFactor R t w.1 * slotFactor hm u Γ ρ ε F w.2),
    integral_prod_mul (legFactor R t) (slotFactor hm u Γ ρ ε F)]
  have hh (K : Fin r → T4 → ℝ) (a : Fin r → Z4) :
      (∫ x, legFactor K a x ∂pointsMeasure (Fin r)) = ∏ j, edgeCoeff (K j) (a j) :=
    integral_fintype_prod_eq_prod (fun j x => charT4 (a j) x * (K j x : ℂ))
      (μ := fun _ => paperMeasure)
  rw [hh, hh, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [slotFactor, terminalModes, prod_mul_distrib, Pi.one_apply, mul_one, l, t]
  ring

variable {Γ ρ ε L R F} {A B : Fin r → ℝ} {D : Slot m → ℝ}

private lemma integrable_legFactor (a : Fin r → Z4)
    (hL : ∀ j, Integrable (L j) paperMeasure) :
    Integrable (legFactor L a) (pointsMeasure (Fin r)) :=
  Integrable.fintype_prod (μ := fun _ => paperMeasure)
    (f := fun j x => charT4 (a j) x * (L j x : ℂ)) (fun j => integrable_edgeMode (hL j) _)

theorem integrable_terminalTerm (ρ : SmoothCutoff) (hε : 0 < ε)
    (hL : ∀ j, Integrable (L j) paperMeasure) (hR : ∀ j, Integrable (R j) paperMeasure)
    (hF : ∀ i ∈ Γ.greenEdges, Integrable (F i) paperMeasure)
    (hD : ∀ i ∈ Γ.greenEdges, 0 ≤ D i)
    (hb : ∀ i ∈ Γ.greenEdges, ∀ q, ‖edgeCoeff (F i) q‖ ≤ D i * greenModeWeight q) :
    Integrable (terminalTerm hm u Γ ρ ε L R F) (spatialMeasure m) := by
  have hi := (((slotForest Γ).modeBound hF hD hb).etaProduct_mul ρ hε Γ).left
  have hv : Integrable (slotFactor hm u Γ ρ ε F) (pointsMeasure (Slot m)) := by
    unfold slotFactor
    simp_rw [mul_assoc]
    apply hi.bdd_mul (c := 1)
    · apply Continuous.aestronglyMeasurable
      unfold terminalModes
      apply Continuous.mul <;> apply continuous_finsetProd <;> intro j _ <;>
        exact ((continuous_charT4 _).comp (continuous_apply _)).mul continuous_const
    · filter_upwards with v
      simp [terminalModes, norm_prod, norm_charT4]
  have hj := (integrable_legFactor (fun j => (u j).1) hL).mul_prod
    ((integrable_legFactor (fun j => (u j).2) hR).mul_prod hv)
  rw [show terminalTerm hm u Γ ρ ε L R F = _ from funext (terminalTerm_eq hm u Γ ρ ε L R F)]
  exact ((legCoords_preserving hm).1.integrable_comp hj.aestronglyMeasurable).mpr hj

/-- Domination for the original order of integration with both external edges.
All constants on the right are Fourier budgets. -/
theorem norm_terminalSpatial_le (ρ : SmoothCutoff) (hε : 0 < ε) (ha : Γ.Admissible)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hiL : ∀ j, Integrable (L j) paperMeasure) (hiR : ∀ j, Integrable (R j) paperMeasure)
    (hL : ∀ j, ‖edgeCoeff (L j) (u j).1‖ ≤ A j * greenModeWeight (u j).1)
    (hR : ∀ j, ‖edgeCoeff (R j) (u j).2‖ ≤ B j * greenModeWeight (u j).2)
    (hF : ∀ i ∈ Γ.greenEdges, Integrable (F i) paperMeasure)
    (hD : ∀ i ∈ Γ.greenEdges, 0 ≤ D i)
    (hb : ∀ i ∈ Γ.greenEdges, ∀ q, ‖edgeCoeff (F i) q‖ ≤ D i * greenModeWeight q) :
    ‖terminalSpatial hm u Γ ρ ε L R F‖ ≤
      ((∏ j, A j) * (∏ j, B j) * ∏ i ∈ Γ.greenEdges, D i) *
      ‖diagramValue ρ ε m u Γ‖ := by
  have hi := integrable_terminalTerm hm u ρ hε hiL hiR hF hD hb
  rw [terminalSpatial, ← integral_spatial _ hi, integral_terminalTerm]
  exact norm_terminalIntegral_le hm u ρ hε ha hA hB hL hR hF hD hb

end

end Anderson4D.Prop36
