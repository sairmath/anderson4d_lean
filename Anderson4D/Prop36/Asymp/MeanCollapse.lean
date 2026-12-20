module

public import Anderson4D.Prop36.Asymp.MeanKernel

@[expose] public section

/-!
# Removing all slots of one primitive block

The left displacement from the next slot, the endpoint difference,
and the internal coordinates measured from the right endpoint are
independent Haar coordinates. Integrating them in reverse order gives
exactly the convolution used in the growth estimate.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open SingleChain MeasureTheory Filter Finset

variable {n : ℕ} (hn : 1 ≤ n)

private abbrev Coords (n : ℕ) := T4 × T4 × (Fin (2 * n - 2) → T4)

private def coordMeasure (n : ℕ) :=
  paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin (2 * n - 2))))

private def expand : Coords n →+ (Fin (2 * n) → T4) where
  toFun p := primitiveAssemble n hn p.2.1 0 p.2.2 + fun _ => p.1 - p.2.1
  map_zero' := by
    funext j
    simp only [Pi.add_apply, Prod.fst_zero, Prod.snd_zero, sub_zero, add_zero,
      primitiveAssemble, assemble, Pi.zero_apply]
    split_ifs <;> rfl
  map_add' := by
    intro p r
    funext j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, primitiveAssemble, assemble]
    split_ifs <;> abel

private theorem cases_primitive (j : Fin (2 * n)) :
    j = ⟨0, by omega⟩ ∨ j = primitiveLast n hn ∨
      ∃ k, j = primitiveInternalIdx n hn k := by
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  by_cases h' : j.val = 2 * n - 1
  · exact .inr (.inl (Fin.ext h'))
  exact .inr (.inr ⟨⟨j.val - 1, by omega⟩, Fin.ext (show j.val = j.val - 1 + 1 by omega)⟩)

private theorem expand_surjective : Function.Surjective (expand hn) := by
  intro w
  let a := w ⟨0, by omega⟩
  let b := w (primitiveLast n hn)
  refine ⟨(a, a - b, fun k => w (primitiveInternalIdx n hn k) - b), ?_⟩
  funext j
  rcases cases_primitive hn j with rfl|rfl|⟨k, rfl⟩ <;>
    simp only [expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
      primitiveAssemble_zero, primitiveAssemble_last, primitiveAssemble_internal,
      sub_sub_cancel, sub_add_cancel, zero_add] <;> rfl

private theorem expand_preserving :
    MeasurePreserving (expand hn) (coordMeasure n) (pointsMeasure (Fin (2 * n))) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : BorelSpace (Fin (2 * n) → T4) := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ (m : ℕ) : (pointsMeasure (Fin m)).IsAddHaarMeasure := by
    unfold pointsMeasure
    infer_instance
  let _ : (paperMeasure.prod (pointsMeasure (Fin (2 * n - 2)))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : (coordMeasure n).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply AddMonoidHom.measurePreserving _ (expand_surjective hn)
  · have hu {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
        (μ : Measure X) (ν : Measure Y) [SFinite ν] :
        μ.prod ν Set.univ = μ Set.univ * ν Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp only [coordMeasure, hu, pointsMeasure, Measure.pi_univ, prod_const, card_univ,
      Fintype.card_fin]
    rw [← pow_succ', ← pow_succ', show 2 * n - 2 + 1 + 1 = 2 * n by omega]
  · apply continuous_pi
    intro j
    simp only [expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
      primitiveAssemble, assemble]
    split_ifs <;> fun_prop

variable (ρ : SmoothCutoff) (κ : PartialPairing (Fin (2 * n)))
    (ε : ℝ) (G : Fin (2 * n - 1) → T4 → ℝ) (F : T4 → ℝ)

/-- The section at fixed neighboring points. Joint integrability suffices
even if a particular incoming section hits the diagonal. -/
theorem integral_pinned (x y : T4) (K : ℂ)
    {f : (Fin (2 * n) → T4) → ℂ} (hi : Integrable f (pointsMeasure _))
    (he : ∀ w, f w = K * ((F (x - w ⟨0, by omega⟩) *
      (primitiveIntegrand ρ ε n hn G κ w *
        (greenFn (w (primitiveLast n hn) - y) - greenFn (w ⟨0, by omega⟩ - y))) : ℝ) : ℂ)) :
    (∫ w, f w ∂pointsMeasure _) =
      K * (edgeConv (renormEdge (pinned ρ hn κ ε G)) F (x - y) : ℂ) := by
  let μ := pointsMeasure (Fin (2 * n))
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : BorelSpace (Fin (2 * n) → T4) := Pi.borelSpace
  let _ : μ.IsAddHaarMeasure := by unfold μ pointsMeasure; infer_instance
  have ht := (measurePreserving_add_right μ (fun _ => y)).comp (expand_preserving hn)
  let g := f ∘ ((fun w => w + fun _ => y) ∘ expand hn)
  have hg : Integrable g (coordMeasure n) := ht.integrable_comp_of_integrable hi
  have heq : (∫ w, f w ∂μ) = ∫ p, g p ∂coordMeasure n := by
    have h := integral_map ht.measurable.aemeasurable (f := f)
      (by rw [ht.map_eq]; exact hi.aestronglyMeasurable)
    rw [ht.map_eq] at h
    exact h
  have hpt (q z : T4) (v : Fin (2 * n - 2) → T4) :
      g (q, z, v) = K * ((F (x - y - q) *
        (primitiveIntegrand ρ ε n hn G κ (primitiveAssemble n hn z 0 v) *
          (greenFn (q - z) - greenFn q)) : ℝ) : ℂ) := by
    simp only [g, Function.comp_apply, expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he,
      Pi.add_apply, primitiveAssemble_zero, primitiveAssemble_last,
      zero_add, add_sub_cancel_right, show z + (q - z) = q by abel,
      show x - (q + y) = x - y - q by abel, primitiveIntegrand, primitiveChainProduct,
      primitiveCovarianceProduct, add_sub_add_right_eq_sub]
  unfold coordMeasure at hg heq
  rw [heq, integral_prod _ hg, edgeConv, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with q hq
  rw [integral_prod _ hq, renormEdge, mul_comm _ (F _), ← integral_const_mul,
    ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp_rw [hpt, integral_const_mul, integral_complex_ofReal, integral_const_mul,
    integral_mul_const, pinned]

end

end Anderson4D.Prop36.Extract
