module

public import Anderson4D.Prop36.Asymp.RenormFull
public import Anderson4D.Prop36.Asymp.RenormCollapse

@[expose] public section

/-!
# The one-chain mean at order two

Every diagram on one chain of two slots consists of the single extraction.
Its spatial integral is the double Fourier coefficient of the collapsed
Green edge, with no surviving covariance factors.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.AA

noncomputable section

open MeasureTheory Finset ChainDiagram Filter Topology

abbrev lengths : Fin 1 → ℕ := fun _ => 2

private abbrev l : Slot lengths := ⟨0, 0⟩
private abbrev r : Slot lengths := ⟨0, 1⟩

private lemma slots (s : Slot lengths) : s = l ∨ s = r := by
  revert s
  decide

private def pair : PartialPairing (Fin 2) where
  toFun := Fin.rev
  involutive := Fin.rev_rev

private lemma internal_eq (Γ : ChainDiagram lengths) : Γ.internal 0 = pair := by
  apply PartialPairing.ext
  intro i
  change Fin 2 at i
  have hl := (slots (Γ.partner l)).resolve_left (Γ.partner_ne _)
  have hr := (slots (Γ.partner r)).resolve_right (Γ.partner_ne _)
  fin_cases i
  · exact Γ.internal_of_partner hl
  · exact Γ.internal_of_partner hr

private lemma det_pair (ρ : SmoothCutoff) (ε : ℝ) (x y : T4) (v : Fin 2 → T4) :
    detIntegrand ρ ε 2 pair (assemble x y v) =
      greenFn (x - v 0) * greenFn (v 0 - v 1) *
      (greenFn (v 1 - y) - greenFn (v 0 - y)) * ρ.etaEpsT4 ε (v 0 - v 1) := by
  have hs : pair.pairSupport.filter (fun i => i < pair i) = {0} := by decide
  have he : extract pair = [(0, 1)] := by decide
  rw [detIntegrand, hs, he, Fin.prod_univ_three, prod_singleton]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.mem_singleton]
  change greenFn (x - v 0) * greenFn (v 0 - v 1) * 1 *
    (greenFn (v 1 - y) - greenFn (v 0 - y)) * ρ.etaEpsT4 ε (v 0 - v 1) = _
  rw [mul_one]

private def expand : (T4 × T4) × T4 × T4 →+ Positions lengths where
  toFun p := (fun _ => p.1.1, (fun _ => p.1.2),
    fun s => if s = l then p.2.1 + p.1.2 else p.2.1 + p.1.2 - p.2.2)
  map_zero' := by simp [funext_iff]
  map_add' := by
    intro p q
    refine Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split <;> abel

private lemma expand_surj : Function.Surjective expand := by
  rintro ⟨x, y, v⟩
  refine ⟨((x 0, y 0), v l - y 0, v l - v r), Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun j => ?_) (funext fun s => ?_))⟩
  · exact congrArg x (Subsingleton.elim _ _)
  · exact congrArg y (Subsingleton.elim _ _)
  · rcases slots s with rfl | rfl
    · exact sub_add_cancel _ _
    · change v l - y 0 + y 0 - (v l - v r) = v r
      abel

private lemma expand_preserving :
    MeasurePreserving expand ((paperMeasure.prod paperMeasure).prod (paperMeasure.prod paperMeasure))
      (spatialMeasure lengths) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (paperMeasure.prod paperMeasure).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : ((paperMeasure.prod paperMeasure).prod (paperMeasure.prod paperMeasure)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : (pointsMeasure (Fin 1)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  let _ : (pointsMeasure (Slot lengths)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  let _ : ((pointsMeasure (Fin 1)).prod (pointsMeasure (Slot lengths))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : (spatialMeasure lengths).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply AddMonoidHom.measurePreserving _ expand_surj
  · have hu {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
        (μ : Measure X) (ν : Measure Y) [SFinite ν] :
        μ.prod ν Set.univ = μ Set.univ * ν Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
    have hl : Fintype.card (Slot lengths) = 2 := by decide
    simp only [spatialMeasure, hu, pointsMeasure, Measure.pi_univ, prod_const, card_univ, hl,
      Fintype.card_fin]
    ring
  · simp only [expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact (continuous_pi fun _ => continuous_fst.fst).prodMk
      ((continuous_pi fun _ => continuous_fst.snd).prodMk
        (continuous_pi fun s => by split_ifs <;> fun_prop))

variable (ρ : SmoothCutoff) (u : Fin 1 → Z4 × Z4) (Γ : ChainDiagram lengths)

private lemma expand_term (ε : ℝ) (w : T4 × T4) (q z : T4) :
    diagramTerm ρ ε lengths u Γ (expand (w, q, z)) =
      (charT4 (u 0).1 w.1 * charT4 (u 0).2 w.2) *
        ((greenFn (w.1 - w.2 - q) *
          (pairBlock ρ ε z * (greenFn (q - z) - greenFn q)) : ℝ) : ℂ) := by
  have hs : Γ.crossReps = ∅ := by
    ext s
    simp [crossReps, Subsingleton.elim s.1 (Γ.partner s).1]
  rw [diagramTerm, hs, prod_empty, mul_one, internalTerm, Fintype.prod_unique,
    show (default : Fin 1) = 0 from rfl, internal_eq, det_pair]
  change _ * ((greenFn (w.1 - (q + w.2)) * greenFn (q + w.2 - (q + w.2 - z)) *
    (greenFn (q + w.2 - z - w.2) - greenFn (q + w.2 - w.2)) *
    ρ.etaEpsT4 ε (q + w.2 - (q + w.2 - z)) : ℝ) : ℂ) = _
  rw [show w.1 - (q + w.2) = w.1 - w.2 - q by abel, sub_sub_cancel,
    show q + w.2 - z - w.2 = q - z by abel, add_sub_cancel_right]
  congr 2
  unfold pairBlock
  ring

theorem reduction {ε : ℝ} (hε : 0 < ε) :
    diagramValue ρ ε lengths u Γ =
      fullEdgeIntegral (u 0).1 (u 0).2 (collapsedGreen (pairBlock ρ ε)) := by
  have hl := fieldMomentLaw canonicalNoiseModel ρ hε
  have hi := integrable_diagramTerm u hl (flatIntegrable_of_fieldMomentLaw lengths hl) Γ
  have hp := expand_preserving
  have he := integral_map hp.measurable.aemeasurable (f := diagramTerm ρ ε lengths u Γ)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at he
  obtain ⟨ht, hc⟩ := integral_insert_section
    (fun w : T4 × T4 => charT4 (u 0).1 w.1 * charT4 (u 0).2 w.2)
    (fun w => w.1 - w.2) greenFn (pairBlock ρ ε)
    (hp.integrable_comp_of_integrable hi) (expand_term ρ u Γ ε)
  exact (integral_spatial _ hi).symm.trans (he.trans (hc.trans (integral_prod _ ht)))

theorem tendsto_scaledSpatial :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  apply scaledSpatial_of_fullEdge u Γ (edgeGrowth_green.insert (blockGrowth_pair ρ)).frequency
    (by decide)
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact reduction ρ u Γ he

end

end Anderson4D.Prop36.AA
