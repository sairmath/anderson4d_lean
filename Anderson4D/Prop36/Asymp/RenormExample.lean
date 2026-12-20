module

public import Anderson4D.Prop36.Asymp.RenormDeficit
public import Anderson4D.Prop36.Asymp.RenormCollapse

@[expose] public section

/-!
# A single extraction in a connected two-chain diagram

For the word `aab|b` the pair `aa` modifies the left external edge of the
first chain. The surviving word `b|b` has no internal Green edges.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.AAB

noncomputable section

open MeasureTheory Finset ChainDiagram Filter Topology

abbrev lengths : Fin 2 → ℕ := ![3, 1]

abbrev short : Fin 2 → ℕ := fun _ => 1

abbrev a₁ : Slot lengths := ⟨0, (0 : Fin 3)⟩
abbrev a₂ : Slot lengths := ⟨0, (1 : Fin 3)⟩
abbrev b₁ : Slot lengths := ⟨0, (2 : Fin 3)⟩
abbrev b₂ : Slot lengths := ⟨1, (0 : Fin 1)⟩

def matchSlot (s : Slot lengths) : Slot lengths :=
  if s = a₁ then a₂ else if s = a₂ then a₁ else if s = b₁ then b₂ else b₁

def diagram : ChainDiagram lengths where
  partner := matchSlot
  partner_partner := by decide
  partner_ne := by decide

def survivor : ChainDiagram short where
  partner s := ⟨s.1.rev, s.2⟩
  partner_partner := by rintro ⟨i, j⟩; simp
  partner_ne := by decide

lemma survivor_admissible : survivor.Admissible := by decide

lemma not_admissible : ¬ diagram.Admissible := by decide

lemma connected : diagram.Connected := by
  intro f hf i j
  have h : f 1 = f 0 := hf b₁
  fin_cases i <;> fin_cases j <;> simp [h]

private def left : PartialPairing (Fin 3) where
  toFun := ![1, 0, 2]
  involutive := by decide

private def right : PartialPairing (Fin 1) where
  toFun := id
  involutive := fun _ => rfl

private lemma diagram_left : diagram.internal 0 = left := by
  apply PartialPairing.ext
  intro i
  change Fin 3 at i
  fin_cases i
  · exact diagram.internal_of_partner (j := 0) (i := (0 : Fin 3)) (k := (1 : Fin 3)) rfl
  · exact diagram.internal_of_partner (j := 0) (i := (1 : Fin 3)) (k := (0 : Fin 3)) rfl
  · exact PartialPairing.mem_singles.mp ((diagram.mem_singles_iff b₁).mpr (by decide))

private lemma diagram_right : diagram.internal 1 = right := by
  apply PartialPairing.ext
  intro i
  exact Subsingleton.elim (α := Fin 1) _ _

private lemma extract_left : extract left = [(0, 1)] := by
  have h : ∃ i j, IsRelFullyPaired left univ i j := by decide
  have he : selectRel left univ h = (0, 1) := by
    have hu : ∀ i j, IsRelFullyPaired left univ i j → (i, j) = (0, 1) := by decide
    exact hu _ _ (selectRel_isRelFullyPaired _ _ h)
  rw [extract, extractAux_succ_pos 2 h, he, extractAux_succ_neg 1 (by decide)]

private lemma det_left (ρ : SmoothCutoff) (ε : ℝ) (x y : T4) (v : Fin 3 → T4) :
    detIntegrand ρ ε 3 left (assemble x y v) =
      greenFn (x - v 0) * greenFn (v 0 - v 1) * greenFn (v 2 - y) *
      (greenFn (v 1 - v 2) - greenFn (v 0 - v 2)) * ρ.etaEpsT4 ε (v 0 - v 1) := by
  have hs : left.pairSupport.filter (fun i => i < left i) = {0} := by decide
  rw [detIntegrand, hs, extract_left, Fin.prod_univ_four, prod_singleton]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.mem_singleton]
  change greenFn (x - v 0) * greenFn (v 0 - v 1) * 1 * greenFn (v 2 - y) *
    (greenFn (v 1 - v 2) - greenFn (v 0 - v 2)) * ρ.etaEpsT4 ε (v 0 - v 1) = _
  rw [mul_one]

private lemma det_right (ρ : SmoothCutoff) (ε : ℝ) (x y : T4) (v : Fin 1 → T4) :
    detIntegrand ρ ε 1 right (assemble x y v) =
      greenFn (x - v 0) * greenFn (v 0 - y) := by
  have hs : right.pairSupport.filter (fun i => i < right i) = ∅ := by decide
  have he : extract right = [] := by decide
  rw [detIntegrand, hs, he, Fin.prod_univ_two, prod_empty]
  simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ite_false, mul_one]
  rfl

private abbrev first : Slot short := ⟨0, 0⟩
private abbrev second : Slot short := ⟨1, 0⟩

private def expand : Positions short × T4 × T4 →+ Positions lengths where
  toFun p := (p.1.1, p.1.2.1, fun s =>
    if s = a₁ then p.2.1 + p.1.2.2 first
    else if s = a₂ then p.2.1 + p.1.2.2 first - p.2.2
    else if s = b₁ then p.1.2.2 first else p.1.2.2 second)
  map_zero' := by simp [funext_iff]
  map_add' := by
    intro p q
    refine Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> abel

private lemma expand_surj : Function.Surjective expand := by
  rintro ⟨x, y, v⟩
  refine ⟨((x, y, fun s => if s.1 = 0 then v b₁ else v b₂), v a₁ - v b₁, v a₁ - v a₂),
    Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))⟩
  have h : ∀ t : Slot lengths, t = a₁ ∨ t = a₂ ∨ t = b₁ ∨ t = b₂ := by decide
  rcases h s with rfl | rfl | rfl | rfl
  · exact sub_add_cancel _ _
  · change v a₁ - v b₁ + v b₁ - (v a₁ - v a₂) = v a₂
    abel
  · rfl
  · rfl

private lemma expand_preserving :
    MeasurePreserving expand ((spatialMeasure short).prod (paperMeasure.prod paperMeasure))
      (spatialMeasure lengths) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (paperMeasure.prod paperMeasure).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : (pointsMeasure (Fin 2)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  have hs (m : Fin 2 → ℕ) : (spatialMeasure m).IsAddHaarMeasure := by
    let _ : (pointsMeasure (Slot m)).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
    let _ : ((pointsMeasure (Fin 2)).prod (pointsMeasure (Slot m))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    exact Measure.prod.instIsAddHaarMeasure _ _
  let _ : BorelSpace (Fin 2 → T4) := Pi.borelSpace
  let _ : BorelSpace (Slot short → T4) := Pi.borelSpace
  let _ : BorelSpace (Slot lengths → T4) := Pi.borelSpace
  let _ : BorelSpace ((Fin 2 → T4) × (Slot short → T4)) := inferInstance
  let _ : BorelSpace ((Fin 2 → T4) × (Slot lengths → T4)) := inferInstance
  let _ : BorelSpace (Positions short) := inferInstance
  let _ : BorelSpace (Positions lengths) := inferInstance
  let _ : MeasurableAdd (Positions short) := inferInstance
  let _ := hs short
  let _ := hs lengths
  let _ : ((spatialMeasure short).prod (paperMeasure.prod paperMeasure)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  apply AddMonoidHom.measurePreserving _ expand_surj
  · have hu {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
        (μ : Measure X) (ν : Measure Y) [SFinite ν] :
        μ.prod ν Set.univ = μ Set.univ * ν Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
    have hl : Fintype.card (Slot lengths) = 4 := by decide
    have ht : Fintype.card (Slot short) = 2 := by decide
    simp only [spatialMeasure, hu, pointsMeasure, Measure.pi_univ, prod_const, card_univ, hl, ht]
    ring
  · simp only [expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_pi fun s => by split_ifs <;> fun_prop))

variable (ρ : SmoothCutoff) (u : Fin 2 → Z4 × Z4)

def incoming (j : Fin 2) (ε : ℝ) : T4 → ℝ :=
  if j = 0 then collapsedGreen (pairBlock ρ ε) else greenFn

private def rest (ε : ℝ) (p : Positions short) : ℂ :=
  charT4 (u 0).1 (p.1 0) * charT4 (u 0).2 (p.2.1 0) *
  charT4 (u 1).1 (p.1 1) * charT4 (u 1).2 (p.2.1 1) *
  (greenFn (p.2.1 0 - p.2.2 first) : ℂ) *
  (greenFn (p.1 1 - p.2.2 second) : ℂ) * (greenFn (p.2.1 1 - p.2.2 second) : ℂ) *
  (ρ.etaEpsT4 ε (p.2.2 first - p.2.2 second) : ℂ)

private lemma expand_term (ε : ℝ) (p : Positions short) (q z : T4) :
    diagramTerm ρ ε lengths u diagram (expand (p, q, z)) = rest ρ u ε p *
      ((greenFn (p.1 0 - p.2.2 first - q) *
        (pairBlock ρ ε z * (greenFn (q - z) - greenFn q)) : ℝ) : ℂ) := by
  have hs : diagram.crossReps = {b₁} := by decide
  rw [diagramTerm, hs, prod_singleton, internalTerm, Fin.prod_univ_two,
    diagram_left, diagram_right]
  erw [det_left, det_right]
  let s := p.2.2 first
  let t := p.2.2 second
  change charT4 (u 0).1 (p.1 0) * charT4 (u 0).2 (p.2.1 0) *
    ((greenFn (p.1 0 - (q + s)) * greenFn (q + s - (q + s - z)) * greenFn (s - p.2.1 0) *
      (greenFn (q + s - z - s) - greenFn (q + s - s)) *
      ρ.etaEpsT4 ε (q + s - (q + s - z)) : ℝ) : ℂ) *
    (charT4 (u 1).1 (p.1 1) * charT4 (u 1).2 (p.2.1 1) *
      ((greenFn (p.1 1 - t) * greenFn (t - p.2.1 1) : ℝ) : ℂ)) *
    (ρ.etaEpsT4 ε (s - t) : ℂ) = _
  rw [show p.1 0 - (q + s) = p.1 0 - s - q by abel, sub_sub_cancel,
    show q + s - z - s = q - z by abel, add_sub_cancel_right,
    ← greenFn_memE.neg_invariant (s - p.2.1 0), neg_sub,
    ← greenFn_memE.neg_invariant (t - p.2.1 1), neg_sub]
  simp only [rest, pairBlock, s, t, Complex.ofReal_mul]
  ring

lemma one_le_short : ∀ j, 1 ≤ short j := fun _ => le_rfl

private lemma collapsed_term (ε : ℝ) (p : Positions short) :
    terminalTerm one_le_short u survivor ρ ε (fun j => incoming ρ j ε) (fun _ => greenFn)
      (fun _ => greenFn) p = rest ρ u ε p *
        (edgeConv (renormEdge (pairBlock ρ ε)) greenFn (p.1 0 - p.2.2 first) : ℂ) := by
  have hg : survivor.greenEdges = ∅ := by decide
  have he : survivor.etaReps = {first} := by decide
  rw [terminalTerm, Fin.prod_univ_two, Fin.prod_univ_two, EdgeForest.density,
    show (slotForest survivor).links = ∅ from hg, prod_empty, etaProduct_eq_prod, he, prod_singleton]
  change charT4 (u 0).1 (p.1 0) * (collapsedGreen (pairBlock ρ ε) (p.1 0 - p.2.2 first) : ℂ) *
    (charT4 (u 1).1 (p.1 1) * (greenFn (p.1 1 - p.2.2 second) : ℂ)) *
    (charT4 (u 0).2 (p.2.1 0) * (greenFn (p.2.1 0 - p.2.2 first) : ℂ) *
      (charT4 (u 1).2 (p.2.1 1) * (greenFn (p.2.1 1 - p.2.2 second) : ℂ))) *
    1 * (ρ.etaEpsT4 ε (p.2.2 first - p.2.2 second) : ℂ) = rest ρ u ε p *
      (collapsedGreen (pairBlock ρ ε) (p.1 0 - p.2.2 first) : ℂ)
  unfold rest
  ring

theorem reduction {ε : ℝ} (hε : 0 < ε) :
    diagramValue ρ ε lengths u diagram =
      terminalSpatial one_le_short u survivor ρ ε (fun j => incoming ρ j ε)
        (fun _ => greenFn) (fun _ => greenFn) :=
  diagramValue_eq_terminalSpatial_of_insert hε one_le_short u diagram survivor _ _ _ (rest ρ u ε)
    (fun p => p.1 0 - p.2.2 first) greenFn (pairBlock ρ ε) expand_preserving
    (expand_term ρ u ε) (collapsed_term ρ u ε)

theorem tendsto_scaledSpatial :
    Tendsto (scaledSpatial ρ u diagram) (𝓝[>] 0) (𝓝 0) := by
  have hi (j : Fin 2) : FrequencyGrowth (incoming ρ j) 0 := by
    unfold incoming
    by_cases h : j = 0
    · simp only [ite_eq_left h]
      exact (edgeGrowth_green.insert (blockGrowth_pair ρ)).frequency
    · simp only [ite_eq_right h]
      exact edgeGrowth_green.frequency
  apply scaledSpatial_of_terminal one_le_short u (by decide) survivor_admissible
    (L := incoming ρ) (R := fun _ _ => greenFn) (F := fun _ _ => greenFn)
    (a := fun _ => 0) (b := fun _ => 0) (d := fun _ => 0) hi
    (fun _ => edgeGrowth_green.frequency) (fun _ _ => edgeGrowth_green.frequency)
  · simp [terminalExponent, Fin.sum_univ_two, lengths, short]
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact reduction ρ u he

end

end Anderson4D.Prop36.AAB
