module

public import Anderson4D.Prop36.Asymp.SlotIntegral
public import Anderson4D.Prop36.Asymp.BubbleLimit

@[expose] public section

/-!
# The parallel matching on two paths with two slots each

The map from the three relative displacements and the common base point
to the four slots is a continuous group isomorphism preserving the product
of paper measures.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open MeasureTheory Set

/-- Constant lengths to keep all slot indices definitionally in `Fin 2`. -/
abbrev bubbleLengths : Fin 2 → ℕ := fun _ => 2

lemma bubbleLengths_eq : bubbleLengths = twoChains 2 2 := by
  funext j
  fin_cases j <;> rfl

/-- The two chains read the same word `ab`. -/
def parallelBubble : ChainDiagram bubbleLengths where
  partner s := ⟨s.1.rev, s.2⟩
  partner_partner := by rintro ⟨j, i⟩; simp
  partner_ne := by
    rintro ⟨j, i⟩ he
    have hh := congrArg Sigma.fst he
    exact (show ∀ j : Fin 2, j.rev ≠ j by decide) j hh

theorem parallelBubble_admissible : parallelBubble.Admissible := by
  intro j a b h
  obtain ⟨i, hi, _⟩ := h.2 a le_rfl h.1
  have hh := congrArg Sigma.fst hi
  exact (show ∀ j : Fin 2, j.rev ≠ j by decide) j hh

theorem parallelBubble_vertices : parallelBubble.vertices = {⟨0, 0⟩, ⟨0, 1⟩} := by
  ext ⟨j, i⟩
  change Fin 2 at i
  fin_cases j <;> fin_cases i <;> decide

theorem parallelBubble_histories : parallelBubble.bubbleHistories = 1 := by
  unfold ChainDiagram.bubbleHistories ChainDiagram.singletonPartition
  rw [parallelBubble_vertices]
  decide

noncomputable section

abbrev BubbleSpace := BubbleCoords × T4

/-- Input order is `((z,u,v),t)`. -/
def bubbleSlots : BubbleSpace →+ (Slot bubbleLengths → T4) where
  toFun w s :=
    if s.1 = 0 then (if s.2 = 0 then w.2 else w.2 - w.1.1)
    else (if s.2 = 0 then w.2 - w.1.2.1 else w.2 - w.1.1 - w.1.2.2)
  map_zero' := by ext s; split_ifs <;> simp
  map_add' := by
    intro x y
    funext s
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> abel

def bubbleOffsets (v : Slot bubbleLengths → T4) : BubbleSpace :=
  ((v ⟨0, 0⟩ - v ⟨0, 1⟩, v ⟨0, 0⟩ - v ⟨1, 0⟩, v ⟨0, 1⟩ - v ⟨1, 1⟩), v ⟨0, 0⟩)

lemma continuous_bubbleSlots : Continuous bubbleSlots := by
  apply continuous_pi
  intro s
  simp only [bubbleSlots, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs <;> fun_prop

lemma bubbleSlots_bijective : Function.Bijective bubbleSlots := by
  have hl : Function.LeftInverse bubbleOffsets bubbleSlots := by
    intro w
    change ((w.2 - (w.2 - w.1.1), w.2 - (w.2 - w.1.2.1),
      w.2 - w.1.1 - (w.2 - w.1.1 - w.1.2.2)), w.2) = w
    simp
  have hr : Function.RightInverse bubbleOffsets bubbleSlots := by
    intro v
    funext ⟨j, i⟩
    change Fin 2 at i
    fin_cases j <;> fin_cases i <;>
      norm_num [bubbleSlots, bubbleOffsets, bubbleLengths] <;> rfl
  exact ⟨hl.injective, hr.surjective⟩

lemma measurePreserving_bubbleSlots :
    MeasurePreserving bubbleSlots (bubbleMeasure.prod paperMeasure)
      (Measure.pi fun _ => paperMeasure) := by
  unfold bubbleMeasure
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : BorelSpace (Slot bubbleLengths → T4) := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by
    rw [paperMeasure_eq_volume, volume_pi]
    infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (paperMeasure.prod paperMeasure).IsAddHaarMeasure := by infer_instance
  let _ : (paperMeasure.prod (paperMeasure.prod paperMeasure)).IsAddHaarMeasure :=
    by infer_instance
  have hsrc : ((paperMeasure.prod (paperMeasure.prod paperMeasure)).prod
      paperMeasure).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have htgt : (Measure.pi fun _ : Slot bubbleLengths => paperMeasure).IsAddHaarMeasure :=
    by infer_instance
  apply AddMonoidHom.measurePreserving continuous_bubbleSlots bubbleSlots_bijective.surjective
  have hu {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [SFinite ν] :
      μ.prod ν univ = μ univ * ν univ := by rw [← univ_prod_univ, Measure.prod_prod]
  rw [hu, hu, hu, Measure.pi_univ, Finset.prod_const, Finset.card_univ]
  have hc : Fintype.card (Slot bubbleLengths) = 4 := by decide
  rw [hc]
  ring

end

end Anderson4D.Prop36
