module

public import Anderson4D.Prop36.Asymp.BubbleCoords
public import Anderson4D.Prop36.Asymp.ExternalLegs

@[expose] public section

/-!
# The admissible parallel two-edge diagram

Here we identify the slot integral of `ab|ab` with the reduced bubble
integral, including the Fourier modes and the paper measures. This gives
the first nonconstant logarithmic asymptotic for the covariance.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real Filter Topology

variable (ρ : SmoothCutoff) {ε : ℝ}

private lemma pathGreen_two (x y : T4) (v : Fin 2 → T4) :
    pathGreen x y v = greenFn (x - v 0) * greenFn (v 0 - v 1) * greenFn (y - v 1) := by
  have he : greenFn (y - v 1) = greenFn (v 1 - y) := by
    rw [← greenFn_memE.neg_invariant, neg_sub]
  rw [he, pathGreen, Fin.prod_univ_three]
  rfl

/-- First and last pairs of slot positions, indexed by chain. -/
def bubbleEnds (i : Fin 2) (w : BubbleSpace) (j : Fin 2) : T4 :=
  bubbleSlots w ⟨j, i⟩

lemma measurable_bubbleEnds (i : Fin 2) : Measurable (bubbleEnds i) :=
  Measurable.of_eval fun j =>
    (measurable_pi_apply (⟨j, i⟩ : Slot bubbleLengths)).comp measurePreserving_bubbleSlots.measurable

private lemma bubble_integrand (ε : ℝ) (m : Fin 2 → Z4 × Z4)
    (x y : Fin 2 → T4) (w : BubbleSpace) :
    (∏ j, charT4 (m j).1 (x j) * charT4 (m j).2 (y j) *
      (pathGreen (x j) (y j) (fun i => bubbleSlots w ⟨j, i⟩) : ℂ)) *
    (∏ s ∈ parallelBubble.vertices,
      (ρ.etaEpsT4 ε (bubbleSlots w s - bubbleSlots w (parallelBubble.partner s)) : ℂ)) =
    bubbleKernel ρ ε w.1 • (legs (fun j => (m j).1) (bubbleEnds 0 w) x *
      legs (fun j => (m j).2) (bubbleEnds 1 w) y) := by
  rw [parallelBubble_vertices, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Fin.prod_univ_two, pathGreen_two, legs, greenModeFactor, bubbleEnds,
    parallelBubble, bubbleKernel, Complex.real_smul, Complex.ofReal_mul]
  have h01 : bubbleSlots w ⟨0, 0⟩ - bubbleSlots w ⟨0, 1⟩ = w.1.1 :=
    sub_sub_cancel _ _
  have h10 : bubbleSlots w ⟨0, 0⟩ - bubbleSlots w ⟨Fin.rev 0, 0⟩ = w.1.2.1 :=
    sub_sub_cancel _ _
  have h11 : bubbleSlots w ⟨0, 1⟩ - bubbleSlots w ⟨Fin.rev 0, 1⟩ = w.1.2.2 :=
    sub_sub_cancel _ _
  have h2 : bubbleSlots w ⟨1, 0⟩ - bubbleSlots w ⟨1, 1⟩ = w.1.2.2 - (w.1.2.1 - w.1.1) := by
    change w.2 - w.1.2.1 - (w.2 - w.1.1 - w.1.2.2) = _
    abel
  simp only [h01, h10, h11, h2]
  ring

private lemma bubble_external (hε : 0 < ε) (hε1 : ε ≤ 1) (m : Fin 2 → Z4 × Z4) :
    slotIntegral ρ ε bubbleLengths m parallelBubble =
      ∫ w : BubbleSpace, bubbleKernel ρ ε w.1 •
        ((∏ j, translatedGreenMode (m j).1 (bubbleEnds 0 w j)) *
          ∏ j, translatedGreenMode (m j).2 (bubbleEnds 1 w j))
      ∂(bubbleMeasure.prod paperMeasure) := by
  let _ : IsFiniteMeasure bubbleMeasure := by unfold bubbleMeasure; infer_instance
  have hi := (integrable_bubbleKernel ρ hε hε1).comp_fst paperMeasure
  refine Eq.trans ?_ (integral_external_legs hi (measurable_bubbleEnds 0)
    (measurable_bubbleEnds 1) (fun j => (m j).1) (fun j => (m j).2))
  unfold slotIntegral
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : BorelSpace BubbleSpace := inferInstance
  let _ : BorelSpace (Slot bubbleLengths → T4) := Pi.borelSpace
  rw [← measurePreserving_bubbleSlots.integral_comp
    (continuous_bubbleSlots.isClosedEmbedding bubbleSlots_bijective.injective).measurableEmbedding]
  exact integral_congr_ae (.of_forall fun w => bubble_integrand ρ ε m x y w)

/-- The exact slot integral in three relative coordinates after integration
of the common base point and the four exterior legs. -/
theorem slotIntegral_parallelBubble_eq (hε : 0 < ε) (hε1 : ε ≤ 1) (m : Fin 2 → Z4 × Z4) :
    slotIntegral ρ ε bubbleLengths m parallelBubble =
      ∫ p, bubbleKernel ρ ε p • bubbleModes (m 0).1 (m 0).2 (m 1).1 (m 1).2 p
        ∂bubbleMeasure := by
  let _ : IsFiniteMeasure bubbleMeasure := by unfold bubbleMeasure; infer_instance
  let F (w : BubbleSpace) :=
    (∏ j, translatedGreenMode (m j).1 (bubbleEnds 0 w j)) *
    ∏ j, translatedGreenMode (m j).2 (bubbleEnds 1 w j)
  have hm (i : Fin 2) (a : Fin 2 → Z4) :
      Measurable (fun w => ∏ j, translatedGreenMode (a j) (bubbleEnds i w j)) := by
    apply Finset.measurable_prod
    intro j _
    simp_rw [translatedGreenMode_eq]
    exact ((continuous_charT4 _).measurable.comp
      ((measurable_pi_apply j).comp (measurable_bubbleEnds i))).mul measurable_const
  have hmF : Measurable F := (hm 0 (fun j => (m j).1)).mul (hm 1 (fun j => (m j).2))
  have hb (w : BubbleSpace) : ‖F w‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_mul (norm_integral_legs_le (fun j => (m j).1) (bubbleEnds 0 w))
      (norm_integral_legs_le (fun j => (m j).2) (bubbleEnds 1 w)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hi : Integrable (fun w : BubbleSpace => bubbleKernel ρ ε w.1 • F w)
      (bubbleMeasure.prod paperMeasure) :=
    ((integrable_bubbleKernel ρ hε hε1).comp_fst paperMeasure).smul_bdd 1
      hmF.aestronglyMeasurable (.of_forall hb)
  rw [bubble_external ρ hε hε1]
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [integral_smul, bubbleModes]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [F, Fin.prod_univ_two]
  exact mul_mul_mul_comm _ _ _ _

/-- The parallel bubble has one ranked merge and one power of the logarithm. -/
theorem tendsto_slotIntegral_parallelBubble (m : Fin 2 → Z4 × Z4) :
    Tendsto (fun ε => |log ε|⁻¹ • slotIntegral ρ ε bubbleLengths m parallelBubble)
      (𝓝[>] 0) (𝓝 ((1 / (8 * π ^ 2) : ℝ) •
        fourPointHCoeff (m 0).1 (m 0).2 (m 1).1 (m 1).2)) := by
  refine (tendsto_bubble_modes ρ (m 0).1 (m 0).2 (m 1).1 (m 1).2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε hε1
  rw [slotIntegral_parallelBubble_eq ρ hε hε1]

end

end Anderson4D.Prop36
