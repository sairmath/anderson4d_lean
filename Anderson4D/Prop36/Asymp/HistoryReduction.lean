module

public import Anderson4D.Prop36.Asymp.AdmissibleReduction
public import Anderson4D.Prop36.Asymp.HistorySectors

@[expose] public section

/-!
# Reduction of admissible C4 to one scalar limit per ranked history

For an admissible diagram `D`, the slot measure is the product of paper
measures, equivalently volume. Its weight is `greenProduct D w *
etaProduct ρ ε D w`. A history sector uses the strictly closest pair of
current blocks at every rank. The slot mass per unit volume is, up to a
vanishing normalized error, the sum of the masses of these disjoint sectors.
All histories have the same target, including the simplex factor `1/s!`.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

variable {a b : ℕ} (ρ : SmoothCutoff) (D : ChainDiagram (twoChains a b))

/-- Normalized mass per unit volume in a single history sector. -/
def historyMass (l : List (BlockMerge (twoChains a b))) (ε : ℝ) : ℂ :=
  (↑|Real.log ε| : ℂ)⁻¹ ^ ((a + b) / 2 - 1) *
    ((∫ w in historyRegion D D.singletonPartition l, slotWeightFn D ρ ε w) /
      (↑(paperMeasure.real Set.univ) : ℂ))

def historyConstant (s : ℕ) : ℂ := (((1 / (8 * Real.pi ^ 2)) ^ s / s.factorial : ℝ) : ℂ)

private lemma boundary_zero (hm : ∀ j, 1 ≤ twoChains a b j) (w : Slot (twoChains a b) → T4) :
    boundaryModes hm ![(0 : Z4 × Z4), 0] w = 1 := by
  simp [boundaryModes, Fin.prod_univ_two, translatedGreenMode_eq]

/-- The union of the ranked sectors captures the leading term. -/
theorem tendsto_scaledMass_sub_historySum (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : D.Admissible) (hv : 2 ≤ D.vertices.card) :
    Tendsto (fun ε => scaledMass ρ D ε - ∑ l ∈ rankedMerges D, historyMass ρ D l ε)
      (𝓝[>] 0) (𝓝 0) := by
  have : Nonempty (Slot (twoChains a b)) := ⟨⟨0, ⟨0, ha⟩⟩⟩
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  let R := historyRegion D D.singletonPartition
  let S := ⋃ l ∈ rankedMerges D, R l
  have hR (l) (_ : l ∈ rankedMerges D) : MeasurableSet (R l) := measurableSet_historyRegion D _ _
  have hS : MeasurableSet S := MeasurableSet.biUnion (rankedMerges D).countable_toSet hR
  obtain ⟨A, _, h⟩ := tendsto_scaledDiagram_sub_sector ρ 0 0 hm hd hv
  have hc (ε : ℝ) : CoversCritical D ρ A ε 0 S := by
    intro w hw _ hg
    obtain ⟨l, hl, hw'⟩ := exists_historyRegion_of_not_bad D hd hv
      (slChain_valid _) card_sub_one_add_one (mem_exactSet_slChain hw) hg
    exact Set.mem_iUnion₂.mpr ⟨l, hl, hw'⟩
  have ht := (h 0 (fun _ => S) (.of_forall fun ε => ⟨hS, hc ε⟩)).div_const
    (↑(paperMeasure.real Set.univ) : ℂ)
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε hε1
  have hi := integrable_slotWeightFn D ρ hd hε hε1
  have hsum : (∫ w in S, slotWeightFn D ρ ε w) =
      ∑ l ∈ rankedMerges D, ∫ w in R l, slotWeightFn D ρ ε w :=
    integral_biUnion_finset _ hR (pairwiseDisjoint_historyRegion D) (fun _ _ => hi.integrableOn)
  rw [scaledDiagram, diagramValue_eq_volume D hm _ ρ hε hd]
  simp only [slotIntegrand, boundary_zero, one_mul]
  change (_ * (∫ w, slotWeightFn D ρ ε w) - _ * (∫ w in S, slotWeightFn D ρ ε w)) / _ = _
  rw [hsum, sub_div, scaledMass, slotMass, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  simp only [historyMass, R, mul_div_assoc]

theorem tendsto_scaledMass_of_histories (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : D.Admissible) (hv : 2 ≤ D.vertices.card)
    (h : ∀ l ∈ rankedMerges D, Tendsto (historyMass ρ D l) (𝓝[>] 0)
      (𝓝 (historyConstant ((a + b) / 2 - 1)))) :
    Tendsto (scaledMass ρ D) (𝓝[>] 0) (𝓝 (leadingMass D)) := by
  have ht := (tendsto_scaledMass_sub_historySum ρ D ha hb hd hv).add (tendsto_finsetSum _ h)
  rw [zero_add, Finset.sum_const, nsmul_eq_mul, card_rankedMerges, mul_comm] at ht
  simpa only [sub_add_cancel, historyConstant, leadingMass] using ht

/-- Exact admissible hypothesis of `covariance_of_diagram_limits` from the
mode-independent limit for each ranked history of length at least one. -/
theorem admissible_limits_of_history_masses (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ∀ Γ : ChainDiagram (twoChains a b), Γ.Admissible → 2 ≤ Γ.vertices.card →
      ∀ l ∈ rankedMerges Γ, Tendsto (historyMass ρ Γ l) (𝓝[>] 0)
        (𝓝 (historyConstant ((a + b) / 2 - 1)))) (u v : Z4 × Z4) :
    ∀ Γ : ChainDiagram (twoChains a b), Γ.Admissible →
      Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ)) :=
  admissible_limits_of_positive_masses ρ ha hb
    (fun Γ hd hv _ => tendsto_scaledMass_of_histories ρ Γ ha hb hd hv (h Γ hd hv)) u v

end

end Anderson4D.Prop36
