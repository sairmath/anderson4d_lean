module

public import Anderson4D.Prop36.Asymp.ShellBounds
public import Anderson4D.Prop36.Asymp.LimitSqueeze
public import Anderson4D.Prop36.SlotBridge

@[expose] public section

/-!
# Exact leading asymptotics of admissible two-chain diagrams

For the product of paper measures on slots, the integrand is
`boundaryModes hm modes w * greenProduct D w * etaProduct ρ ε D w`,
with no coupling factor. Each ranked history contributes the same mass
per unit volume, `(1/(8π²))^s / s!` for `s = |V| - 1`. Concentration and
Haar invariance give the diagonal limit for any continuous amplitude.
`SlotBridge` specializes it to the external modes of `PairLimits`.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

private lemma integral_sub_cover {X : Type*} [MeasureSpace X] {f : X → ℂ}
    (hf : Integrable f) {R S : Set X} (hr : MeasurableSet R) (hs : MeasurableSet S)
    (h : ∀ w ∈ S, f w ≠ 0 → w ∈ R) :
    (∫ w, f w) - (∫ w in S ∪ Rᶜ, f w) = (∫ w in R, f w) - (∫ w in S, f w) := by
  rw [← integral_indicator (hs.union hr.compl), ← integral_indicator hr, ← integral_indicator hs,
    ← integral_sub hf (hf.indicator (hs.union hr.compl)),
    ← integral_sub (hf.indicator hr) (hf.indicator hs)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : f w = 0
  · simp [Set.indicator, hw]
  by_cases hS : w ∈ S
  · simp [hS, h w hS hw]
  by_cases hR : w ∈ R <;> simp [hS, hR]

variable {a b : ℕ} {D : ChainDiagram (twoChains a b)}
  {l : List (BlockMerge (twoChains a b))} (ρ : SmoothCutoff)

section

variable [Nonempty (Slot (twoChains a b))]

private lemma shellMass_cast (D : ChainDiagram (twoChains a b))
    (l : List (BlockMerge (twoChains a b))) (A : ℝ) (Δ : ℕ) (ε : ℝ) :
    (shellMass ρ D l A Δ ε : ℂ) = (↑|Real.log ε| : ℂ)⁻¹ ^ ((a + b) / 2 - 1) *
      ((∫ w in mergeShell D l (etaCut A ε) Δ, slotWeightFn D ρ ε w) /
        (↑(paperMeasure.real Set.univ) : ℂ)) := by
  simp only [shellMass, slotWeightFn_eq_real, card_twoChain_vertices, Complex.ofReal_div,
    Complex.ofReal_pow, integral_complex_ofReal]
  rw [div_eq_inv_mul, inv_pow]

/-- The separated shell integral has the same normalized mass as the history
up to a vanishing error, whenever the shells enforce the desired history. -/
theorem tendsto_history_sub_shell (hm : ∀ j, 1 ≤ twoChains a b j)
    (hd : D.Admissible) (hv : 2 ≤ D.vertices.card) (hl : l ∈ rankedMerges D) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ Δ : ℕ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ mergeShell D l (etaCut A ε) Δ,
        etaWeight D ρ ε w ≠ 0 → w ∈ historyRegion D D.singletonPartition l) →
      Tendsto (fun ε => historyMass ρ D l ε - (shellMass ρ D l A Δ ε : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, h⟩ := tendsto_scaledDiagram_sub_sector ρ 0 0 hm hd hv
  refine ⟨A, hA, fun Δ hs => ?_⟩
  let R := historyRegion D D.singletonPartition l
  let S := fun ε => mergeShell D l (etaCut A ε) Δ
  have hr : MeasurableSet R := measurableSet_historyRegion _ _ _
  have hmS (ε) : MeasurableSet (S ε) := measurableSet_mergeShell _ _ _ _
  obtain ⟨Δ', hc⟩ := coversCritical_mergeShell D hd hv ρ Δ hl
  have ht := (h Δ' (fun ε => S ε ∪ Rᶜ)
    (.of_forall fun ε => ⟨(hmS ε).union hr.compl, hc A ε⟩)).div_const
    (↑(paperMeasure.real Set.univ) : ℂ)
  rw [zero_div] at ht
  have hz (w : Slot (twoChains a b) → T4) :
      boundaryModes hm ![(0 : Z4 × Z4), 0] w = 1 := by
    simp [boundaryModes, Fin.prod_univ_two, translatedGreenMode_eq]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one, hs]
    with ε hε hε1 hsub
  have hi := integrable_slotWeightFn D ρ hd hε hε1
  have hin (w) (hw : w ∈ S ε) (hn : slotWeightFn D ρ ε w ≠ 0) : w ∈ R :=
    hsub w hw fun he => hn (by simp [slotWeightFn, etaProduct_eq_etaWeight, he])
  rw [scaledDiagram, diagramValue_eq_volume D hm _ ρ hε hd, shellMass_cast, historyMass]
  simp only [slotIntegrand, hz, one_mul]
  change (_ * (∫ w, slotWeightFn D ρ ε w) -
    _ * (∫ w in S ε ∪ Rᶜ, slotWeightFn D ρ ε w)) / _ = _
  rw [← mul_sub, integral_sub_cover hi hr (hmS ε) hin, ← mul_sub, ← sub_div, mul_div_assoc]

end

/-- The common scalar limit for a single ranked history. -/
theorem tendsto_historyMass (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : D.Admissible)
    (hv : 2 ≤ D.vertices.card) (hl : l ∈ rankedMerges D) :
    Tendsto (historyMass ρ D l) (𝓝[>] 0) (𝓝 (historyConstant ((a + b) / 2 - 1))) := by
  have : Nonempty (Slot (twoChains a b)) := ⟨⟨0, ⟨0, ha⟩⟩⟩
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  obtain ⟨A, hA, ht⟩ := tendsto_history_sub_shell ρ hm hd hv hl
  rw [← card_twoChain_vertices D, historyConstant]
  apply tendsto_of_real_comparisons (2 * (D.vertices.card - 1))
  intro τ hτ hτ'
  obtain ⟨δ, hδ, hd', hG⟩ := exists_green_comparison hτ
  obtain ⟨Δ, hΔ, hs⟩ := exists_shell_spacing ρ hδ
  refine ⟨independentMass (D.vertices.card - 1) A Δ, shellMass ρ D l A Δ,
    tendsto_shellModel (zero_lt_one.trans_le hA) _ hΔ, ht Δ ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hs hA] with ε hε hs'
    intro w hw hn
    have hc : D.singletonPartition.card = D.vertices.card - 1 + 1 := by
      rw [card_singleton_blocks]
      omega
    exact (history_of_spaced (singleton_blocks D) hc hl hd' (smallBlocks_singletons hε hn)
      (hs' hw)).1
  · filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one, hs hA]
      with ε hε hε1 hs'
    exact shellMass_bounds ρ hm hd hl hε hε1 hd' hτ'.le hG hs'

/-- Weak limit of the normalized slot kernel. The Haar integral is taken on
the full diagonal, with one copy of the unnormalized torus volume. -/
theorem tendsto_spatialKernelIntegral (ha : 1 ≤ a) (hb : 1 ≤ b)
    (D : ChainDiagram (twoChains a b)) (hd : D.Admissible)
    (Φ : (Slot (twoChains a b) → T4) → ℂ) (hΦ : Continuous Φ) :
    Tendsto (fun ε => (↑|Real.log ε| : ℂ)⁻¹ ^ (D.vertices.card - 1) *
      spatialKernelIntegral ρ D Φ ε) (𝓝[>] 0)
      (𝓝 ((((1 / (8 * Real.pi ^ 2)) ^ (D.vertices.card - 1) /
        (D.vertices.card - 1).factorial : ℝ) : ℂ) * (D.bubbleHistories : ℂ) *
          ∫ z : T4, Φ (fun _ => z))) := by
  have he (ε : ℝ) : spatialKernelIntegral ρ D Φ ε =
      ∫ w, Φ w * (greenProduct D w * etaProduct ρ ε D w) := by
    simp only [spatialKernelIntegral, greenProduct, etaProduct_eq_vertices, Complex.ofReal_prod,
      mul_assoc]
  simp only [he, ← paperMeasure_eq_volume]
  by_cases hv : 2 ≤ D.vertices.card
  · have hm := tendsto_scaledMass_of_histories ρ D ha hb hd hv
      (fun _ hl => tendsto_historyMass ρ ha hb hd hv hl)
    have ht := tendsto_slot_test_sub D ρ hd hv ⟨0, ⟨0, ha⟩⟩ hΦ
    simp only [card_twoChain_vertices, mul_sub, ← mul_assoc] at ht
    simpa only [card_twoChain_vertices, scaledMass, leadingMass, slotWeightFn, sub_add_cancel, zero_add]
      using ht.add (hm.mul_const (∫ z, Φ (fun _ => z) ∂paperMeasure))
  · have hv' : D.vertices.card = 1 := by
      have := card_twoChain_vertices D
      omega
    have hh : D.bubbleHistories = 1 := by rw [ChainDiagram.bubbleHistories, hv']; rfl
    simpa only [hv', hh, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_one, mul_one, one_mul] using tendsto_one_vertex_test ρ D hd hv' hΦ

/-- Exact admissible pair limits with the coefficient and modes of the
covariance reduction, for every smooth cutoff. -/
theorem pairLimits (ρ : SmoothCutoff) : PairLimits ρ :=
  pairLimits_of_slot_integral (fun ha hb => tendsto_spatialKernelIntegral ρ ha hb)

end

end Anderson4D.Prop36
