module

public import Anderson4D.Prop36.Wick.ConnectedSum
public import Anderson4D.Prop36.WickRemainder

@[expose] public section

/-!
# Weighted extraction sums and Wick subtraction

Weights constant on component partitions may be pulled out of the
corresponding finite sums. In particular this applies to the multiplicity
of a diagram in the raw Wick subtraction.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology Finset ChainDiagram MeasureTheory

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff} {lam : ℝ}

/-- Spatial extraction terms with a diagram weight. -/
def weightedExtractions (ρ : SmoothCutoff) (u : Fin r → Z4 × Z4)
    (w : ChainDiagram m → ℂ) (ε : ℝ) : ℂ :=
  ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => ¬ Γ.Admissible), w Γ * scaledSpatial ρ u Γ ε

theorem weightedExtractions_tendsto (u : Fin r → Z4 × Z4) (w : ChainDiagram m → ℂ)
    (hw : ∀ Γ Δ : ChainDiagram m, Γ.cuts = Δ.cuts → w Γ = w Δ)
    (h : ∀ Γ, w Γ ≠ 0 → Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (weightedExtractions ρ u w) (𝓝[>] 0) (𝓝 0) := by
  let S := univ.filter (fun Γ : ChainDiagram m => ¬ Γ.Admissible)
  let T := S.image cuts
  let F := fun c ε => ∑ Γ ∈ S.filter (fun Γ => Γ.cuts = c), w Γ * scaledSpatial ρ u Γ ε
  have hf (c) (hc : c ∈ T) : Tendsto (F c) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨Γ, _, rfl⟩ := mem_image.mp hc
    have he : F Γ.cuts = fun ε => w Γ * partitionError ρ u Γ ε := by
      funext ε
      simp only [F, S, partitionError, filter_filter, mul_sum]
      apply sum_congr
      · ext Δ
        simp only [mem_filter, and_comm]
      · intro Δ hΔ
        rw [hw Δ Γ (mem_filter.mp hΔ).2.1]
    rw [he]
    by_cases hΓ : w Γ = 0
    · simp only [hΓ, zero_mul]
      exact tendsto_const_nhds
    simpa only [mul_zero] using (h Γ hΓ).const_mul (w Γ)
  have ht := tendsto_finsetSum T hf
  rw [sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  exact sum_fiberwise_of_maps_to (g := cuts) (s := S) (t := T)
    (fun Γ hΓ => mem_image_of_mem cuts hΓ) (fun Γ => w Γ * scaledSpatial ρ u Γ ε)

theorem ConnectedSumLimits.extractions_tendsto (h : ConnectedSumLimits ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) :
    Tendsto (fun ε => ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => ¬ Γ.Admissible),
        scaledSpatial ρ u Γ ε) (𝓝[>] 0) (𝓝 0) := by
  have ht := weightedExtractions_tendsto u (fun _ : ChainDiagram m => 1) (fun _ _ _ => rfl)
    (fun Γ _ => h.partitionError_tendsto hm u Γ)
  unfold weightedExtractions at ht
  simpa only [one_mul] using ht

/-- C5 for a fixed family, with no noise or coupling left on the right. -/
theorem wick_iff_weightedExtractions (M : NoiseModel) (ρ : SmoothCutoff) (hlam : 0 < lam)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) ↔
    Tendsto (weightedExtractions ρ (fun i => (family i).1)
      (fun Γ : ChainDiagram (fun i => (family i).2) => 1 - (Γ.wickCount : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  rw [wick_iff_extracted_sum M ρ hlam family hm]
  let m := fun i => (family i).2
  let u := fun i => (family i).1
  let c : ℂ := (lam : ℂ) ^ ((∑ i, m i) - r)
  let w := fun Γ : ChainDiagram m => 1 - (Γ.wickCount : ℂ)
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam.ne')
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => ¬ Γ.Admissible),
        w Γ * normalizedDiagram ρ lam u Γ ε) = c * weightedExtractions ρ u w ε := by
    filter_upwards [eventually_all.mpr (fun Γ : ChainDiagram m =>
      normalizedDiagram_eq (ρ := ρ) hlam hm u Γ)] with ε hε
    rw [weightedExtractions, mul_sum]
    exact sum_congr rfl fun Γ _ => by rw [hε Γ]; exact mul_left_comm _ _ _
  constructor
  · intro h
    have ht : Tendsto (fun ε => c * weightedExtractions ρ u w ε) (𝓝[>] 0) (𝓝 0) := h.congr' he
    simpa only [inv_mul_cancel_left₀ hc, mul_zero] using ht.const_mul c⁻¹
  · intro h
    have ht := h.const_mul c
    rw [mul_zero] at ht
    exact ht.congr' (he.mono fun _ e => e.symm)

/-- C5 from one summed estimate per connected family. -/
theorem wick_of_connectedSumLimits (M : NoiseModel) (hlam : 0 < lam)
    (h : ConnectedSumLimits ρ)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) := by
  apply (wick_iff_weightedExtractions M ρ hlam family hm).mpr
  apply weightedExtractions_tendsto
  · intro Γ Δ he
    rw [wickCount_eq_of_cuts he]
  exact fun Γ _ => h.partitionError_tendsto hm _ Γ

end

end Anderson4D.Prop36
