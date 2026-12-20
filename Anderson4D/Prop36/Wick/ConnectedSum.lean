module

public import Anderson4D.Prop36.Wick.PartitionSum
public import Anderson4D.Prop36.LimitAssembly

@[expose] public section

/-!
# Connected sums with extractions

Assume decay only after summing all connected diagrams with at least
one extraction, for given orders and boundary modes. This is enough
for decay of the extraction terms at every fixed component partition.
The admissible part is bounded by the two-kind power count.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff}

/-- Coupling-independent remainder on one connected block. -/
def connectedExtractionSum (ρ : SmoothCutoff) (m : Fin r → ℕ) (u : Fin r → Z4 × Z4)
    (ε : ℝ) : ℂ :=
  ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => Γ.Connected ∧ ¬ Γ.Admissible),
    scaledSpatial ρ u Γ ε

/-- The connected estimate with cancellations inside the sum allowed. -/
def ConnectedSumLimits (ρ : SmoothCutoff) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
    ∀ u, Tendsto (connectedExtractionSum ρ n u) (𝓝[>] 0) (𝓝 0)

theorem ExtractionLimits.connectedSumLimits (h : ExtractionLimits ρ) : ConnectedSumLimits ρ := by
  intro k hk n hn u
  let S := univ.filter (fun Γ : ChainDiagram n => Γ.Connected ∧ ¬ Γ.Admissible)
  have ht : Tendsto (connectedExtractionSum ρ n u) (𝓝[>] 0) (𝓝 (∑ _ ∈ S, (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro Γ hΓ
    obtain ⟨hc, ha⟩ := (mem_filter.mp hΓ).2
    exact h hk n hn u Γ hc ha
  rwa [sum_const_zero] at ht

theorem partitionError_eq_connectedExtractionSum (u : Fin r → Z4 × Z4)
    {Γ : ChainDiagram m} (hc : Γ.Connected) :
    partitionError ρ u Γ = connectedExtractionSum ρ m u := by
  funext ε
  simp only [partitionError, connectedExtractionSum, cuts_eq_iff_connected hc]

theorem partitionSum_admissible_bounded (ρ : SmoothCutoff) (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ partitionSum ρ u Γ true) := by
  by_cases hr : r = 0
  · subst r
    have he (ε : ℝ) : partitionSum ρ u Γ true ε = partitionSum ρ u Γ true 0 := by
      simp [partitionSum, scaledSpatial, diagramValue, crossReps, Slot]
    refine isBoundedUnder_of_eventually_le (a := ‖partitionSum ρ u Γ true 0‖) ?_
    exact Eventually.of_forall fun ε => le_of_eq (congrArg norm (he ε))
  let S := univ.filter (fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts ∧ (true = true → Δ.Admissible))
  have hb := isBoundedUnder_le_sum (u := fun Δ : ChainDiagram m => norm ∘ scaledSpatial ρ u Δ)
    S fun Δ hΔ => scaledSpatial_bounded ρ (by omega) hm u Δ ((mem_filter.mp hΔ).2.2 rfl)
  apply hb.mono_le
  filter_upwards with ε
  rw [Finset.sum_apply]
  exact norm_sum_le _ _

theorem ChainBlocks.partitionError_combine (hm : ∀ i, 1 ≤ m i)
    (P : ChainBlocks r Bool) (u : Fin r → Z4 × Z4)
    (D : ∀ b, ChainDiagram (m ∘ P.idx b))
    (h : ∀ b, Tendsto (partitionError ρ (u ∘ P.idx b) (D b)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (partitionError ρ u (P.combine D)) (𝓝[>] 0) (𝓝 0) := by
  have hb (b : Bool) :=
    partitionSum_admissible_bounded ρ (fun i => hm (P.idx b i)) (u ∘ P.idx b) (D b)
  have ht := (((h true).zero_mul_isBoundedUnder_le (hb false)).add
    (isBoundedUnder_le_mul_tendsto_zero (hb true) (h false))).add ((h true).mul (h false))
  rw [zero_add, zero_mul, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  simp only [partitionError_eq_sub, P.partitionSum_combine ρ u hm, Fintype.prod_bool]
  ring

/-- The disconnected case needs only strictly smaller families. -/
theorem partitionError_of_smaller (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (hc : ¬ Γ.Connected)
    (ih : ∀ k < r, ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      ∀ (v : Fin k → Z4 × Z4) (Δ : ChainDiagram n),
        Tendsto (partitionError ρ v Δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  unfold Connected at hc
  push Not at hc
  obtain ⟨f, hf, i, j, hij⟩ := hc
  obtain ⟨D, rfl⟩ := (ChainBlocks.cut f).exists_combine (ChainBlocks.closed_cut hf)
  exact (ChainBlocks.cut f).partitionError_combine hm u D fun b =>
    ih _ (ChainBlocks.cut_size_lt hij b) _ (fun k => hm ((ChainBlocks.cut f).idx b k)) _ (D b)

theorem partitionError_empty {n : Fin 0 → ℕ} (u : Fin 0 → Z4 × Z4) (Γ : ChainDiagram n) :
    Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  have ha (Δ : ChainDiagram n) : Δ.Admissible := Δ.paired_empty.1
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun ε => ?_)
  simp [partitionError, ha]

theorem ConnectedSumLimits.partitionError_tendsto (h : ConnectedSumLimits ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) :
    Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      exact partitionError_empty u Γ
    by_cases hc : Γ.Connected
    · rw [partitionError_eq_connectedExtractionSum u hc]
      exact h (by omega) m hm u
    exact partitionError_of_smaller hm u Γ hc (fun k hk _ hn => ih k hk hn)

end

end Anderson4D.Prop36
