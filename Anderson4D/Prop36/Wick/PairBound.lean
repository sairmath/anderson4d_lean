module

public import Anderson4D.Prop36.Wick.Weighted
public import Anderson4D.Prop36.Wick.PairComponents

@[expose] public section

/-!
# Wick factorization with bounded pair sums

At size two a connected extraction sum may be merely bounded. Such a
component is multiplied either by a vanishing factor from another block
or by the exact zero in Wick subtraction. This argument does not require
pair asymptotics.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology Finset ChainDiagram MeasureTheory

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff} {lam : ℝ}

/-- On connected blocks, require boundedness of the sum with extractions
and decay away from pairs. -/
def WickSumBounds (ρ : SmoothCutoff) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) → ∀ u,
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ connectedExtractionSum ρ n u) ∧
      (k ≠ 2 → Tendsto (connectedExtractionSum ρ n u) (𝓝[>] 0) (𝓝 0))

theorem ConnectedSumLimits.wickSumBounds (h : ConnectedSumLimits ρ) : WickSumBounds ρ :=
  fun hk n hn u => ⟨(h hk n hn u).norm.isBoundedUnder_le, fun _ => h hk n hn u⟩

private def PartitionEstimate (ρ : SmoothCutoff) (u : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) (q : Bool) : Prop :=
  IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ partitionSum ρ u Γ q) ∧
    (¬ Γ.PairComponents → Tendsto (partitionSum ρ u Γ q) (𝓝[>] 0) (𝓝 0))

private theorem partitionEstimate_combine (hm : ∀ i, 1 ≤ m i)
    (P : ChainBlocks r Bool) (u : Fin r → Z4 × Z4)
    (D : ∀ b, ChainDiagram (m ∘ P.idx b)) (q : Bool)
    (h : ∀ b, PartitionEstimate ρ (u ∘ P.idx b) (D b) q) :
    PartitionEstimate ρ u (P.combine D) q := by
  let f := fun b => partitionSum ρ (u ∘ P.idx b) (D b) q
  have he : partitionSum ρ u (P.combine D) q = fun ε => f true ε * f false ε := by
    funext ε
    rw [P.partitionSum_combine ρ u hm, Fintype.prod_bool]
  unfold PartitionEstimate
  rw [he]
  constructor
  · simp only [Function.comp_def, norm_mul]
    exact isBoundedUnder_le_mul_of_nonneg
      (Eventually.of_forall fun ε => norm_nonneg (f true ε)).frequently (h true).1
      (Eventually.of_forall fun ε => norm_nonneg (f false ε)) (h false).1
  · intro hn
    by_cases ht : (D true).PairComponents
    · have hf : ¬ (D false).PairComponents := fun hf =>
        hn (P.pairComponents_combine D (by intro b; cases b <;> assumption))
      exact isBoundedUnder_le_mul_tendsto_zero (h true).1 ((h false).2 hf)
    exact ((h true).2 ht).zero_mul_isBoundedUnder_le (h false).1

private theorem partitionEstimate_good (ρ : SmoothCutoff) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (hc : Γ.Connected) :
    PartitionEstimate ρ u Γ true := by
  refine ⟨partitionSum_admissible_bounded ρ hm u Γ, fun hn => ?_⟩
  let S := univ.filter (fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts ∧ (true = true → Δ.Admissible))
  have ht : Tendsto (partitionSum ρ u Γ true) (𝓝[>] 0) (𝓝 (∑ _ ∈ S, (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro Δ hΔ
    obtain ⟨he, ha⟩ := (mem_filter.mp hΔ).2
    have h3 : 3 ≤ r := by
      by_contra! h
      rcases (show r = 1 ∨ r = 2 by omega) with h1|h2
      · subst r
        obtain ⟨i, hi⟩ := exists_cross (ha rfl) (hm 0)
        exact hi (Subsingleton.elim _ _)
      · subst r
        exact hn (pairComponents_two hc)
    exact higher_limit ρ h3 hm u Δ ((cuts_eq_iff_connected hc).mp he) (ha rfl)
  rwa [sum_const_zero] at ht

private theorem partitionEstimate_connected (h : WickSumBounds ρ) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (hc : Γ.Connected)
    (q : Bool) : PartitionEstimate ρ u Γ q := by
  have ha := partitionEstimate_good ρ hr hm u Γ hc
  cases q
  case true => exact ha
  case false =>
    have he : partitionSum ρ u Γ false =
        fun ε => connectedExtractionSum ρ m u ε + partitionSum ρ u Γ true ε := by
      funext ε
      rw [← partitionError_eq_connectedExtractionSum u hc, partitionError_eq_sub, sub_add_cancel]
    obtain ⟨hb, ht⟩ := h hr m hm u
    unfold PartitionEstimate
    rw [he]
    constructor
    · exact (isBoundedUnder_le_add hb ha.1).mono_le (Eventually.of_forall fun ε => norm_add_le _ _)
    · intro hn
      have hne : r ≠ 2 := by
        rintro rfl
        exact hn (pairComponents_two hc)
      simpa only [add_zero] using (ht hne).add (ha.2 hn)

private theorem partitionEstimate_of_bounds (h : WickSumBounds ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (q : Bool) :
    PartitionEstimate ρ u Γ q := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      have he (ε : ℝ) : partitionSum ρ u Γ q ε = partitionSum ρ u Γ q 0 := by
        simp [partitionSum, scaledSpatial, diagramValue, crossReps, Slot]
      exact ⟨isBoundedUnder_of_eventually_le (a := ‖partitionSum ρ u Γ q 0‖)
        (Eventually.of_forall fun ε => le_of_eq (congrArg norm (he ε))),
        fun hn => (hn Γ.pairComponents_empty).elim⟩
    by_cases hc : Γ.Connected
    · exact partitionEstimate_connected h (by omega) hm u Γ hc q
    unfold Connected at hc
    push Not at hc
    obtain ⟨f, hf, i, j, hij⟩ := hc
    obtain ⟨D, rfl⟩ := (ChainBlocks.cut f).exists_combine (ChainBlocks.closed_cut hf)
    exact partitionEstimate_combine hm (ChainBlocks.cut f) u D q fun b =>
      ih _ (ChainBlocks.cut_size_lt hij b) (fun k => hm ((ChainBlocks.cut f).idx b k))
        _ (D b)

theorem WickSumBounds.partitionError_tendsto (h : WickSumBounds ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (hn : ¬ Γ.PairComponents) :
    Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  have ht (q) := (partitionEstimate_of_bounds h hm u Γ q).2 hn
  have hs := (ht false).sub (ht true)
  rw [sub_zero] at hs
  exact hs.congr' (Eventually.of_forall fun ε => (partitionError_eq_sub ρ u Γ ε).symm)

/-- C5 with boundedness alone on connected two-chain sums. -/
theorem wick_of_sum_bounds (M : NoiseModel) (hlam : 0 < lam) (h : WickSumBounds ρ)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) := by
  apply (wick_iff_weightedExtractions M ρ hlam family hm).mpr
  apply weightedExtractions_tendsto
  · intro Γ Δ he
    rw [wickCount_eq_of_cuts he]
  intro Γ hn
  apply h.partitionError_tendsto hm
  intro hp
  exact hn (by rw [hp.wickCount_eq_one, Nat.cast_one, sub_self])

end

end Anderson4D.Prop36
