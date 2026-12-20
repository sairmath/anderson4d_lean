module

public import Anderson4D.Prop36.ConnectedBlocks
public import Anderson4D.Prop36.WickExpansion

@[expose] public section

/-!
# From connected estimates to Wick factorization

Split along nontrivial cuts until each block is connected. The normalized
terms are bounded and vanish unless all blocks are admissible pairs.
The latter terms cancel exactly in the raw Wick subtraction. No pair
limit is used.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology MeasureTheory

variable {ρ : SmoothCutoff} {lam : ℝ} {r : ℕ} {m : Fin r → ℕ}

theorem ChainBlocks.normalizedDiagram_combine {B : Type} [Fintype B] (P : ChainBlocks r B)
    (modes : Fin r → Z4 × Z4) (D : ∀ b, ChainDiagram (m ∘ P.idx b)) (ε : ℝ) :
    normalizedDiagram ρ lam modes (P.combine D) ε =
      ∏ b, normalizedDiagram ρ lam (modes ∘ P.idx b) (D b) ε := by
  have hr : ∑ b, P.size b = r := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.enum
  unfold normalizedDiagram
  rw [P.diagramValue_combine, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hr, ← Equiv.sum_comp P.enum m,
    Fintype.sum_sigma]
  rfl

/-- Boundedness on every diagram and decay off the Wick support. -/
def DiagramEstimate (ρ : SmoothCutoff) (lam : ℝ)
    (modes : Fin r → Z4 × Z4) (Γ : ChainDiagram m) : Prop :=
  IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ normalizedDiagram ρ lam modes Γ) ∧
    (¬ Γ.Paired → Tendsto (normalizedDiagram ρ lam modes Γ) (𝓝[>] 0) (𝓝 0))

theorem ChainBlocks.diagramEstimate_combine (P : ChainBlocks r Bool)
    {modes : Fin r → Z4 × Z4} {D : ∀ b, ChainDiagram (m ∘ P.idx b)}
    (h : ∀ b, DiagramEstimate ρ lam (modes ∘ P.idx b) (D b)) :
    DiagramEstimate ρ lam modes (P.combine D) := by
  let f := fun b => normalizedDiagram ρ lam (modes ∘ P.idx b) (D b)
  have he : normalizedDiagram ρ lam modes (P.combine D) = fun ε => f true ε * f false ε := by
    funext ε
    rw [P.normalizedDiagram_combine, Fintype.prod_bool]
  unfold DiagramEstimate
  rw [he]
  constructor
  · simp only [Function.comp_def, norm_mul]
    exact isBoundedUnder_le_mul_of_nonneg
      (Eventually.of_forall fun x => norm_nonneg (f true x)).frequently (h true).1
      (Eventually.of_forall fun x => norm_nonneg (f false x)) (h false).1
  · intro hn
    by_cases ht : (D true).Paired
    · have hf : ¬ (D false).Paired := fun hf =>
        hn (P.paired_combine (D := D) (by intro b; cases b <;> assumption))
      exact isBoundedUnder_le_mul_tendsto_zero (h true).1 ((h false).2 hf)
    · exact ((h true).2 ht).zero_mul_isBoundedUnder_le (h false).1

/-- Connected analytic input. Only positive lengths and nonempty families are required. -/
def ConnectedEstimates (ρ : SmoothCutoff) (lam : ℝ) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
    ∀ (u : Fin k → Z4 × Z4) (Δ : ChainDiagram n), Δ.Connected →
      DiagramEstimate ρ lam u Δ

/-- On an admissible input the induction needs estimates only for
admissible components. -/
theorem diagramEstimate_of_components
    (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4) (Γ : ChainDiagram m)
    (h : ∀ {k : ℕ}, 1 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      ∀ (u : Fin k → Z4 × Z4) (Δ : ChainDiagram n), Δ.Connected →
        (Γ.Admissible → Δ.Admissible) → DiagramEstimate ρ lam u Δ) :
    DiagramEstimate ρ lam modes Γ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      have he (ε : ℝ) : normalizedDiagram ρ lam modes Γ ε =
          normalizedDiagram ρ lam modes Γ 0 := by
        simp [normalizedDiagram, diagramValue, ChainDiagram.crossReps, Slot]
      refine ⟨isBoundedUnder_of_eventually_le (a := ‖normalizedDiagram ρ lam modes Γ 0‖)
        (Eventually.of_forall fun ε => le_of_eq (congrArg norm (he ε))), ?_⟩
      exact fun hn => (hn Γ.paired_empty).elim
    by_cases hc : Γ.Connected
    · exact h (by omega) m hm modes Γ hc id
    unfold ChainDiagram.Connected at hc
    push Not at hc
    obtain ⟨f, hf, i, j, hij⟩ := hc
    obtain ⟨D, rfl⟩ := (ChainBlocks.cut f).exists_combine (ChainBlocks.closed_cut hf)
    exact (ChainBlocks.cut f).diagramEstimate_combine fun b =>
      ih _ (ChainBlocks.cut_size_lt hij b) (fun k => hm ((ChainBlocks.cut f).idx b k))
        (modes ∘ (ChainBlocks.cut f).idx b) (D b) fun hk n hn u Δ hΔ ha =>
          h hk n hn u Δ hΔ fun hΓ => ha (((ChainBlocks.cut f).admissible_combine D).mp hΓ b)

theorem diagramEstimate_of_connected (h : ConnectedEstimates ρ lam)
    (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4) (Γ : ChainDiagram m) :
    DiagramEstimate ρ lam modes Γ :=
  diagramEstimate_of_components hm modes Γ fun hk n hn u Δ hc _ => h hk n hn u Δ hc

theorem DiagramEstimate.wick_error {u : Fin r → Z4 × Z4} {Γ : ChainDiagram m}
    (h : DiagramEstimate ρ lam u Γ) (hm : ∀ j, 1 ≤ m j) :
    Tendsto (fun ε => (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hp : Γ.Paired
  · obtain ⟨ha, κ, hk, hr⟩ := hp
    simp only [ChainDiagram.wickCount_eq_one ha hm hk hr, Nat.cast_one, sub_self, zero_mul]
    exact tendsto_const_nhds
  · simpa only [mul_zero] using (h.2 hp).const_mul (1 - (Γ.wickCount : ℂ))

/-- C5 from connected diagram estimates, with no independence assumption on
the individual coefficients. -/
theorem wick_of_connected_estimates (M : NoiseModel) (h : ConnectedEstimates ρ lam)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ j, 1 ≤ (family j).2) :
    Tendsto
      (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
        ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2
            (family j).1.1 (family j).1.2 ω) -
          prop36WickSum M ρ lam ε family))
      (𝓝[>] 0) (𝓝 0) := by
  let n := fun j => (family j).2
  let u := fun j => (family j).1
  have hs : Tendsto (fun ε => ∑ Γ : ChainDiagram n,
        (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε)
      (𝓝[>] 0) (𝓝 (∑ _Γ : ChainDiagram n, (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro Γ _
    exact (diagramEstimate_of_connected h hm u Γ).wick_error hm
  rw [Finset.sum_const_zero] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (wick_subtraction M ρ lam hε family).symm

end

end Anderson4D.Prop36
