module

public import Anderson4D.Prop36.WickReduction
public import Anderson4D.Prop36.AdmissibleBound
public import Anderson4D.Prop36.DiagramScaling

@[expose] public section

/-!
# Assembly of the corrected Proposition 3.6 from spatial limits

All inputs concern deterministic integrals and are independent of the
coupling and the noise model. Only connected diagrams need estimates
outside the admissible two-chain problem.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology MeasureTheory

/-- Exact asymptotics on admissible pairs (V5). -/
def PairLimits (ρ : SmoothCutoff) : Prop :=
  ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → ∀ (u v : Z4 × Z4) (Γ : ChainDiagram (twoChains a b)),
    Γ.Admissible → Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ))

/-- All connected blocks with extractions, including the one-chain means (F). -/
def ExtractionLimits (ρ : SmoothCutoff) : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ (m : Fin r → ℕ), (∀ i, 1 ≤ m i) →
    ∀ (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m), Γ.Connected → ¬ Γ.Admissible →
      Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0)

variable {ρ : SmoothCutoff} {lam : ℝ} {r : ℕ} {m : Fin r → ℕ}

/-- V4. A larger connected block loses at least half a log. -/
theorem higher_limit (ρ : SmoothCutoff) (hr : 3 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m)
    (hc : Γ.Connected) (ha : Γ.Admissible) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_diagramValue_le ρ hm u Γ ha
  apply scaledSpatial_tendsto_zero (C := C) (Γ.strict_log_deficit hm hc hr)
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)]
    with ε he he'
  exact hC ε he he'

/-- The two-kind log exponent uses at least two Green edges per log. -/
theorem ChainDiagram.log_exponent_le (Γ : ChainDiagram m) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) :
    2 * zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt ≤ (∑ i, m i) - r := by
  have hg := Γ.card_greenEdges hm
  have he : ∃ e, Γ.edgeKind e = true := by
    have := Γ.two_mul_card_etaReps
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < Γ.etaReps.card)
    exact ⟨.inr ⟨s, hs⟩, rfl⟩
  rw [show (∑ i, m i) - r = Γ.greenEdges.card by omega, ← Γ.green_edge_count]
  exact two_mul_zmax₂_le he _ _

/-- The non-strict log bound suffices on pairs for the Wick subtraction. -/
theorem scaledSpatial_bounded (ρ : SmoothCutoff) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (ha : Γ.Admissible) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ scaledSpatial ρ u Γ) := by
  let z := zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt
  have hz := Γ.log_exponent_le hr hm
  obtain ⟨C, h₀, hC⟩ := exists_norm_diagramValue_le ρ hm u Γ ha
  apply isBoundedUnder_of_eventually_le (a := C)
  filter_upwards [self_mem_nhdsWithin, eventually_one_le_abs_log,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε hlog hε'
  have hs : 1 ≤ Real.sqrt |Real.log ε| := Real.one_le_sqrt.mpr hlog
  have hpow : |Real.log ε| ^ z ≤ (Real.sqrt |Real.log ε|) ^ ((∑ i, m i) - r) := by
    simpa only [pow_mul, Real.sq_sqrt (abs_nonneg _)] using pow_le_pow_right₀ hs hz
  rw [Function.comp_apply, scaledSpatial, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, inv_mul_le_iff₀
      (pow_pos (zero_lt_one.trans_le hs) _), mul_comm _ C]
  exact (hC ε hε hε').trans (mul_le_mul_of_nonneg_left hpow h₀)

private theorem connectedEstimate (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (u : Fin k → Z4 × Z4) (Δ : ChainDiagram n)
    (hc : Δ.Connected) (hf : ¬ Δ.Admissible → ExtractionLimits ρ) :
    DiagramEstimate ρ lam u Δ := by
  have he := normalizedDiagram_eq (ρ := ρ) hlam hn u Δ
  by_cases hp : Δ.Paired
  · obtain ⟨C, hC⟩ := (scaledSpatial_bounded ρ hk hn u Δ hp.1).eventually_le
    refine ⟨isBoundedUnder_of_eventually_le
      (a := ‖(lam : ℂ) ^ ((∑ i, n i) - k)‖ * C) ?_, fun h => (h hp).elim⟩
    filter_upwards [he, hC] with ε he' hC'
    rw [Function.comp_apply, he', norm_mul]
    exact mul_le_mul_of_nonneg_left hC' (norm_nonneg _)
  have ht : Tendsto (scaledSpatial ρ u Δ) (𝓝[>] 0) (𝓝 0) := by
    by_cases ha : Δ.Admissible
    · have h3 : 3 ≤ k := by
        by_contra! h
        rcases (show k = 1 ∨ k = 2 by omega) with h1|h2
        · subst k
          obtain ⟨i, hi⟩ := ChainDiagram.exists_cross ha (hn 0)
          exact hi (Subsingleton.elim _ _)
        · subst k
          exact hp (ChainDiagram.paired_two ha)
      exact higher_limit ρ h3 hn u Δ hc ha
    · exact hf ha hk n hn u Δ hc ha
  have hl : Tendsto (normalizedDiagram ρ lam u Δ) (𝓝[>] 0) (𝓝 0) := by
    have ht' := ht.const_mul ((lam : ℂ) ^ ((∑ j, n j) - k))
    rw [mul_zero] at ht'
    exact ht'.congr' (he.mono fun _ h => h.symm)
  exact ⟨hl.norm.isBoundedUnder_le, fun _ => hl⟩

theorem connectedEstimates_of_extractionLimits (hlam : 0 < lam) (hf : ExtractionLimits ρ) :
    ConnectedEstimates ρ lam :=
  fun hk n hn u Δ hc => connectedEstimate hlam hk n hn u Δ hc (fun _ => hf)

/-- The whole admissible sector can be estimated independently of the
analysis of extractions and the exact pair limits. -/
theorem diagramEstimate_admissible (ρ : SmoothCutoff) (hlam : 0 < lam)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (ha : Γ.Admissible) :
    DiagramEstimate ρ lam u Γ :=
  diagramEstimate_of_components hm u Γ fun hk n hn v Δ hc h =>
    connectedEstimate hlam hk n hn v Δ hc (fun hbad => (hbad (h ha)).elim)

/-- C5 depends only on the connected extraction bounds. -/
theorem wick_of_extractionLimits (M : NoiseModel) (hlam : 0 < lam) (hf : ExtractionLimits ρ)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ j, 1 ≤ (family j).2) :
    Tendsto
      (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
        ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2
            (family j).1.1 (family j).1.2 ω) -
          prop36WickSum M ρ lam ε family))
      (𝓝[>] 0) (𝓝 0) :=
  wick_of_connected_estimates M (connectedEstimates_of_extractionLimits hlam hf) family hm

/-- In particular the disconnected two-chain contribution vanishes.
No asymptotic for a disconnected diagram is required as input. -/
theorem scaledSpatial_zero_of_not_paired (hf : ExtractionLimits ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (hn : ¬ Γ.Paired) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  have h : ConnectedEstimates ρ 1 := connectedEstimates_of_extractionLimits zero_lt_one hf
  refine ((diagramEstimate_of_connected h hm u Γ).2 hn).congr' ?_
  filter_upwards [normalizedDiagram_eq (ρ := ρ) (lam := 1) zero_lt_one hm u Γ] with ε he
  simpa only [Complex.ofReal_one, one_pow, one_mul] using he

/-- A4 with the two deterministic inputs made explicit. -/
theorem prop36CorrectedFamily_of_spatial (M : NoiseModel) (hp : PairLimits ρ)
    (hf : ExtractionLimits ρ) : Prop36CorrectedFamily M ρ := by
  intro lam hlam
  obtain ⟨hmeas, hint⟩ := coefficient_regularity M ρ lam
  refine ⟨abs_coeffTable_le' hlam.le, coeffTable_antidiagonal_sum' lam, hmeas, hint,
    wick_of_extractionLimits M hlam hf, ?_⟩
  intro a b ha hb α β γ δ
  refine covariance_of_diagram_limits (α, β) (γ, δ) M hlam ha hb
    (hp ha hb (α, β) (γ, δ)) ?_
  intro Γ hΓ
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  rw [← scaledSpatial_two ha hb]
  exact scaledSpatial_zero_of_not_paired hf hm _ Γ (fun h => hΓ h.1)

end

end Anderson4D.Prop36
