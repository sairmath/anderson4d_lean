module

public import Anderson4D.Prop36.Asymp.MeanBound
public import Anderson4D.Prop36.LimitAssembly
public import Anderson4D.Continuum.PrimitiveProposition41

@[expose] public section

/-!
# Single-chain means after extraction

Proposition 4.1 controls every primitive block in the ordered contraction.
The last Fourier evaluation saves one logarithm, including for nested
and serial extractions. This gives the one-chain part of the connected
extraction limits without any hypothesis on the internal pairing.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology

/-- Translation invariance forces the two exterior frequencies to be opposite.
The constant and the small-scale threshold are uniform over both modes. -/
theorem mean_bound_uniform (ρ : SmoothCutoff) {n : ℕ} (Γ : Block n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u : Fin 1 → Z4 × Z4,
      ‖diagramValue ρ ε _ u Γ‖ ≤
        if (u 0).1 + (u 0).2 = 0 then
          D * |Real.log ε| ^ (n / 2 - 1) * greenModeWeight (-(u 0).2)
        else 0 := by
  obtain ⟨F, hc, _, D, _, hD, h⟩ := contracts_full ρ Γ (.inl (proposition41 ρ))
  let V := ((2 * Real.pi) ^ dim : ℝ)
  have hv : 0 < V := by unfold V; positivity
  refine ⟨V * D, mul_pos hv hD, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hε he
  intro u
  rw [hc.diagramValue he, fullEdgeIntegral_eq]
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left (hε.frequency (-(u 0).2)) hv.le).trans_eq (by ring)
  · simp

/-- Bound every one-chain mean, including primitive pairings. -/
theorem mean_bound (ρ : SmoothCutoff) {n : ℕ} (Γ : Block n) (u : Fin 1 → Z4 × Z4) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (n / 2 - 1) := by
  obtain ⟨D, _, h⟩ := mean_bound_uniform ρ Γ
  refine ⟨if (u 0).1 + (u 0).2 = 0 then D * greenModeWeight (-(u 0).2) else 0, ?_⟩
  filter_upwards [h] with ε hε
  refine (hε u).trans_eq ?_
  split <;> ring

/-- The nonprimitive case in the form used by the extraction assembly. -/
theorem remainingMeans (ρ : SmoothCutoff) :
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Γ : Block n), ¬ IsPrimitive (Γ.internal 0) →
    ∀ u : Fin 1 → Z4 × Z4, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (n / 2 - 1) :=
  remainingMeans_of_proposition41 ρ (proposition41 ρ)

/-- Every one-chain component of positive order vanishes after normalization. -/
theorem single_chain_limit (ρ : SmoothCutoff) {n : ℕ} (hn : 1 ≤ n)
    (Γ : Block n) (u : Fin 1 → Z4 × Z4) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := mean_bound ρ Γ u
  refine scaledSpatial_tendsto_zero (C := C) (z := n / 2 - 1) ?_ hC
  have he := Γ.two_mul_card_etaReps
  simp only [Fin.sum_univ_one, singleOrder] at he ⊢
  omega

/-- The remaining connected extraction problem has at least two chains. -/
theorem extractionLimits_of_multiple {ρ : SmoothCutoff}
    (h : ∀ {r : ℕ}, 2 ≤ r → ∀ (m : Fin r → ℕ), (∀ i, 1 ≤ m i) →
      ∀ (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m), Γ.Connected → ¬ Γ.Admissible →
        Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0)) :
    ExtractionLimits ρ := by
  intro r hr m hm u Γ hc ha
  rcases hr.eq_or_lt with hr|hr
  · subst r
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = singleOrder n :=
      ⟨m 0, funext fun i => congrArg m (Subsingleton.elim i 0)⟩
    exact single_chain_limit ρ (hm 0) Γ u
  · exact h hr m hm u Γ hc ha

end

end Anderson4D.Prop36.Extract
