module

public import Anderson4D.Prop36.LimitAssembly

@[expose] public section

/-!
# Interfaces to deterministic diagram estimates

Express the admissible integral using exactly one covariance per effective
vertex, the Green edges of the diagram, and a continuous test function on
the slot positions. Give the corresponding log-bound criterion for the
connected diagrams with extractions.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology MeasureTheory ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff}

theorem ChainDiagram.etaReps_eq_vertices (Γ : ChainDiagram m) : Γ.etaReps = Γ.vertices := by
  ext s
  rw [vertices, Finset.mem_image]
  constructor
  · intro hs
    exact ⟨s, Finset.mem_univ _, ite_eq_left ((Γ.mem_etaReps _).mp hs).le⟩
  · rintro ⟨t, _, rfl⟩
    rcases Γ.etaReps_cases t with ht|ht
    · rwa [vertex, ite_eq_left ((Γ.mem_etaReps _).mp ht).le]
    · have hlt := (Γ.mem_etaReps _).mp ht
      rw [partner_partner] at hlt
      rwa [vertex, ite_eq_right hlt.not_ge]

theorem ChainDiagram.two_mul_card_vertices (Γ : ChainDiagram m) :
    2 * Γ.vertices.card = ∑ j, m j := by
  rw [← etaReps_eq_vertices, two_mul_card_etaReps]

/-- Spatial integral over slots with a prescribed amplitude and the
repository's unnormalized Haar measure. -/
def spatialKernelIntegral (ρ : SmoothCutoff) (Γ : ChainDiagram m)
    (Φ : (Slot m → T4) → ℂ) (ε : ℝ) : ℂ :=
  ∫ v : Slot m → T4, Φ v *
    ((∏ s ∈ Γ.greenEdges, greenFn (v s - v (nextSlot s)) : ℝ) : ℂ) *
    ((∏ s ∈ Γ.vertices, ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℝ) : ℂ)

theorem diagramValue_eq_spatialKernelIntegral (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) (ha : Γ.Admissible) {ε : ℝ} (hε : 0 < ε) :
    diagramValue ρ ε m u Γ = spatialKernelIntegral ρ Γ (boundaryModes hm u) ε := by
  rw [diagramValue_admissible hm u ρ hε ha, pointsMeasure, paperMeasure_eq_volume,
    ← volume_pi, spatialKernelIntegral]
  simp only [greenProduct, etaProduct_eq_prod, Γ.etaReps_eq_vertices, Complex.ofReal_prod]

/-- The continuous-amplitude slot limit implies the full input for C4
on admissible diagrams. -/
theorem pairLimits_of_slot_integral
    (h : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → ∀ (Γ : ChainDiagram (twoChains a b)),
      Γ.Admissible → ∀ Φ : (Slot (twoChains a b) → T4) → ℂ, Continuous Φ →
      Tendsto (fun ε => ((↑|Real.log ε| : ℂ)⁻¹) ^ (Γ.vertices.card - 1) *
        spatialKernelIntegral ρ Γ Φ ε) (𝓝[>] 0)
        (𝓝 ((((1 / (8 * Real.pi ^ 2)) ^ (Γ.vertices.card - 1) /
          (Γ.vertices.card - 1).factorial : ℝ) : ℂ) * (Γ.bubbleHistories : ℂ) *
            ∫ z : T4, Φ (fun _ => z)))) :
    PairLimits ρ := by
  intro a b ha hb u v Γ hΓ
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have hv : Γ.vertices.card = (a + b) / 2 := by
    have he := Γ.two_mul_card_vertices
    rw [show ∑ j, twoChains a b j = a + b by simp [twoChains, Fin.sum_univ_two]] at he
    omega
  have ht := h ha hb Γ hΓ _ (continuous_boundaryModes hm ![u, v])
  have hd := integral_boundaryModes_diagonal hm u v
  rw [paperMeasure_eq_volume] at hd
  rw [hd, hv] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [scaledDiagram, diagramValue_eq_spatialKernelIntegral hm _ Γ hΓ he]

/-- Any per-diagram integer log bound strictly below half the number
of Green edges suffices on the connected extraction terms. -/
theorem extractionLimits_of_log_bound
    (h : ∀ {k : ℕ}, 1 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      ∀ (u : Fin k → Z4 × Z4) (Γ : ChainDiagram n), Γ.Connected → ¬ Γ.Admissible →
      ∃ (z : ℕ) (C : ℝ), 2 * z < Γ.greenEdges.card ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖diagramValue ρ ε n u Γ‖ ≤ C * |Real.log ε| ^ z) :
    ExtractionLimits ρ := by
  intro k hk n hn u Γ hc ha
  obtain ⟨z, C, hz, hC⟩ := h hk n hn u Γ hc ha
  have := Γ.card_greenEdges hn
  exact scaledSpatial_tendsto_zero (by omega) hC

end

end Anderson4D.Prop36
