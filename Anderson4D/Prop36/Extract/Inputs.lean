module

public import Anderson4D.Prop36.Extract.Limits
public import Anderson4D.Prop36.Extract.PrimitiveMean

@[expose] public section

/-!
# Assembly from single-chain means and survivor reductions

A single chain may disappear. For at least two connected chains the
cross singles remain, so every surviving chain is nonempty.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology

/-- The final scalar estimate after serial or nested extractions on
a fully paired chain. Primitive full pairings are already covered. -/
def RemainingMeans (ρ : SmoothCutoff) : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Γ : Block n), ¬ IsPrimitive (Γ.internal 0) →
    ∀ u : Fin 1 → Z4 × Z4, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (n / 2 - 1)

/-- Exact spatial factorization after removing p pairs. Boundary
multipliers are collected into a, interior multipliers into H. -/
def SurvivorReduction (ρ : SmoothCutoff) : Prop :=
  ∀ {r : ℕ}, 2 ≤ r → ∀ (m : Fin r → ℕ), (∀ i, 1 ≤ m i) →
    ∀ (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m), Γ.Connected → ¬ Γ.Admissible →
    ∃ (n : Fin r → ℕ) (Δ : ChainDiagram (orders n)) (p : ℕ)
      (H : ∀ j, Fin (n j) → ℝ → T4 → ℂ) (d : ∀ j, Fin (n j) → ℕ)
      (a : ℝ → ℂ) (D : ℝ) (b : ℕ),
      Δ.Admissible ∧ 1 ≤ p ∧ (∑ i, m i) = (∑ i, orders n i) + 2 * p ∧
      (∀ j i, EdgeBound (H j i) (d j i)) ∧ 0 ≤ D ∧ b + (∑ j, ∑ i, d j i) < p ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ ≤ D * |Real.log ε| ^ b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), diagramValue ρ ε _ u Γ = a ε * survivorValue ρ u Δ H ε

theorem extractionLimits_of_survivors {ρ : SmoothCutoff}
    (hs : RemainingMeans ρ) (hr : SurvivorReduction ρ) : ExtractionLimits ρ := by
  intro r hk m hm u Γ hc hn
  rcases hk.eq_or_lt with h|h
  · subst r
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = singleOrder n :=
      ⟨m 0, funext fun i => congrArg m (Subsingleton.elim i 0)⟩
    by_cases hp : IsPrimitive (Γ.internal 0)
    · exact primitive_mean_limit ρ Γ hp (hm 0) u
    obtain ⟨C, hC⟩ := hs (hm 0) Γ hp u
    refine scaledSpatial_tendsto_zero (C := C) (z := n / 2 - 1) ?_ hC
    have he := Γ.two_mul_card_etaReps
    have hpos : 1 ≤ n := hm 0
    simp only [Fin.sum_univ_one, singleOrder] at he ⊢
    omega
  · obtain ⟨n, Δ, p, H, d, a, D, b, ha, hp, he, hh, hD, hb, hA, hF⟩ :=
      hr h m hm u Γ hc hn
    exact survivor_limit ρ u hk Γ Δ ha hp he H d hh a hD hb hA hF

/-- A position-space estimate suffices for both inputs. -/
theorem reductions_of_physical {ρ : SmoothCutoff} (h : Physical ρ) :
    RemainingMeans ρ ∧ SurvivorReduction ρ := by
  constructor
  · intro n _ Γ _ u
    obtain ⟨C, hC⟩ := full_bound Γ (.inl h)
    exact ⟨C, hC.mono fun _ hh => hh u⟩
  · intro r hr m _ u Γ hc hn
    exact survivor_data hr u hc hn (fun _ => .inl h)

theorem prop36CorrectedFamily_of_survivors (M : NoiseModel) {ρ : SmoothCutoff}
    (hs : RemainingMeans ρ) (hr : SurvivorReduction ρ) : Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_extractionLimits M (extractionLimits_of_survivors hs hr)

end

end Anderson4D.Prop36.Extract
