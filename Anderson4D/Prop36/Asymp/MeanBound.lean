module

public import Anderson4D.Prop36.Asymp.MeanIteration
public import Anderson4D.Prop36.Asymp.MeanStart

@[expose] public section

/-!
# Mean bound from the ordinary primitive kernel estimate

For a one-chain diagram the entire pairing is internal. The contraction
therefore ends at one effective edge between the two external variables.
For pair removals alone, including arbitrary nestings and serial products,
the first-order estimate suffices.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open SingleChain Filter Topology Finset

variable {m : ℕ} (ρ : SmoothCutoff) (Γ : Block m)

theorem contracts_full (hc : Proposition41 ρ ∨ m = 2 * (extract (Γ.internal 0)).length) :
    ∃ F, Contracts (original ρ Γ) F ∧ Live F (m / 2) := by
  have hf := block_full Γ
  obtain ⟨ps, hp, hs, ho⟩ := ordered_plan hf
  have h : Proposition41 ρ ∨ #(univ : Finset (Fin m)) = 2 * ps.length := by
    rw [card_univ, Fintype.card_fin, hp.length_eq]
    exact hc
  obtain ⟨H, hH, hL⟩ := hs.contract ρ ho (ready_univ ps) (isFullyPairedOn_univ_iff.mpr hf)
    h (fun _ _ => greenFn) (fun _ => 0) (fun _ => live_green) (fun _ _ => rfl)
  exact ⟨H, contracts_original hp hH, by simpa using hL⟩

/-- Any number of pair removals, in any nesting pattern. -/
theorem mean_bound_pairs (h : m = 2 * (extract (Γ.internal 0)).length)
    (u : Fin 1 → Z4 × Z4) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (m / 2 - 1) := by
  obtain ⟨_, hc, hf⟩ := contracts_full ρ Γ (.inr h)
  exact mean_bound_of_contracts hc hf u

theorem remainingMeans_of_proposition41 (ρ : SmoothCutoff) (h : Proposition41 ρ) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (Γ : Block n), ¬ IsPrimitive (Γ.internal 0) →
      ∀ u : Fin 1 → Z4 × Z4, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (n / 2 - 1) := by
  intro n _ Γ _ u
  obtain ⟨_, hc, hf⟩ := contracts_full ρ Γ (.inl h)
  exact mean_bound_of_contracts hc hf u

end

end Anderson4D.Prop36.Extract
