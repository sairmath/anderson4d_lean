module

public import Anderson4D.Prop36.Asymp.SlotBound
public import Anderson4D.Prop36.Asymp.SlotHistories

@[expose] public section

/-!
# The admissible covariance limit when there is no ranked history

This is the zero-coefficient case of the first diagram-limit hypothesis of
`covariance_of_diagram_limits`. It includes every admissible diagram for which
all single-linkage chains lose at least one free logarithm.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Filter Topology

variable {a b : ℕ} (Γ : ChainDiagram (twoChains a b))

lemma card_twoChain_vertices : Γ.vertices.card = (a + b) / 2 := by
  have hs : Fintype.card (Slot (twoChains a b)) = a + b := by
    change Fintype.card (Σ j, Fin (twoChains a b j)) = _
    rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin]
    rfl
  have h := (twice_card_vertices Γ).trans hs
  omega

theorem tendsto_scaledDiagram_of_no_histories (ρ : SmoothCutoff) (u v : Z4 × Z4)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hΓ : Γ.Admissible) (hz : Γ.bubbleHistories = 0) :
    Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ)) := by
  have : Nonempty (Slot (twoChains a b)) := ⟨⟨0, ⟨0, ha⟩⟩⟩
  have he := slotExponent_lt_of_no_histories Γ hΓ hz
  rw [card_twoChain_vertices] at he
  rw [leadingTerm, hz, Nat.cast_zero, mul_zero, zero_mul]
  exact tendsto_scaledDiagram_of_exponent_lt ρ u v ha hb hΓ he

end Anderson4D.Prop36
