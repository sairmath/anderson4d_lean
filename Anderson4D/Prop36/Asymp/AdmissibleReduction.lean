module

public import Anderson4D.Prop36.Asymp.SinglePair
public import Anderson4D.Prop36.Asymp.MassReduction

@[expose] public section

/-!
# The remaining leading-mass problem for admissible diagrams

The mass is the integral of the internal Green and covariance factors over
all slots, divided by the volume of the torus. The only hypothesis here is
its logarithmic asymptotic for diagrams with a positive history count and
at least two pairs. There are no modes or coupling constants in that limit.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Filter Topology

theorem admissible_limits_of_positive_masses {a b : ℕ} (ρ : SmoothCutoff)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmass : ∀ D : ChainDiagram (twoChains a b), D.Admissible → 2 ≤ D.vertices.card →
      0 < D.bubbleHistories → Tendsto (scaledMass ρ D) (𝓝[>] 0) (𝓝 (leadingMass D)))
    (u v : Z4 × Z4) :
    ∀ Γ : ChainDiagram (twoChains a b), Γ.Admissible →
      Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ)) := by
  intro Γ hΓ
  by_cases hv : 2 ≤ Γ.vertices.card
  · rcases Nat.eq_zero_or_pos Γ.bubbleHistories with hh | hh
    · exact tendsto_scaledDiagram_of_no_histories Γ ρ u v ha hb hΓ hh
    · exact tendsto_scaledDiagram_of_mass ρ Γ ha hb hΓ hv (hmass Γ hΓ hv hh) u v
  · have := card_twoChain_vertices Γ
    exact tendsto_scaledDiagram_one_pair ρ Γ ha hb hΓ (by omega) u v

end Anderson4D.Prop36
