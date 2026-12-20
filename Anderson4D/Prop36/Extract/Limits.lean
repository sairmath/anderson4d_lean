module

public import Anderson4D.Prop36.Extract.Family
public import Anderson4D.Prop36.Extract.Full
public import Anderson4D.Prop36.ExtractionAssembly

@[expose] public section

/-!
# The extraction limit from the position-space bound

This proves the limit unconditionally for every diagram with serial
extractions on each chain. The only additional input for nested diagrams
is the inverse-square estimate for generated kernels.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology Finset

variable {ρ : SmoothCutoff} {r : ℕ} {m n : Fin r → ℕ} {Γ : ChainDiagram m}

theorem outside_bound (a : Family ρ Γ) (e : Enum Γ (orders n)) (u : Fin r → Z4 × Z4) :
    Growth (outside a e u) (exteriorCost e (fun j => (a j).d)) := by
  unfold outside exteriorCost
  apply Growth.prod
  intro j
  exact (((a j).budget.bound (Fin.last (m j))).scalar (u j).2).mul
    (((a j).budget.bound _).scalar (u j).1)

/-- All data needed for the survivor limit, including the strict saving. -/
theorem survivor_data (hr : 2 ≤ r) (u : Fin r → Z4 × Z4) (hc : Γ.Connected)
    (hn : ¬ Γ.Admissible) (ha : ∀ j, Available ρ (Γ.internal j)) :
    ∃ (n : Fin r → ℕ) (Δ : ChainDiagram (orders n)) (p : ℕ)
      (H : ∀ j, Fin (n j) → Kernel) (d : ∀ j, Fin (n j) → ℕ)
      (a : ℝ → ℂ) (D : ℝ) (b : ℕ),
      Δ.Admissible ∧ 1 ≤ p ∧ (∑ i, m i) = (∑ i, orders n i) + 2 * p ∧
      (∀ j i, EdgeBound (H j i) (d j i)) ∧ 0 ≤ D ∧ b + (∑ j, ∑ i, d j i) < p ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ ≤ D * |Real.log ε| ^ b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), diagramValue ρ ε _ u Γ = a ε * survivorValue ρ u Δ H ε := by
  let n := fun j => #(finalActive (Γ.internal j)) - 1
  have hsize (j) : #(finalActive (Γ.internal j)) = n j + 1 :=
    (Nat.sub_add_cancel (card_pos.mpr (final_nonempty hr hc j))).symm
  let e : Enum Γ (orders n) := fun j => (finalActive (Γ.internal j)).orderIsoOfFin (hsize j)
  let a : Family ρ Γ := fun j => Classical.choice (reduced_nonempty (ha j))
  let d := fun j => (a j).d
  obtain ⟨D, hD, h⟩ := outside_bound a e u
  obtain ⟨he, hb⟩ := saving e d (fun j => (a j).budget) hn
  refine ⟨n, keptDiagram e, cost Γ d, remaining a e, (fun j i => middle (e j) (d j) i - 1),
    outside a e u, D, exteriorCost e d, keptDiagram_admissible e, by omega, he,
    fun j i => (a j).budget.bound _, hD, hb, h, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε hε'
  exact family_factor a e u hε hε'

theorem connected_limit (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4)
    (hc : Γ.Connected) (hn : ¬ Γ.Admissible) (ha : ∀ j, Available ρ (Γ.internal j)) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = singleOrder n :=
      ⟨m 0, funext fun i => congrArg m (Subsingleton.elim i 0)⟩
    exact full_limit Γ (ha 0) (hm 0) u
  obtain ⟨n, Δ, p, H, d, a, D, b, had, hp, he, hh, hD, hb, hA, hF⟩ :=
    survivor_data h u hc hn ha
  exact survivor_limit ρ u hr Γ Δ had hp he H d hh a hD hb hA hF

theorem serial_limit (ρ : SmoothCutoff) (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (hc : Γ.Connected) (hn : ¬ Γ.Admissible)
    (hs : ∀ j, Serial (extract (Γ.internal j))) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) :=
  connected_limit hr hm u hc hn (fun j => .inr (hs j))

theorem extractionLimits_of_physical (h : Physical ρ) : ExtractionLimits ρ :=
  fun hr _ hm u _ hc hn => connected_limit hr hm u hc hn (fun _ => .inl h)

theorem prop36CorrectedFamily_of_physical (M : NoiseModel) (h : Physical ρ) :
    Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_extractionLimits M (extractionLimits_of_physical h)

end

end Anderson4D.Prop36.Extract
