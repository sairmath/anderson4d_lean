module

public import Anderson4D.Prop36.Extract.Survivor
public import Anderson4D.Prop36.Extract.Budget
public import Anderson4D.Prop36.Wick.FiberBounds

@[expose] public section

/-!
# Normalized decay after a reduction to an admissible survivor

The scalar covers boundary multipliers. Each interior edge comes with
its own Fourier estimate. Only the total logarithmic exponent matters.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology MeasureTheory Finset

variable {r : ℕ} {n m : Fin r → ℕ} (ρ : SmoothCutoff)
  (u : Fin r → Z4 × Z4)

def survivorValue (Δ : ChainDiagram (orders n))
    (H : ∀ j, Fin (n j) → ℝ → T4 → ℂ) (ε : ℝ) : ℂ :=
  ∫ v, boundaryModes (m := orders n) (fun _ => Nat.succ_pos _) u v *
    paths (n := n) (fun j i => H j i ε) v * etaProduct ρ ε Δ v
    ∂pointsMeasure (Slot (orders n))

theorem survivor_bound (Δ : ChainDiagram (orders n)) (ha : Δ.Admissible)
    (H : ∀ j, Fin (n j) → ℝ → T4 → ℂ) (d : ∀ j, Fin (n j) → ℕ)
    (hh : ∀ j i, EdgeBound (H j i) (d j i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖survivorValue ρ u Δ H ε‖ ≤
      B * |Real.log ε| ^ (∑ j, ∑ i, d j i) * ‖diagramValue ρ ε _ u Δ‖ := by
  unfold EdgeBound at hh
  choose C hC hc using hh
  refine ⟨∏ j, ∏ i, C j i, prod_nonneg fun j _ => prod_nonneg fun i _ => hC j i, ?_⟩
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hc j)),
    self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε he hε hε'
  have h := survivor_domination ρ hε hε' (fun _ => Nat.succ_pos _) u Δ ha
    (fun j i => H j i ε) (fun j i => C j i * |Real.log ε| ^ d j i)
    (fun j i => (he j i).1) (fun j i => mul_nonneg (hC j i) (by positivity))
    (fun j i => (he j i).2)
  simpa only [prod_mul_distrib, prod_pow_eq_pow_sum, survivorValue] using h

/-- One saved log on the extracted pairs suffices, even for a disconnected
survivor. No quantitative rate is needed for the final limit. -/
theorem survivor_limit (hr : 1 ≤ r) (Γ : ChainDiagram m)
    (Δ : ChainDiagram (orders n)) (ha : Δ.Admissible)
    {p : ℕ} (hp : 1 ≤ p) (hc : ∑ i, m i = (∑ i, orders n i) + 2 * p)
    (H : ∀ j, Fin (n j) → ℝ → T4 → ℂ) (d : ∀ j, Fin (n j) → ℕ)
    (hh : ∀ j i, EdgeBound (H j i) (d j i))
    (a : ℝ → ℂ) {D : ℝ} (hD : 0 ≤ D) {b : ℕ}
    (hb : b + (∑ j, ∑ i, d j i) < p)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ ≤ D * |Real.log ε| ^ b)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      diagramValue ρ ε _ u Γ = a ε * survivorValue ρ u Δ H ε) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB, h⟩ := survivor_bound ρ u Δ ha H d hh
  apply SubcriticalLogBound.tendsto_zero (f := fun ε => diagramValue ρ ε _ u Γ)
  refine SubcriticalLogBound.of_survivor (ρ := ρ) hr (fun _ => Nat.succ_pos _) u Δ ha hp
    (by rw [hc]) (mul_nonneg hD hB) ?_
  filter_upwards [hs, heq, h, eventually_one_le_abs_log] with ε hs' he hv hl
  rw [he, norm_mul]
  refine (mul_le_mul hs' hv (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_mul_mul_comm D, ← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (by omega)) (mul_nonneg hD hB)) (norm_nonneg _)

end

end Anderson4D.Prop36.Extract
