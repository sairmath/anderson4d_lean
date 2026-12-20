module

public import Anderson4D.Prop36.Extract.PrimitiveKernel
public import Anderson4D.Prop36.Extract.PrimitiveProfile

@[expose] public section

/-!
# All primitive one-chain means

For a primitive full pairing of order 2q the unscaled mean grows at
most as the (q-1)st power of the absolute logarithm. This saves half
a log in the normalization of a one-chain component.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram

variable {n : ℕ} (ρ : SmoothCutoff)

theorem primitive_mean_bound (Γ : Block (n + 1)) (hp : IsPrimitive (Γ.internal 0))
    (hn : 2 ≤ n + 1) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u : Fin 1 → Z4 × Z4,
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ ((n + 1) / 2 - 1) := by
  obtain ⟨C, hC⟩ := green_primitive_bound Γ ρ hp hn
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hc hε
  intro u
  let P := blockWeight Γ ρ ε (fun _ z => greenFn z)
  have hP (w) : greenProduct Γ w * etaProduct ρ ε Γ w = P w := by
    rw [greenProduct, Finset.prod_subtype Γ.greenEdges (fun _ => Iff.rfl)]
    rfl
  rw [diagramValue_eq _ _ _ _ hε, pointsMeasure, paperMeasure_eq_volume, ← volume_pi]
  simp_rw [primitive_density ρ ε Γ hp, hP]
  exact (norm_full_le P _ _ (blockWeight_translate Γ ρ ε _) _ _).trans
    (hc _ _ (u 0).2)

theorem primitive_mean_limit (Γ : Block n) (hp : IsPrimitive (Γ.internal 0))
    (hn : 1 ≤ n) (u : Fin 1 → Z4 × Z4) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  cases n with
  | zero => omega
  | succ n =>
    have he := Γ.two_mul_card_etaReps
    rw [Fin.sum_univ_one] at he
    change _ = n + 1 at he
    obtain ⟨C, hC⟩ := primitive_mean_bound ρ Γ hp (by omega)
    refine scaledSpatial_tendsto_zero (C := C) (z := (n + 1) / 2 - 1) ?_
      (hC.mono fun _ h => h u)
    rw [Fin.sum_univ_one, singleOrder]
    omega

end

end Anderson4D.Prop36.Extract
