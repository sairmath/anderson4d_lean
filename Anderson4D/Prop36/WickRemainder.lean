module

public import Anderson4D.Prop36.LimitAssembly

@[expose] public section

/-!
# The remaining Wick error

The admissible part of the normalized Wick error vanishes for every
positive-order family. Thus one may also prove C5 by estimating a
single weighted sum of the remaining diagrams, allowing cancellations
within extraction fibres.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology Finset

variable {r : ℕ} {m : Fin r → ℕ} {lam : ℝ}

theorem tendsto_admissible_wick_error (ρ : SmoothCutoff) (hlam : 0 < lam)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) :
    Tendsto (fun ε => ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => Γ.Admissible),
        (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε => ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram m => Γ.Admissible),
        (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε)
      (𝓝[>] 0) (𝓝 (∑ _Γ ∈ univ.filter (fun Γ : ChainDiagram m => Γ.Admissible), (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro Γ hΓ
    exact (diagramEstimate_admissible ρ hlam hm u Γ (mem_filter.mp hΓ).2).wick_error hm
  rwa [sum_const_zero] at h

/-- Equivalent fixed-family C5 input when extraction terms are estimated in groups. -/
theorem wick_iff_extracted_sum (M : NoiseModel) (ρ : SmoothCutoff) (hlam : 0 < lam)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) ↔
    Tendsto (fun ε =>
      ∑ Γ ∈ univ.filter (fun Γ : ChainDiagram (fun i => (family i).2) => ¬ Γ.Admissible),
        (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam (fun i => (family i).1) Γ ε)
      (𝓝[>] 0) (𝓝 0) := by
  let n := fun i => (family i).2
  let u := fun i => (family i).1
  let f := fun ε (Γ : ChainDiagram n) =>
    (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε
  have hs (ε : ℝ) := sum_filter_add_sum_filter_not univ ChainDiagram.Admissible (f ε)
  have ha := tendsto_admissible_wick_error ρ hlam hm u
  constructor
  · intro h
    have ht := h.sub ha
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [wick_subtraction M ρ lam he family]
    exact sub_eq_iff_eq_add'.mpr (hs ε).symm
  · intro h
    have ht := ha.add h
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [wick_subtraction M ρ lam he family]
    exact hs ε

end

end Anderson4D.Prop36
