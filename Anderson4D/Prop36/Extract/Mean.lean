module

public import Anderson4D.Prop36.Extract.Collapse
public import Anderson4D.Prop36.Extract.Profile

@[expose] public section

/-!
# A fully extracted chain of order two

The order-two mean equals a bounded external Fourier coefficient times
the multiplier of the unique block. Thus the single inverse square root
in the normalization suffices to send this term to zero.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

variable (ρ : SmoothCutoff) {ε : ℝ}

theorem one_chain_eq {n : ℕ} (hε : 0 < ε)
    (u : Fin 1 → Z4 × Z4) (Γ : ChainDiagram (fun _ : Fin 1 => n)) :
    diagramValue ρ ε _ u Γ =
      ∫ v, profile ρ ε (Γ.internal 0) (u 0) v ∂pointsMeasure (Fin n) := by
  have hx : Γ.crossReps = ∅ := by
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hs =>
      (Finset.mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
  rw [diagramValue_eq ρ ε u Γ hε]
  simp only [density, hx, Finset.prod_empty, mul_one]
  rw [integral_slot_prod _ (fun j => profile ρ ε (Γ.internal j) (u j)), Fin.prod_univ_one]

private theorem internal_two (Γ : ChainDiagram (fun _ : Fin 1 => 2)) :
    Γ.internal 0 = pairingFinTwo := by
  have hn (i : Fin 2) : Γ.internal 0 i ≠ i := by
    intro h
    exact (Γ.mem_singles_iff ⟨0, i⟩).mp (PartialPairing.mem_singles.mpr h)
      (Subsingleton.elim _ _)
  apply PartialPairing.ext
  intro i
  have := hn i
  fin_cases i <;> simp at * <;> omega

theorem profile_two (ε : ℝ) (u : Z4 × Z4) (v : Fin 2 → T4) :
    profile ρ ε pairingFinTwo u v =
      translatedGreenMode u.1 (v 0) * (pairKernel ρ ε (v 0 - v 1) : ℂ) *
        (translatedGreenMode u.2 (v 1) - translatedGreenMode u.2 (v 0)) := by
  rw [mul_right_comm]
  apply profile_difference
  intro x y
  rw [detIntegrand, pairingFinTwo_extract, pairingFinTwo_lowerSupport,
    Fin.prod_univ_three, Finset.prod_singleton, pairingFinTwo_zero]
  norm_num [pairKernel, diffFactor, assemble, varIdx, Fin.ext_iff, Fin.val_succ]
  rw [green_symm y, green_symm y]
  ring

/-- The external factor left when an entire chain is contracted. -/
def scalarMode (u : Z4 × Z4) :=
  ∫ x, translatedGreenMode u.1 x * charT4 u.2 x ∂paperMeasure

theorem mean_two_eq (hε : 0 < ε)
    (u : Fin 1 → Z4 × Z4) (Γ : ChainDiagram (fun _ : Fin 1 => 2)) :
    diagramValue ρ ε _ u Γ =
      scalarMode (u 0) * multiplier (pairKernel ρ ε) (u 0).2 := by
  rw [one_chain_eq ρ hε, internal_two,
    ← (measurePreserving_finTwoArrow paperMeasure).symm.integral_comp']
  simp_rw [profile_two]
  exact integrate_full (pairKernel_even ρ ε) _ _

theorem mean_two_limit (u : Fin 1 → Z4 × Z4) (Γ : ChainDiagram (fun _ : Fin 1 => 2)) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := pair_multiplier_bound ρ
  apply scaledSpatial_tendsto_zero (z := 0) (C := ‖scalarMode (u 0)‖ * B) (by simp)
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε he he'
  rw [mean_two_eq ρ he, norm_mul, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (hb ε he he' _) (norm_nonneg _)

end

end Anderson4D.Prop36.Extract
