module

public import Anderson4D.Prop36.Extract.Inputs
public import Anderson4D.Prop36.Extract.CrudePath
public import Anderson4D.Prop36.Extract.MomentCollapse
public import Anderson4D.Prop36.Extract.SummandMoment

@[expose] public section

/-!
# Extraction limits and the corrected Proposition 3.6

At order 2q a primitive block has second moment of order L^(q-1).
Its polynomial cutoff costs one further logarithm in the position-space
estimate. The existing reduction can therefore be iterated on nested
blocks while retaining a strict saving on every modified terminal edge.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology Real

theorem endpointBound (ρ : SmoothCutoff) : EndpointBound ρ := by
  obtain ⟨K, hk, h⟩ := collapse_of_moment
  intro q hq κ hκ
  obtain ⟨B, N, hb, hB⟩ := summand_coarse ρ hq κ
  obtain ⟨C, hC⟩ := summand_second ρ hq κ hκ
  let D := B + |C|
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨K * D * (1 + N), by positivity, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_one_le_abs_log] with ε hc he he' hl
  intro H G hh hg x hx hi
  let A := D * |log ε| ^ (q - 1)
  have ha : 0 ≤ A := by unfold A; positivity
  have hda : D ≤ A := le_mul_of_one_le_right hd (one_le_pow₀ hl)
  have hba : B ≤ A := (le_add_of_nonneg_right (abs_nonneg C)).trans hda
  have hm := summand_input ρ ε hq G κ hg
  have hj (u : T4) (hu : u ≠ 0) :
      |summand ρ ε hq G κ u| ≤ A * (ε ^ N)⁻¹ ^ 2 * invSqKer u :=
    (hB he he' G hg u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hba (by positivity)) (invSqKer_nonneg _))
  have hw := (coarse_integrable hm.1 hj).2
  have hca : C ≤ D := (le_abs_self C).trans (le_add_of_nonneg_left hb)
  have hwa := (hc G hg hw).trans (mul_le_mul_of_nonneg_right hca (by positivity))
  have ht := h (pow_pos he N) (pow_le_one₀ he.le he') ha hm hj hwa hh hx hi
  have hlog : 1 + |log (ε ^ N)| ≤ (1 + N : ℝ) * |log ε| := by
    rw [Real.log_pow, abs_mul, Nat.abs_cast, add_mul, one_mul]
    exact add_le_add_left hl _
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (invSqKer_nonneg _)
  refine (mul_le_mul_of_nonneg_left hlog (mul_nonneg hk.le ha)).trans_eq ?_
  unfold A
  rw [show |log ε| ^ q = |log ε| ^ (q - 1) * |log ε| by
    rw [← pow_succ, Nat.sub_add_cancel hq]]
  ring

theorem physical (ρ : SmoothCutoff) : Physical ρ :=
  physical_of_endpointBound (endpointBound ρ)

theorem survivorReduction (ρ : SmoothCutoff) : SurvivorReduction ρ :=
  (reductions_of_physical (physical ρ)).2

theorem extractionLimits (ρ : SmoothCutoff) : ExtractionLimits ρ :=
  extractionLimits_of_physical (physical ρ)

theorem prop36CorrectedFamily (M : NoiseModel) (ρ : SmoothCutoff) :
    Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_extractionLimits M (extractionLimits ρ)

end

end Anderson4D.Prop36.Extract
