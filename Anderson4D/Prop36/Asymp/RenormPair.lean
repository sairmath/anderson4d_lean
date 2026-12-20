module

public import Anderson4D.Prop36.Asymp.RenormEdge
public import Anderson4D.Continuum.PrimitiveBaseSymmetry
public import Anderson4D.Continuum.PrimitiveMajorantIntegral

@[expose] public section

/-!
# An extracted pair on the periodic chain

The input to the outgoing difference is `G(u) ηε(u)`. The estimates also
apply when the internal Green function is replaced by any symmetric
measurable edge bounded by a multiple of the inverse-square kernel.
The two bounds hold simultaneously, without powers of the coupling.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

lemma BlockMoment.integrable_zero {J : T4 → ℝ} {A : ℝ}
    (h : BlockMoment J 0 A) (hm : Measurable J) : Integrable J paperMeasure := by
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  simpa only [pow_zero, one_mul, Real.norm_eq_abs] using h.integrable

lemma BlockMoment.of_majorant {J M : T4 → ℝ} {d : ℕ} {A : ℝ}
    (hJ : Measurable J) (hA : 0 ≤ A) (hM : Integrable M paperMeasure)
    (hpt : ∀ u : T4, u ≠ 0 → ‖u‖ ^ d * |J u| ≤ M u)
    (hdec : ∀ u : T4, u ≠ 0 → ‖u‖ ^ (4 + d) * |J u| ≤ A)
    (hint : (∫ u, M u ∂paperMeasure) ≤ A) : BlockMoment J d A := by
  have hne : ∀ᵐ u : T4 ∂paperMeasure, u ≠ 0 := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
  have hi : Integrable (fun u => ‖u‖ ^ d * |J u|) paperMeasure := by
    refine hM.mono' ((measurable_norm.pow_const d).mul hJ.abs).aestronglyMeasurable ?_
    filter_upwards [hne] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt u hu
  refine ⟨hA, fun u => ?_, hi, (integral_mono_ae hi hM (hne.mono hpt)).trans hint⟩
  by_cases hu : u = 0
  · simpa [hu, zero_pow (show 4 + d ≠ 0 by omega)] using hA
  · exact hdec u hu

variable (ρ : SmoothCutoff)

/-- Two moment bounds with a common constant. -/
theorem exists_local_block_moments {C : ℝ} (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {J : T4 → ℝ}, Measurable J →
      (∀ u : T4, u ≠ 0 → |J u| ≤ C * invSqKer u * ρ.etaEpsT4 ε u) →
      BlockMoment J 0 (A * ε⁻¹ ^ 2) ∧ BlockMoment J 2 A := by
  obtain ⟨B, hB, hb⟩ := exists_integral_invSqKer_mul_primitiveSupportIndicator_le
  obtain ⟨E, hE, he⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  let S := 4 * ρ.radius
  have hS : 0 < S := mul_pos (by norm_num) ρ.radius_pos
  let A := C * E * B * S ^ 2 + C * E * S ^ 2 + C * E * S ^ 4 + C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro ε hε hε1 J hJ hj
  have h2 (u : T4) (hu : u ≠ 0) : ‖u‖ ^ 2 * |J u| ≤ C * ρ.etaEpsT4 ε u := by
    have hd := mt (torusDistSq_eq_zero_iff u).mp hu
    have := ρ.etaEpsT4_nonneg ε u
    refine (mul_le_mul (sq_norm_le_torusDistSq u) (hj u hu) (abs_nonneg _)
      (torusDistSq_nonneg _)).trans_eq ?_
    unfold invSqKer
    field_simp
  have hd (u : T4) (hu : u ≠ 0) (n : ℕ) :
      ‖u‖ ^ (n + 2) * |J u| ≤ (S * ε) ^ n * (C * (ε⁻¹ ^ 4 * E)) := by
    rw [pow_add, mul_assoc]
    by_cases hη : ρ.etaEpsT4 ε u = 0
    · have hz := h2 u hu
      rw [hη, mul_zero] at hz
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).trans (by positivity)
    · have hs : ‖u‖ ≤ S * ε := by
        unfold S
        linarith [ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hη, mul_pos ρ.radius_pos hε]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hs n)
        ((h2 u hu).trans (mul_le_mul_of_nonneg_left (he hε hε1 u) hC.le))
        (by positivity) (by positivity)
  constructor
  · apply BlockMoment.of_majorant hJ (by positivity)
      ((integrable_invSqKer_mul_primitiveSupportIndicator S ε).const_mul (C * (ε⁻¹ ^ 4 * E)))
    · intro u hu
      rw [pow_zero, one_mul]
      apply (hj u hu).trans
      have := invSqKer_nonneg u
      by_cases hη : ρ.etaEpsT4 ε u = 0
      · rw [hη, mul_zero]
        have := primitiveSupportIndicator_nonneg S ε u
        positivity
      · rw [primitiveSupportIndicator_eq_one (show torusDistSq u ≤ (S * ε) ^ 2 from
          ρ.torusDistSq_le_support_of_etaEpsT4_ne_zero hε hη), mul_one]
        exact (mul_le_mul_of_nonneg_left (he hε hε1 u) (by positivity)).trans_eq (by ring)
    · intro u hu
      apply (hd u hu 2).trans
      calc
        _ = C * E * S ^ 2 * ε⁻¹ ^ 2 := by field_simp
        _ ≤ _ := by gcongr; unfold A; linarith [show 0 < C * E * B * S ^ 2 by positivity,
          show 0 < C * E * S ^ 4 by positivity]
    · rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (hb S ε hS hε) (show 0 ≤ C * (ε⁻¹ ^ 4 * E) by
        positivity)).trans
      calc
        _ = C * E * B * S ^ 2 * ε⁻¹ ^ 2 := by field_simp
        _ ≤ _ := by gcongr; unfold A; linarith [show 0 < C * E * S ^ 2 by positivity,
          show 0 < C * E * S ^ 4 by positivity]
  · refine BlockMoment.of_majorant hJ hA.le ((integrable_eta ρ hε).const_mul C) h2 ?_ ?_
    · intro u hu
      apply (hd u hu 4).trans
      calc
        _ = C * E * S ^ 4 := by field_simp
        _ ≤ _ := by unfold A; linarith [show 0 < C * E * B * S ^ 2 by positivity,
          show 0 < C * E * S ^ 2 by positivity]
    · rw [integral_const_mul, integral_eta_eq_one ρ hε, mul_one]
      unfold A
      exact le_add_of_nonneg_left (by positivity)

/-- Simultaneous bounds for the outgoing difference at all nonzero separations.
The near bound is locally integrable and the far bound has the critical power. -/
structure RenormProfile (J : T4 → ℝ) (ε K : ℝ) : Prop where
  nonneg : 0 ≤ K
  measurable : Measurable J
  symmetric : MemEClassT4 J
  section_int : ∀ q : T4, q ≠ 0 →
    Integrable (fun u => J u * (greenFn (q - u) - greenFn q)) paperMeasure
  near : ∀ q : T4, q ≠ 0 → |renormEdge J q| ≤ K * ε⁻¹ ^ 2 * ‖q‖⁻¹ ^ 2
  far : ∀ q : T4, q ≠ 0 → |renormEdge J q| ≤ K * ‖q‖⁻¹ ^ 4

theorem exists_profile_of_moments :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε A : ℝ} {J : T4 → ℝ},
      Measurable J → MemEClassT4 J →
      BlockMoment J 0 (A * ε⁻¹ ^ 2) → BlockMoment J 2 A →
      RenormProfile J ε (K * A) := by
  obtain ⟨K, hK, hk⟩ := exists_renormEdge_bound
  refine ⟨K, hK, ?_⟩
  intro ε A J hm hJ h0 h2
  have hi := h0.integrable_zero hm
  have hn {q : T4} (hq : q ≠ 0) := hk (.inl rfl) hm hJ hi h0 hq
  refine ⟨mul_nonneg hK.le h2.nonneg, hm, hJ, fun _ hq => (hn hq).1, ?_,
    fun _ hq => (hk (.inr rfl) hm hJ hi h2 hq).2⟩
  intro q hq
  rw [mul_assoc K A]
  exact (hn hq).2

/-- Internal Green factor and the one covariance in the extracted pair. -/
def pairBlock (ε : ℝ) (u : T4) : ℝ := greenFn u * ρ.etaEpsT4 ε u

theorem exists_pairBlock_moments :
    ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      BlockMoment (pairBlock ρ ε) 0 (A * ε⁻¹ ^ 2) ∧ BlockMoment (pairBlock ρ ε) 2 A := by
  obtain ⟨C, hC, hg⟩ := greenFn_le
  obtain ⟨A, hA, ha⟩ := exists_local_block_moments ρ hC
  refine ⟨A, hA, ?_⟩
  intro ε hε hε1
  refine ha hε hε1 (measurable_greenFn.mul (ρ.measurable_etaEpsT4 ε)) ?_
  intro u hu
  have h := ρ.etaEpsT4_nonneg ε u
  rw [pairBlock, abs_of_nonneg (mul_nonneg (greenFn_nonneg _) h)]
  apply mul_le_mul_of_nonneg_right _ h
  rw [invSqKer, ← div_eq_mul_inv]
  exact hg u (mt (torusDistSq_eq_zero_iff u).mp hu)

/-- The integral of the two-slot block against its outgoing `diffFactor`
is bounded by `K min(ε⁻² ‖q‖⁻², ‖q‖⁻⁴)`, uniformly for `0 < ε ≤ 1`. -/
theorem exists_pairBlock_profile :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → RenormProfile (pairBlock ρ ε) ε K := by
  obtain ⟨A, hA, ha⟩ := exists_pairBlock_moments ρ
  obtain ⟨K, hK, hk⟩ := exists_profile_of_moments
  refine ⟨K * A, by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨h0, h2⟩ := ha hε hε1
  exact hk (measurable_greenFn.mul (ρ.measurable_etaEpsT4 ε))
    (greenFn_memE.mul (ρ.etaEpsT4_memE ε)) h0 h2

end

end Anderson4D.Prop36
