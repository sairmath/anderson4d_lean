module

public import Anderson4D.Prop36.Asymp.BadSectors
public import Anderson4D.Prop36.Asymp.NoHistories

@[expose] public section

/-!
# Reduction of the leading limit to separated critical sectors

A measurable family of regions may be used in place of the whole slot
space provided it contains the separated, maximal single-linkage data
on the support of the covariance factors. The normalized difference
vanishes for every fixed gap threshold.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (ρ : SmoothCutoff)

def slotIntegrand (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4)
    (ε : ℝ) (w : Slot m → T4) : ℂ :=
  boundaryModes hm modes w * (greenProduct Γ w * etaProduct ρ ε Γ w)

lemma measurable_slotIntegrand (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4) (ε : ℝ) :
    Measurable (slotIntegrand Γ ρ hm modes ε) := by
  unfold slotIntegrand
  simp_rw [etaProduct_eq_vertices, greenProduct]
  refine (continuous_boundaryModes hm modes).measurable.mul (Measurable.mul ?_ ?_)
  · exact Finset.measurable_prod _ fun s _ =>
      (measurable_greenFn.comp (by fun_prop : Measurable fun w : Slot m → T4 =>
        w s - w (ChainDiagram.nextSlot s))).complex_ofReal
  · exact Finset.measurable_prod _ fun s _ =>
      ((ρ.measurable_etaEpsT4 ε).comp
        (by fun_prop : Measurable fun w : Slot m → T4 => w s - w (Γ.partner s))).complex_ofReal

theorem exists_slotIntegrand_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4)
      (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ᵐ w : Slot m → T4,
        ‖slotIntegrand Γ ρ hm modes ε w‖ ≤ slotMajorant Γ A ε w := by
  obtain ⟨A, hA, h⟩ := exists_slot_majorant Γ ρ
  refine ⟨A, hA, fun hm modes ε hε hε1 => ?_⟩
  filter_upwards [h ε hε hε1] with w hw
  rw [slotIntegrand, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_boundaryModes_le hm modes w)
    (norm_nonneg _)).trans ((one_mul _).le.trans hw)

variable [Nonempty (Slot m)]

/-- A region containing every relevant configuration except possibly those
in the low-count or short-gap sectors. -/
def CoversCritical (A ε : ℝ) (Δ : ℕ) (S : Set (Slot m → T4)) : Prop :=
  ∀ w : Slot m → T4, w ∉ collisionSet → etaProduct ρ ε Γ w ≠ 0 →
    ¬ BadLabels Γ (etaCut A ε) Δ (slChain (configDist w)) (exLabels w) → w ∈ S

lemma integral_badCover_le (hΓ : Γ.Admissible) {A ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (Δ : ℕ) :
    (∫ w in badCover Γ (etaCut A ε) Δ, slotMajorant Γ A ε w) ≤
      (badSectorConst Γ A Δ * (5 / Real.log 2) ^ (Γ.vertices.card - 2)) *
        |Real.log ε| ^ (Γ.vertices.card - 2) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hc := badSectorConst_nonneg Γ hA0 Δ
  have hcut := etaCut_bound hA hε hε2
  rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos hε.le (by linarith))] at hcut
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun w => twoKindMajorant_nonneg hA0.le w)
    (measurable_twoKindMajorant A ε).aestronglyMeasurable, mul_assoc, ← mul_pow]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_badCover_le Γ hΓ hA0 hε Δ)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcut _) hc

theorem norm_sub_sector_le (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4)
    (hΓ : Γ.Admissible) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hb : ∀ᵐ w, ‖slotIntegrand Γ ρ hm modes ε w‖ ≤ slotMajorant Γ A ε w)
    {Δ : ℕ} {S : Set (Slot m → T4)} (hS : MeasurableSet S)
    (hcrit : CoversCritical Γ ρ A ε Δ S) :
    ‖diagramValue ρ ε m modes Γ - ∫ w in S, slotIntegrand Γ ρ hm modes ε w‖ ≤
      (badSectorConst Γ A Δ * (5 / Real.log 2) ^ (Γ.vertices.card - 2)) *
        |Real.log ε| ^ (Γ.vertices.card - 2) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hi := integrable_twoKindMajorant _ _ _ (slot_ne Γ) (slotGraph_uv Γ)
    (slotGraph_ir Γ hΓ) hA0 hε
  have hf : Integrable (slotIntegrand Γ ρ hm modes ε) :=
    hi.mono' (measurable_slotIntegrand Γ ρ hm modes ε).aestronglyMeasurable hb
  have hn : ∀ᵐ w : Slot m → T4, w ∉ collisionSet := ae_iff.mpr (by
    simpa only [not_not, Set.ofPred_mem_eq] using (volume_collisionSet (V := Slot m)))
  have hM := measurableSet_badCover Γ (etaCut A ε) Δ
  rw [diagramValue_eq_volume Γ hm modes ρ hε hΓ]
  change ‖(∫ w, slotIntegrand Γ ρ hm modes ε w) - _‖ ≤ _
  rw [← integral_add_compl hS hf, add_sub_cancel_left, ← integral_indicator hS.compl]
  refine le_trans ?_ (integral_badCover_le Γ hΓ hA hε hε2 Δ)
  rw [← integral_indicator hM]
  apply norm_integral_le_of_norm_le (hi.indicator hM)
  filter_upwards [hn, hb] with w hw hb'
  have hnn : 0 ≤ (badCover Γ (etaCut A ε) Δ).indicator (slotMajorant Γ A ε) w :=
    Set.indicator_nonneg (fun _ _ => twoKindMajorant_nonneg hA0.le _) w
  by_cases hmem : w ∈ Sᶜ
  · rw [Set.indicator_of_mem hmem]
    by_cases hη : etaProduct ρ ε Γ w = 0
    · simpa only [slotIntegrand, hη, mul_zero, norm_zero] using hnn
    have hbad := mem_badCover Γ hw (not_not.mp (mt (hcrit w hw hη) hmem))
    rw [Set.indicator_of_mem hbad]
    exact hb'
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    exact hnn

omit [Nonempty (Slot m)] in
/-- For every fixed separation threshold, one can discard the complement
of any measurable cover of the critical data. -/
theorem tendsto_scaledDiagram_sub_sector {a b : ℕ} {D : ChainDiagram (twoChains a b)}
    [Nonempty (Slot (twoChains a b))] (u v : Z4 × Z4) (hm : ∀ j, 1 ≤ twoChains a b j)
    (hd : D.Admissible) (hv : 2 ≤ D.vertices.card) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Δ : ℕ) (S : ℝ → Set (Slot (twoChains a b) → T4)),
      (∀ᶠ ε in 𝓝[>] 0, MeasurableSet (S ε) ∧ CoversCritical D ρ A ε Δ (S ε)) →
      Tendsto (fun ε => scaledDiagram ρ u v D ε -
        (↑|Real.log ε| : ℂ)⁻¹ ^ ((a + b) / 2 - 1) *
          ∫ w in S ε, slotIntegrand D ρ hm ![u, v] ε w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := exists_slotIntegrand_bound D ρ
  refine ⟨A, hA, fun Δ S hS => ?_⟩
  let C := badSectorConst D A Δ * (5 / Real.log 2) ^ (D.vertices.card - 2)
  apply squeeze_zero_norm' _ (tendsto_const_div_abs_log_nhdsGT_zero C)
  filter_upwards [self_mem_nhdsWithin, eventually_abs_log_pos, hS,
    eventually_smallScale_le (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hL hs hε2
  have h := norm_sub_sector_le D ρ hm ![u, v] hd hA hε hε2
    (hb _ _ ε hε (by linarith)) hs.1 hs.2
  have he : (a + b) / 2 - 1 = D.vertices.card - 2 + 1 := by
    rw [← card_twoChain_vertices D]
    omega
  rw [scaledDiagram, ← mul_sub, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_abs, inv_pow, inv_mul_le_iff₀ (by positivity), he, pow_succ,
    mul_assoc, mul_div_cancel₀ _ hL.ne', mul_comm _ C]
  exact h

end

end Anderson4D.Prop36
