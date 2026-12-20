module

public import Anderson4D.Prop36.AdmissibleBound
public import Anderson4D.Prop36.Asymp.DiagramBridge
public import Anderson4D.Prop36.Asymp.SlotGraph

@[expose] public section

/-!
# Logarithmic bound for the admissible spatial integral

The graph majorant dominates the actual slot weight away from the null set
of collisions. The resulting bound is uniform in all external modes.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset ChainDiagram Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

theorem exists_slot_kernel_bound (ρ : SmoothCutoff) :
    ∃ A : ℝ, 1 ≤ A ∧ (∀ x : T4, x ≠ 0 → |greenFn x| ≤ kernelBound A 1 false x) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : T4, |ρ.etaEpsT4 ε x| ≤ kernelBound A ε true x := by
  obtain ⟨G, _, hg⟩ := exists_greenFn_norm_bound
  obtain ⟨C, _, hc⟩ := exists_eta_bound ρ
  let A := max (max 1 G) (max C (2 * ρ.radius))
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hG : G ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hC : C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hR : 2 * ρ.radius ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, hA, fun x hx => (hg x hx).trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _)),
    fun ε hε hε1 x => (hc hε hε1 x).trans ?_⟩
  split
  · rename_i hx
    have hm : x ∈ {y : T4 | ‖y‖ ≤ A * ε} :=
      hx.le.trans (mul_le_mul_of_nonneg_right hR hε.le)
    rw [kernelBound, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  · exact kernelBound_nonneg (zero_le_one.trans hA) _ _

/-- Domination on the whole configuration space up to collisions. -/
theorem exists_slot_majorant (ρ : SmoothCutoff) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᵐ w : Slot m → T4,
      ‖greenProduct Γ w * etaProduct ρ ε Γ w‖ ≤
        twoKindMajorant (slotKind Γ) (slotSrc Γ) (slotTgt Γ) A ε w := by
  obtain ⟨A, hA, hg, he⟩ := exists_slot_kernel_bound ρ
  refine ⟨A, hA, fun ε hε hε1 => ?_⟩
  have hn : ∀ᵐ w : Slot m → T4, w ∉ collisionSet := ae_iff.mpr (by
    simpa only [not_not, Set.ofPred_mem_eq] using (volume_collisionSet (V := Slot m)))
  filter_upwards [hn] with w hw
  rw [greenProduct, etaProduct_eq_vertices, norm_mul, norm_prod, norm_prod,
    twoKindMajorant, Fintype.prod_sum_type]
  simp only [slotKind, slotSrc, slotTgt, Sum.elim_inl, Sum.elim_inr, Complex.norm_real, Real.norm_eq_abs]
  rw [← prod_coe_sort Γ.greenEdges, ← prod_coe_sort Γ.vertices]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => ?_)
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => he ε hε hε1 _)
    (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun _ _ => kernelBound_nonneg (zero_le_one.trans hA) _ _)
  exact hg _ (sub_ne_zero.mpr fun h => hw ⟨_, _, slot_ne Γ (.inl s), h⟩)

theorem diagramValue_eq_volume (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4)
    (ρ : SmoothCutoff) {ε : ℝ} (hε : 0 < ε) (hΓ : Γ.Admissible) :
    diagramValue ρ ε m modes Γ =
      ∫ w, boundaryModes hm modes w * (greenProduct Γ w * etaProduct ρ ε Γ w) := by
  rw [diagramValue_admissible hm modes ρ hε hΓ, pointsMeasure, paperMeasure_eq_volume, ← volume_pi]
  simp_rw [mul_assoc]

/-- Uniform in modes, with the actual power-counting exponent of this diagram. -/
theorem exists_norm_diagramValue_le_slotExponent (hm : ∀ j, 1 ≤ m j) (hΓ : Γ.Admissible) (ρ : SmoothCutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ modes : Fin r → Z4 × Z4,
      ‖diagramValue ρ ε m modes Γ‖ ≤ C * |Real.log ε| ^ slotExponent Γ := by
  obtain ⟨A, hA, hmaj⟩ := exists_slot_majorant Γ ρ
  obtain ⟨C, hC, h⟩ := exists_lintegral_twoKindMajorant_le _ _ _
    (slot_ne Γ) (slotGraph_uv Γ) (slotGraph_ir Γ hΓ) A hA
  refine ⟨C, hC, fun ε hε hε2 modes => ?_⟩
  have hε1 : ε ≤ 1 := by linarith
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hi := integrable_twoKindMajorant _ _ _ (slot_ne Γ) (slotGraph_uv Γ)
    (slotGraph_ir Γ hΓ) hA0 hε
  rw [diagramValue_eq_volume Γ hm modes ρ hε hΓ]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) hi ?_).trans ?_)
  · filter_upwards [hmaj ε hε hε1] with w hw
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_boundaryModes_le hm modes w)
      (norm_nonneg _)).trans ((one_mul _).le.trans hw)
  · have hb := h ε hε hε2
    rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos hε.le hε1)] at hb
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun w => twoKindMajorant_nonneg hA0.le w)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

/-- Losing even one logarithm gives a zero normalized limit. -/
theorem tendsto_scaledDiagram_of_exponent_lt {a b : ℕ} (ρ : SmoothCutoff)
    (u v : Z4 × Z4) {D : ChainDiagram (twoChains a b)} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : D.Admissible) (hlt : slotExponent D < (a + b) / 2 - 1) :
    Tendsto (scaledDiagram ρ u v D) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  obtain ⟨C, hC, h⟩ := exists_norm_diagramValue_le_slotExponent D hm hd ρ
  apply squeeze_zero_norm' _ (tendsto_const_div_abs_log_nhdsGT_zero C)
  filter_upwards [eventually_one_le_abs_log, self_mem_nhdsWithin,
    eventually_smallScale_le (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hL hε hε2
  have hpos : 0 < |Real.log ε| := zero_lt_one.trans_le hL
  rw [scaledDiagram, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_abs, inv_pow, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_right (h ε hε hε2 _) hpos.le).trans ?_
  rw [mul_assoc, ← pow_succ, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hlt) hC

end

end Anderson4D.Prop36
