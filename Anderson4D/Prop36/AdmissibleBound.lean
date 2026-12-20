module

public import Anderson4D.Prop36.AdmissibleIntegral
public import Anderson4D.Prop36.SlotGraph
public import Anderson4D.Continuum.PeriodizedCovariance

@[expose] public section

/-!
# Bounding an admissible spatial integral by the two-kind majorant

The boundary Fourier modes have norm at most one. Off the null set of
collisions, each Green kernel is controlled by the inverse square of
the sup norm. The compactly supported covariance has the complementary
scale bound on the matching edges.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram Filter

variable {r : ℕ} {m : Fin r → ℕ}

theorem norm_boundaryModes_le (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4)
    (v : Slot m → T4) : ‖boundaryModes hm u v‖ ≤ 1 := by
  have h (k : Z4) (z : T4) : ‖translatedGreenMode k z‖ ≤ 1 := by
    rw [translatedGreenMode_eq, norm_mul, norm_charT4, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp [Finset.sum_nonneg fun _ _ => sq_nonneg _])
  rw [boundaryModes, norm_mul, norm_prod, norm_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _))).trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _))

theorem etaProduct_eq_prod (ρ : SmoothCutoff) (ε : ℝ) (Γ : ChainDiagram m)
    (v : Slot m → T4) :
    etaProduct ρ ε Γ v =
      ∏ s ∈ Γ.etaReps, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ) := by
  simp only [etaProduct, PartialPairing.pairSupport, Finset.filter_filter,
    Finset.prod_filter, crossReps, etaReps, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases he : (Γ.partner ⟨j, i⟩).1 = j
  · obtain ⟨k, hk⟩ : ∃ k : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, k⟩ := by
      generalize Γ.partner ⟨j, i⟩ = s at he ⊢
      rcases s with ⟨l, k⟩
      change l = j at he
      subst l
      exact ⟨k, rfl⟩
    have hne : k ≠ i := fun h => Γ.partner_ne _ (h ▸ hk)
    rw [Γ.internal_of_partner hk, hk]
    simp [slotKey, Prod.Lex.lt_iff, hne]
  · have hi := PartialPairing.mem_singles.mp ((Γ.mem_singles_iff ⟨j, i⟩).mpr he)
    change Γ.internal j i = i at hi
    simp [hi, Ne.symm he]

private theorem exists_kernel_bound (ρ : SmoothCutoff) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ z : T4, z ≠ 0 → ‖(greenFn z : ℂ)‖ ≤ kernelBound A ε false z) ∧
      (∀ z : T4, ‖(ρ.etaEpsT4 ε z : ℂ)‖ ≤ kernelBound A ε true z) := by
  obtain ⟨C, hC, hG⟩ := greenFn_le
  obtain ⟨D, _, hη⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  let A := max (max 1 C) (max D (2 * ρ.radius))
  have h₁ : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : 2 * ρ.radius ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, h₁, fun ε he he' => ⟨fun z hz => ?_, fun z => ?_⟩⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (greenFn_nonneg _),
      kernelBound, inv_pow, ← div_eq_mul_inv]
    exact (hG z (mt (torusDistSq_eq_zero_iff z).mp hz)).trans
      (div_le_div₀ (hC.le.trans h₂) h₂ (by positivity) (sq_norm_le_torusDistSq z))
  · by_cases hz : ρ.etaEpsT4 ε z = 0
    · rw [hz, Complex.ofReal_zero, norm_zero]
      exact kernelBound_nonneg (zero_le_one.trans h₁) _ _
    have hmem : z ∈ {y : T4 | ‖y‖ ≤ A * ε} :=
      (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero he hz).le.trans
        (mul_le_mul_of_nonneg_right h₄ he.le)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _),
      kernelBound, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm A]
    exact (hη he he' z).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

private theorem majorant_domination (ρ : SmoothCutoff) (ε A : ℝ) (hA : 1 ≤ A)
    (hG : ∀ z : T4, z ≠ 0 → ‖(greenFn z : ℂ)‖ ≤ kernelBound A ε false z)
    (hη : ∀ z : T4, ‖(ρ.etaEpsT4 ε z : ℂ)‖ ≤ kernelBound A ε true z)
    (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m)
    (v : Slot m → T4) (hv : v ∉ collisionSet) :
    ‖boundaryModes hm u v * greenProduct Γ v * etaProduct ρ ε Γ v‖ ≤
      twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε v := by
  rw [twoKindMajorant, Fintype.prod_sum_type, norm_mul, norm_mul,
    greenProduct, etaProduct_eq_prod, norm_prod, norm_prod]
  refine mul_le_mul ((mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (norm_boundaryModes_le hm u v)).trans ?_) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => kernelBound_nonneg (zero_le_one.trans hA) _ _)
  · rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply hG
    exact fun h => hv ⟨_, _, Γ.edges_ne (.inl i), sub_eq_zero.mp h⟩
  · rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hη _

/-- The two-kind engine applied to the actual complex diagram integral. -/
theorem exists_norm_diagramValue_le (ρ : SmoothCutoff) (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (ha : Γ.Admissible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ‖diagramValue ρ ε m u Γ‖ ≤ C * |Real.log ε| ^ zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt := by
  obtain ⟨A, hA, hk⟩ := exists_kernel_bound ρ
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_twoKindMajorant_le Γ.edgeKind Γ.edgeSrc
    Γ.edgeTgt Γ.edges_ne Γ.graph_UV (Γ.graph_IR ha) A hA
  refine ⟨C, hC, fun ε he he' => ?_⟩
  obtain ⟨hG, hη⟩ := hk ε he (by linarith)
  have hint := integrable_twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt Γ.edges_ne
    Γ.graph_UV (Γ.graph_IR ha) (zero_lt_one.trans_le hA) he
  have hmaj : (∫ v, twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε v) ≤
      C * |Real.log ε| ^ zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun v => twoKindMajorant_nonneg (zero_le_one.trans hA) v)
      (measurable_twoKindMajorant A ε).aestronglyMeasurable]
    have hb := hbound ε he he'
    rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos he.le (by linarith))] at hb
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  rw [diagramValue_admissible hm u ρ he ha, pointsMeasure, paperMeasure_eq_volume, ← volume_pi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) hint ?_).trans hmaj)
  filter_upwards [compl_mem_ae_iff.mpr volume_collisionSet] with v hv
  exact majorant_domination ρ ε A hA hG hη hm u Γ v hv

end

end Anderson4D.Prop36
