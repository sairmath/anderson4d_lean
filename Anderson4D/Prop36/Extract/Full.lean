module

public import Anderson4D.Prop36.Extract.Reduction

@[expose] public section

/-!
# One-chain diagrams with arbitrary extractions

No slot remains in a full pairing. The only live edge connects the
external points, so its symbol bounds the contribution of the entire
chain. This includes all serial diagrams without a spatial hypothesis.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology MeasureTheory Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {ρ : SmoothCutoff}

theorem full_edge (hf : κ.IsFull) (ha : Available ρ κ) :
    ∃ H, Generated ρ (m / 2) H ∧ EdgeBound H (m / 2 - 1) ∧
      ∀ (ε : ℝ) (x y : T4),
        Integrable (fun v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ))
          (pointsMeasure (Fin m)) →
        (∫ v, (detIntegrand ρ ε m κ (assemble x y v) : ℂ) ∂pointsMeasure (Fin m)) =
          H ε (x - y) := by
  obtain ⟨d, H, hb, h⟩ := reduce_chain ha
  rw [finalActive_eq_empty_of_full hf] at hb h
  have hc := hb.count
  simp [live] at hc
  have hd : d (Fin.last m) = m / 2 := by omega
  refine ⟨H (Fin.last m), hd ▸ hb.gen _, hd ▸ hb.bound _, fun ε x y hi => ?_⟩
  have ht := h ε x y (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one, Transfer] at ht
  rw [(ht hi).2]
  simp [tested, weight, mask, live, edge, prev, leftOf, pointsMeasure, measureReal_def]

theorem single_integral (Γ : Block m) (ε : ℝ) (u : Fin 1 → Z4 × Z4) :
    diagramValue ρ ε _ u Γ =
      ∫ x, ∫ y, charT4 (u 0).1 x * charT4 (u 0).2 y *
        (∫ v, (detIntegrand ρ ε m (Γ.internal 0) (assemble x y v) : ℂ)
          ∂pointsMeasure (Fin m)) ∂paperMeasure ∂paperMeasure := by
  have hx : Γ.crossReps = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun s hs => (mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
  let f := fun j x y v => charT4 (u j).1 x * charT4 (u j).2 y *
    (detIntegrand ρ ε m (Γ.internal j) (assemble x y v) : ℂ)
  have hv (x y : Fin 1 → T4) :=
    integral_slot_prod (singleOrder m) (fun j => f j (x j) (y j))
  have hy (x : Fin 1 → T4) := integral_fintype_prod_eq_prod
    (fun j y => ∫ v, f j (x j) y v ∂pointsMeasure (Fin m)) (μ := fun _ => paperMeasure)
  have he := integral_fintype_prod_eq_prod
    (fun j x => ∫ y, ∫ v, f j x y v ∂pointsMeasure (Fin m) ∂paperMeasure)
    (μ := fun _ => paperMeasure)
  simp only [diagramValue, hx, prod_empty, mul_one]
  change (∫ x, ∫ y, ∫ v : Slot (singleOrder m) → T4,
    ∏ j, f j (x j) (y j) (fun i => v ⟨j, i⟩) ∂pointsMeasure _
    ∂pointsMeasure (Fin 1) ∂pointsMeasure (Fin 1)) = _
  simp_rw [hv]
  change (∫ x, ∫ y, ∏ j, ∫ v, f j (x j) (y j) v ∂pointsMeasure (Fin m)
    ∂pointsMeasure (Fin 1) ∂pointsMeasure (Fin 1)) = _
  simp_rw [hy, he]
  simp only [f, Fin.prod_univ_one, integral_const_mul]

theorem full_eq (Γ : Block m) (ha : Available ρ (Γ.internal 0)) :
    ∃ H, EdgeBound H (m / 2 - 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Fin 1 → Z4 × Z4,
      diagramValue ρ ε _ u Γ = symbol (H ε) (u 0).2 *
        ∫ x, charT4 (u 0).1 x * charT4 (u 0).2 x ∂paperMeasure := by
  obtain ⟨H, hg, hb, h⟩ := full_edge (block_full Γ) ha
  refine ⟨H, hb, fun ε he u => ?_⟩
  have hi := flatIntegrable_of_fieldMomentLaw (singleOrder m)
    (fieldMomentLaw canonicalNoiseModel ρ he) 0 (Γ.internal 0)
  rw [single_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  refine Eq.trans (b := ∫ y, charT4 (u 0).1 x *
    (charT4 (u 0).2 y * H ε (y - x)) ∂paperMeasure) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [hx.prod_right_ae] with y hy
    rw [h ε x y hy, ← hg.even ε (x - y), neg_sub, mul_assoc]
  rw [integral_const_mul, symbol_shift, mul_left_comm]

theorem full_bound (Γ : Block m) (ha : Available ρ (Γ.internal 0)) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u : Fin 1 → Z4 × Z4,
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (m / 2 - 1) := by
  obtain ⟨H, ⟨C, hC, hb⟩, h⟩ := full_eq Γ ha
  refine ⟨C * paperMeasure.real Set.univ, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with ε hh hε
  intro u
  rw [h ε hε, norm_mul, mul_right_comm C]
  refine mul_le_mul ((hh.2 _).trans (mul_le_of_le_one_right (by positivity)
    (resolvent_le_one _))) ?_ (norm_nonneg _) (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [norm_charT4]

theorem full_limit (Γ : Block m) (ha : Available ρ (Γ.internal 0)) (hm : 1 ≤ m)
    (u : Fin 1 → Z4 × Z4) : Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := full_bound Γ ha
  refine scaledSpatial_tendsto_zero (C := C) (z := m / 2 - 1) ?_ (hC.mono fun _ h => h u)
  have he := Γ.two_mul_card_etaReps
  simp only [Fin.sum_univ_one, singleOrder] at he ⊢
  omega

theorem serial_mean_limit (ρ : SmoothCutoff) (Γ : Block m) (hs : Serial (extract (Γ.internal 0)))
    (hm : 1 ≤ m) (u : Fin 1 → Z4 × Z4) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) :=
  full_limit Γ (.inr hs) hm u

end

end Anderson4D.Prop36.Extract
