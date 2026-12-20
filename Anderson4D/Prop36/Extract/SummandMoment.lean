module

public import Anderson4D.Prop36.Extract.PortBridge
public import Anderson4D.Prop36.Extract.WeightedEdge
public import Anderson4D.Prop36.Asymp.SlotBound

@[expose] public section

/-!
# Absolute second moment of one primitive summand

Integrate the power-counting bound over all slots. Disintegration at
the two ends and simultaneous translation then remove one Haar volume
and give the required estimate for the endpoint displacement.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset ChainDiagram

variable {q : ℕ} (ρ : SmoothCutoff) (hq : 1 ≤ q) (κ : PartialPairing (Fin (2 * q)))

private def pathEdge (Γ : Block (2 * q)) : Fin (2 * q - 1) ≃ ↥Γ.greenEdges where
  toFun i := ⟨pos (primitiveEdgeLeft q hq i), mem_filter.mpr ⟨mem_univ _, by
    change i.val + 1 < 2 * q
    omega⟩⟩
  invFun s := ⟨s.val.2.val, by
    have h : s.val.2.val + 1 < 2 * q := (mem_filter.mp s.property).2
    omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, hs⟩
    obtain ⟨i, rfl⟩ := pos_surjective s
    rfl

private theorem density_bound (Γ : Block (2 * q)) (hΓ : Γ.internal 0 = κ)
    {A ε : ℝ} (ha : 1 ≤ A) (hη : ∀ x, |ρ.etaEpsT4 ε x| ≤ kernelBound A ε true x)
    {G : Fin (2 * q - 1) → T4 → ℝ} (hg : ∀ i, UnitKernel (G i))
    (w : Slot (singleOrder (2 * q)) → T4) (hw : w ∉ collisionSet) :
    |primitiveIntegrand ρ ε q hq G κ (fun i => w (pos i))| ≤
      twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε w := by
  have hc : primitiveCovarianceProduct ρ ε q κ (fun i => w (pos i)) =
      ∏ s ∈ Γ.etaReps, ρ.etaEpsT4 ε (w s - w (Γ.partner s)) := by
    apply Complex.ofReal_injective
    have hx : Γ.crossReps = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun s hs => (mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
    rw [primitiveCovarianceProduct, Complex.ofReal_prod, Complex.ofReal_prod,
      ← etaProduct_eq_prod, etaProduct, Fin.prod_univ_one, hx, prod_empty, mul_one, hΓ]
    rfl
  rw [primitiveIntegrand, hc, abs_mul, primitiveChainProduct, abs_prod, abs_prod,
    prod_subtype Γ.etaReps (fun _ => Iff.rfl), twoKindMajorant, Fintype.prod_sum_type,
    ← Equiv.prod_comp (pathEdge hq Γ)]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hη _))
    (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun _ _ => kernelBound_nonneg (zero_le_one.trans ha) _ _)
  intro i _
  let s := pathEdge hq Γ i
  have ht : nextSlot s.val = pos (primitiveEdgeRight q hq i) := by
    change nextSlot (pos (primitiveEdgeLeft q hq i)) = _
    simp [nextSlot, pos, singleOrder, primitiveEdgeLeft, primitiveEdgeRight,
      show i.val + 1 < 2 * q by omega]
  let z := w (pos (primitiveEdgeLeft q hq i)) - w (pos (primitiveEdgeRight q hq i))
  have hz : z ≠ 0 := by
    intro hz
    apply hw
    refine ⟨_, _, Γ.edges_ne (.inl s), ?_⟩
    change w s.val = w (nextSlot s.val)
    rw [ht]
    exact sub_eq_zero.mp hz
  change |G i z| ≤ A * ‖w s.val - w (nextSlot s.val)‖⁻¹ ^ 2
  rw [ht]
  apply (hg i).2 z |>.trans
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) ha)
  change invSqKer z ≤ ‖z‖⁻¹ ^ 2
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (sq_norm_le_torusDistSq _)

private theorem integrate_weight {f : T4 → ℝ} (hi : Integrable f paperMeasure) :
    (∫ p : T4 × T4, f (p.1 - p.2) ∂twoPoints) =
      paperMeasure.real Set.univ * ∫ u, f u ∂paperMeasure := by
  have hp : MeasurePreserving (MeasurableEquiv.shearSubRight T4) twoPoints twoPoints := by
    unfold twoPoints
    rw [paperMeasure_eq_volume]
    exact measurePreserving_prod_sub _ _
  have h : Integrable (fun p : T4 × T4 => f (p.1 - p.2)) twoPoints :=
    (hp.integrable_comp_of_integrable (hi.comp_snd (μ := paperMeasure))).swap
  rw [integral_prod_symm _ h]
  have hs (w : T4) : (∫ z, f (z - w) ∂paperMeasure) = ∫ u, f u ∂paperMeasure := by
    rw [paperMeasure_eq_volume, integral_sub_right_eq_self]
  simp only [hs, integral_const, smul_eq_mul]

theorem summand_second (hk : κ ∈ primitiveFullPairings q) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ G : Fin (2 * q - 1) → T4 → ℝ, (∀ i, UnitKernel (G i)) →
      Integrable (radialWeight (summand ρ ε hq G κ)) paperMeasure →
      (∫ u, radialWeight (summand ρ ε hq G κ) u ∂paperMeasure) ≤ C * |Real.log ε| ^ (q - 1) := by
  obtain ⟨hf, hp⟩ := mem_primitiveFullPairings.mp hk
  let Γ := asBlock κ hf
  have hΓ : Γ.internal 0 = κ := PartialPairing.ext (internal_asBlock κ hf)
  obtain ⟨A, ha, _, hη⟩ := exists_slot_kernel_bound ρ
  obtain ⟨C, hc⟩ := quadraticMajorant_bound Γ A ha (hΓ.symm ▸ hp)
  refine ⟨C / paperMeasure.real Set.univ, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one]
    with ε h he he'
  intro G hg hi
  let e : Fin (2 * q) ≃ Slot (singleOrder (2 * q)) :=
    Equiv.ofBijective pos ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, pos_surjective⟩
  obtain ⟨E, heE, heq⟩ := primitive_assembly hq
  let X := (T4 × T4) × (Fin (2 * q - 2) → T4)
  let R := E.trans (MeasurableEquiv.piCongrLeft (fun _ : Slot (singleOrder (2 * q)) => T4) e)
  have hr : MeasurePreserving R (twoPoints.prod (pointsMeasure (Fin (2 * q - 2)))) volume := by
    rw [volume_pi, ← paperMeasure_eq_volume]
    exact (measurePreserving_piCongrLeft (fun _ : Slot (singleOrder (2 * q)) =>
      paperMeasure) e).comp heE
  have hu (p : X) (i : Fin (2 * q)) :
      R p (pos i) = primitiveAssemble q hq p.1.1 p.1.2 p.2 i := by
    change R p (e i) = _
    simp [R, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, heq]
  let D := quadraticMajorant Γ A ε
  have hd : Integrable (fun p => D (R p)) (twoPoints.prod (pointsMeasure (Fin (2 * q - 2)))) :=
    hr.integrable_comp_of_integrable h.1
  have hne : ∀ᵐ p ∂twoPoints, ∀ᵐ v ∂pointsMeasure (Fin (2 * q - 2)),
      R (p, v) ∉ collisionSet :=
    Measure.ae_ae_of_ae_prod (p := fun p => R p ∉ collisionSet) (hr.quasiMeasurePreserving.ae
      (compl_mem_ae_iff.mpr volume_collisionSet))
  rw [div_mul_eq_mul_div, le_div_iff₀ mass_pos, mul_comm, ← integrate_weight hi]
  have hb : (∫ p, D (R p) ∂twoPoints.prod (pointsMeasure (Fin (2 * q - 2)))) ≤
      C * |Real.log ε| ^ (q - 1) := by
    rw [hr.integral_comp' D]
    simpa only [show 2 * q / 2 = q by omega] using h.2
  rw [integral_prod _ hd] at hb
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => radialWeight_nonneg _ _) hd.integral_prod_left ?_) hb
  filter_upwards [hne, hd.prod_right_ae] with p hn hv
  change radialWeight (summand ρ ε hq G κ) (p.1 - p.2) ≤ _
  rw [radialWeight, ← summand_diff, ← abs_of_nonneg (torusDistSq_nonneg _), ← abs_mul,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hv ?_
  filter_upwards [hn] with v hw
  have hl := (mul_le_mul_of_nonneg_left
    (density_bound ρ hq κ Γ hΓ ha (hη ε he he') hg (R (p, v)) hw)
    (torusDistSq_nonneg _)).trans (norm_sq_cancel Γ A (by omega) ha ε (R (p, v)) hw
      ⟨0, by omega⟩ (primitiveLast q hq))
  simp only [hu, primitiveAssemble_zero, primitiveAssemble_last] at hl
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusDistSq_nonneg _)]
  exact hl

end

end Anderson4D.Prop36.Extract
