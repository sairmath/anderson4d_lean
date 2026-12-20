module

public import Anderson4D.Prop36.Asymp.NoHistories

@[expose] public section

/-!
# The one-pair endpoint of the covariance limit

The matching has just one covariance edge and admissibility leaves no
internal Green edge. Change variables to its offset and the common base
point. The covariance has exactly unit mass and shrinking support.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram Filter Topology

variable (ρ : SmoothCutoff)

/-- The mollified covariance acts as an approximate identity. -/
theorem tendsto_eta_test {f : T4 → ℂ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ u, ρ.etaEpsT4 ε u • f u ∂paperMeasure)
      (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨s, hs, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0))
    (δ / 2) (half_pos hδ)
  have hr : 0 < 2 * ρ.radius := mul_pos two_pos ρ.radius_pos
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le (div_pos hs hr)] with ε he hc
  have hε : 0 < ε := he
  have hi := integrable_eta ρ hε
  have heq : (∫ u, ρ.etaEpsT4 ε u • f 0 ∂paperMeasure) = f 0 := by
    rw [integral_smul_const, integral_eta_eq_one ρ hε, one_smul]
  rw [dist_eq_norm]
  conv_lhs => rhs; rw [← heq]
  have hif : Integrable (fun u => ρ.etaEpsT4 ε u • f u) paperMeasure :=
    hi.smul_bdd M hf.aestronglyMeasurable (.of_forall fun u => hM u (Set.mem_univ _))
  rw [← integral_sub hif (hi.smul_const (f 0))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (δ / 2)) ?_) ?_
  · filter_upwards with u
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
    by_cases hu : ρ.etaEpsT4 ε u = 0
    · simp [hu]
    have hd : dist u 0 < s := by
      rw [dist_zero_right]
      exact (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hu).trans_le
        ((le_div_iff₀' hr).mp hc)
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hcont hd).le)
      (ρ.etaEpsT4_nonneg _ _)
  · rw [integral_mul_const, integral_eta_eq_one ρ hε, one_mul]
    exact half_lt_self hδ

variable {r : ℕ} {m : Fin r → ℕ}

/-- Offset first, then base point. -/
def pairSlots (a : Slot m) : T4 × T4 →+ (Slot m → T4) where
  toFun p s := if s = a then p.2 else p.2 - p.1
  map_zero' := by ext s; split_ifs <;> simp
  map_add' := by
    intro p q
    funext s
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split <;> abel

lemma continuous_pairSlots (a : Slot m) : Continuous (pairSlots a) := by
  apply continuous_pi
  intro s
  simp only [pairSlots, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split <;> fun_prop

private lemma pair_transport {a b : Slot m} (hab : b ≠ a)
    (hc : Fintype.card (Slot m) = 2) (f : (Slot m → T4) → ℂ) :
    (∫ w, f w) = ∫ p, f (pairSlots a p) ∂(paperMeasure.prod paperMeasure) := by
  let g := fun w : Slot m → T4 => (w a - w b, w a)
  have hl : Function.LeftInverse g (pairSlots a) := by
    intro p
    simp [g, pairSlots, hab]
  have hall : ({a, b} : Finset (Slot m)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc, hab.symm])
  have hr : Function.RightInverse g (pairSlots a) := by
    intro w
    funext s
    have h : s ∈ ({a, b} : Finset (Slot m)) := hall.symm ▸ Finset.mem_univ s
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [g, pairSlots, hab]
  let _ : BorelSpace T4 := Pi.borelSpace
  have hp : MeasurePreserving (pairSlots a) (paperMeasure.prod paperMeasure) volume := by
    rw [volume_pi, ← paperMeasure_eq_volume]
    let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
    let _ : MeasurableAdd T4 := inferInstance
    have hsrc : (paperMeasure.prod paperMeasure).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    have htgt : (Measure.pi fun _ : Slot m => paperMeasure).IsAddHaarMeasure := by infer_instance
    apply AddMonoidHom.measurePreserving (continuous_pairSlots a) hr.surjective
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Finset.prod_const,
      Finset.card_univ, hc, sq]
  exact (hp.integral_comp
    ((continuous_pairSlots a).isClosedEmbedding hl.injective).measurableEmbedding f).symm

theorem tendsto_single_pair_test {a b : Slot m} (hab : b ≠ a)
    (hc : Fintype.card (Slot m) = 2) {F : (Slot m → T4) → ℂ} (hF : Continuous F) :
    Tendsto (fun ε => ∫ w, F w * (ρ.etaEpsT4 ε (w a - w b) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ z, F (fun _ => z) ∂paperMeasure)) := by
  let f := fun u z : T4 => F (pairSlots a (u, z))
  have hf : Continuous (Function.uncurry f) := hF.comp (continuous_pairSlots a)
  have h := continuous_parametric_integral_of_continuous (μ := paperMeasure) hf isCompact_univ
  simp only [setIntegral_univ] at h
  have h0 (z : T4) : f 0 z = F (fun _ => z) := by simp [f, pairSlots]
  have ht := tendsto_eta_test ρ h
  simp only [h0] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable (fun p : T4 × T4 => ρ.etaEpsT4 ε p.1 • f p.1 p.2)
      (paperMeasure.prod paperMeasure) :=
    ((integrable_eta ρ hε).comp_fst paperMeasure).smul_bdd M hf.aestronglyMeasurable
      (.of_forall fun p => hM p (Set.mem_univ _))
  rw [pair_transport hab hc]
  simp_rw [← integral_smul]
  refine (integral_prod _ hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with p
  simp [Complex.real_smul, pairSlots, f, hab, mul_comm]

/-- An admissible diagram on one effective vertex acts in the limit by
integrating the test function on the diagonal. -/
theorem tendsto_one_vertex_test (D : ChainDiagram m) (hd : D.Admissible)
    (hv : D.vertices.card = 1) {F : (Slot m → T4) → ℂ} (hF : Continuous F) :
    Tendsto (fun ε => ∫ w, F w * (greenProduct D w * etaProduct ρ ε D w))
      (𝓝[>] 0) (𝓝 (∫ z, F (fun _ => z) ∂paperMeasure)) := by
  have hc : Fintype.card (Slot m) = 2 := by
    rw [← twice_card_vertices D, hv]
  have hg : D.greenEdges = ∅ := by
    have h := slot_ir D hd (S := Finset.univ) (by rw [Finset.card_univ, hc])
    simp only [slotGreens, slotPairs, Finset.mem_univ, and_self, Finset.filter_true,
      hv, Finset.card_univ, hc] at h
    exact Finset.card_eq_zero.mp (by omega)
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hv
  simpa only [greenProduct, hg, Finset.prod_empty, etaProduct_eq_vertices, hs,
    Finset.prod_singleton, one_mul] using tendsto_single_pair_test ρ (D.partner_ne s) hc hF

variable {a b : ℕ} (D : ChainDiagram (twoChains a b))

theorem tendsto_scaledDiagram_one_pair (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : D.Admissible) (hv : D.vertices.card = 1) (u v : Z4 × Z4) :
    Tendsto (scaledDiagram ρ u v D) (𝓝[>] 0) (𝓝 (leadingTerm u v D)) := by
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have ht := tendsto_one_vertex_test ρ D hd hv (continuous_boundaryModes hm ![u, v])
  rw [integral_boundaryModes_diagonal] at ht
  have hn : (a + b) / 2 - 1 = 0 := by rw [← card_twoChain_vertices D, hv]
  have hh : D.bubbleHistories = 1 := by rw [bubbleHistories, hv]; rfl
  rw [leadingTerm, hn, hh, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, Nat.cast_one, mul_one, one_mul]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [scaledDiagram, hn, pow_zero, one_mul, diagramValue_eq_volume D hm _ ρ hε hd]

end

end Anderson4D.Prop36
