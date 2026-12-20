module

public import Anderson4D.Prop36.Extract.PrimitiveGraph

@[expose] public section

/-!
# Quadratically weighted primitive blocks

One of the successive displacements controls the endpoint displacement
up to the length of the chain. Cancel its singularity and sum over the
possible choices. The remaining graph has at most n - 2 Green edges.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset ChainDiagram

variable {n : ℕ} (Γ : Block n) (A : ℝ)

def omitMajorant (s : ↥Γ.greenEdges) :=
  twoKindMajorant (keptKind Γ (.inl s)) (keptSrc Γ (.inl s)) (keptTgt Γ (.inl s)) A

theorem omitMajorant_bound (hA : 1 ≤ A) (hp : IsPrimitive (Γ.internal 0))
    (s : ↥Γ.greenEdges) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (omitMajorant Γ A s ε) ∧
      ∫ w, omitMajorant Γ A s ε w ≤ C * |Real.log ε| ^ (n / 2 - 1) := by
  let e : Γ.SlotEdge := .inl s
  have he : Γ.edgeKind e = false := rfl
  have hη : ∃ f, keptKind Γ e f = true := by
    have hc := Γ.two_mul_card_etaReps
    rw [Fin.sum_univ_one] at hc
    have hs := s.val.2.isLt
    simp only [singleOrder] at hc hs
    obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < #Γ.etaReps)
    exact ⟨⟨.inr ⟨t, ht⟩, by simp [e]⟩, rfl⟩
  have hz : zmax₂ (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) ≤ n / 2 - 1 := by
    have h := two_mul_zmax₂_le hη (keptSrc Γ e) (keptTgt Γ e)
    have := kept_count Γ e he
    omega
  obtain ⟨C, hc, hC⟩ := exists_lintegral_twoKindMajorant_le _ _ _ (kept_ne Γ e)
    (kept_UV Γ e) (kept_IR Γ e hp he) A hA
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_one_le_abs_log,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε hlog hε'
  have hpos := zero_lt_one.trans_le hA
  refine ⟨integrable_twoKindMajorant _ _ _ (kept_ne Γ e) (kept_UV Γ e)
    (kept_IR Γ e hp he) hpos hε, ?_⟩
  unfold omitMajorant
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => twoKindMajorant_nonneg hpos.le w)
    (measurable_twoKindMajorant A ε).aestronglyMeasurable]
  have hb := hC ε hε hε'
  rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos hε.le (by linarith))] at hb
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hz) hc)

def quadraticMajorant (ε : ℝ) (w : Slot (singleOrder n) → T4) : ℝ :=
  (4 * (n : ℝ) ^ 2 * A) * ∑ s : ↥Γ.greenEdges, omitMajorant Γ A s ε w

theorem quadraticMajorant_bound (hA : 1 ≤ A) (hp : IsPrimitive (Γ.internal 0)) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (quadraticMajorant Γ A ε) ∧
      ∫ w, quadraticMajorant Γ A ε w ≤ C * |Real.log ε| ^ (n / 2 - 1) := by
  choose C hc using omitMajorant_bound Γ A hA hp
  refine ⟨(4 * (n : ℝ) ^ 2 * A) * ∑ s, C s, ?_⟩
  filter_upwards [eventually_all.mpr hc] with ε he
  have hi (s) (_ : s ∈ univ) := (he s).1
  refine ⟨(integrable_finsetSum univ hi).const_mul _, ?_⟩
  unfold quadraticMajorant
  rw [integral_const_mul, integral_finsetSum _ hi, mul_assoc _ (∑ s, C s), sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (he s).2)
    (by have := zero_le_one.trans hA; positivity)

private theorem edge_controls_endpoint (hn : 2 ≤ n) (w : Slot (singleOrder n) → T4)
    (i j : Fin n) :
    ∃ s : ↥Γ.greenEdges, ‖w (pos i) - w (pos j)‖ ≤
      n * ‖w s - w (nextSlot s.val)‖ := by
  let f := fun s : ↥Γ.greenEdges => ‖w s - w (nextSlot s.val)‖
  have hne : (univ : Finset ↥Γ.greenEdges).Nonempty := by
    have hg := Γ.card_greenEdges (fun _ => show 1 ≤ n by omega)
    simp only [Fin.sum_univ_one, singleOrder] at hg
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < #Γ.greenEdges)
    exact ⟨⟨s, hs⟩, mem_univ _⟩
  obtain ⟨s, _, hs⟩ := exists_max_image univ f hne
  have hstep (j : ℕ) (hj : j + 1 < n) :
      ‖w (pos ⟨j, by omega⟩) - w (pos ⟨j + 1, hj⟩)‖ ≤ f s := by
    let g : ↥Γ.greenEdges := ⟨pos ⟨j, by omega⟩, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    simpa [f, g, pos, nextSlot, singleOrder, hj] using hs g (mem_univ _)
  have hrun (a b : Fin n) (hab : a ≤ b) :
      ‖w (pos a) - w (pos b)‖ ≤ n * f s := by
    have h (m : ℕ) (hm : a.val ≤ m) (hm' : m < n) :
        ‖w (pos a) - w (pos ⟨m, hm'⟩)‖ ≤ m * f s := by
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Fin.eta, sub_self, norm_zero]
        exact mul_nonneg (by positivity) (norm_nonneg _)
      | succ m _ ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (w (pos ⟨m, by omega⟩)) _).trans
          (add_le_add (ih (by omega)) (hstep m hm'))
    exact (h b.val hab b.isLt).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast b.isLt.le) (norm_nonneg _))
  refine ⟨s, ?_⟩
  rcases le_total i j with h|h
  · exact hrun _ _ h
  · rw [norm_sub_rev]
    exact hrun _ _ h

theorem norm_sq_cancel (hn : 2 ≤ n) (hA : 1 ≤ A) (ε : ℝ)
    (w : Slot (singleOrder n) → T4) (hw : w ∉ collisionSet)
    (i j : Fin n) :
    torusDistSq (w (pos i) - w (pos j)) *
      twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε w ≤ quadraticMajorant Γ A ε w := by
  obtain ⟨s, hs⟩ := edge_controls_endpoint Γ hn w i j
  let e : Γ.SlotEdge := .inl s
  let R := ‖w s - w (nextSlot s.val)‖
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw ⟨_, _, Γ.edges_ne e, h⟩)
  have hprod : twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε w =
      (A * R⁻¹ ^ 2) * omitMajorant Γ A s ε w := by
    unfold twoKindMajorant
    rw [← mul_prod_erase _ _ (mem_univ e),
      prod_subtype (univ.erase e) (p := fun x => x ≠ e) (by simp)]
    rfl
  have h₀ := zero_le_one.trans hA
  have hle : torusDistSq (w (pos i) - w (pos j)) ≤ 4 * (n * R) ^ 2 :=
    (torusDistSq_le_four_mul_sq_norm _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hle (twoKindMajorant_nonneg h₀ _)).trans ?_
  rw [hprod, ← mul_assoc, show 4 * (n * R) ^ 2 * (A * R⁻¹ ^ 2) = 4 * (n : ℝ) ^ 2 * A by
    field_simp]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun s => omitMajorant Γ A s ε w)
    (fun _ _ => twoKindMajorant_nonneg h₀ _) (mem_univ s)) (by positivity)

end

end Anderson4D.Prop36.Extract
