module

public import Anderson4D.Prop36.Extract.RealKernel

@[expose] public section

/-!
# Normalized real representatives

Changing the kernels at the origin preserves the entire contracted
edge pointwise. At fixed positive logarithm we may therefore take
normalized inputs bounded everywhere by the paper inverse square.
-/

set_option warningAsError true
set_option maxHeartbeats 1100000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram Finset

def UnitKernel (h : T4 → ℝ) := RealInput h ∧ ∀ z, |h z| ≤ invSqKer z

theorem normalize_real {h : T4 → ℝ} (hh : RealInput h) {A : ℝ} (ha : 0 < A)
    (hs : ∀ z : T4, z ≠ 0 → |h z| ≤ A * invSqKer z) :
    ∃ f, UnitKernel f ∧ ∀ z, z ≠ 0 → h z = A * f z := by
  let f := fun z => if z = 0 then (0 : ℝ) else h z / A
  have hinv (T : T4 → T4) (hi : Function.Injective T) (hz : T 0 = 0)
      (he : ∀ z, h (T z) = h z) (z : T4) : f (T z) = f z := by
    have ht : T z = 0 ↔ z = 0 := by rw [← hz, hi.eq_iff, hz]
    simp only [f, ht, he]
  refine ⟨f, ⟨⟨Measurable.ite (measurableSet_singleton 0) measurable_const
    (hh.1.div_const _), ?_⟩, ?_⟩, ?_⟩
  · constructor
    · intro σ
      apply hinv (permuteT4 σ) _ (permuteT4_zero σ) (hh.2.perm_invariant σ)
      simpa only [Function.Injective, permuteT4MeasurableEquiv_apply] using
        (permuteT4MeasurableEquiv σ).injective
    · intro i
      exact hinv (coordinateFlipT4 i) (coordinateFlipMeasurableEquiv i).injective
        (coordinateFlipT4_zero i) (hh.2.even_coord i)
  · intro z
    by_cases hz : z = 0
    · simpa only [f, ite_eq_left hz, abs_zero] using invSqKer_nonneg z
    simp only [f, ite_eq_right hz, abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr ((hs _ hz).trans_eq (mul_comm _ _))
  · intro z hz
    simp only [f, ite_eq_right hz, mul_div_cancel₀ _ ha.ne']

variable {ρ : SmoothCutoff} {d : ℕ} {H : Kernel}

theorem Generated.unit (h : Generated ρ d H) (hb : SpatialBound d H) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ f, UnitKernel f ∧
      ∀ z, z ≠ 0 → H ε z = ((A * |Real.log ε| ^ d * f z : ℝ) : ℂ) := by
  obtain ⟨C, hc⟩ := hb
  let B := |C| + 1
  have hB : 0 < B := by unfold B; positivity
  have hC : C ≤ B := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hc, eventually_abs_log_pos] with ε he hl
  obtain ⟨f, hf, hr⟩ := h.real ε
  have hs (z : T4) (hz : z ≠ 0) :
      |f z| ≤ 4 * B * |Real.log ε| ^ d * invSqKer z := by
    have hi := he z hz
    rw [hr, Complex.norm_real, Real.norm_eq_abs] at hi
    have ht : ‖z‖⁻¹ ^ 2 ≤ 4 * invSqKer z := by
      have hp : 0 < torusDistSq z := lt_of_le_of_ne (torusDistSq_nonneg _)
        (Ne.symm (mt (torusDistSq_eq_zero_iff z).mp hz))
      rw [inv_pow, invSqKer, ← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ (by positivity),
        mul_comm]
      exact torusDistSq_le_four_mul_sq_norm z
    exact hi.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) ht
      (by positivity) (by positivity)).trans_eq (by ring))
  obtain ⟨g, hg, hfg⟩ := normalize_real hf (by positivity) hs
  exact ⟨g, hg, fun z hz => (hr z).trans (congrArg Complex.ofReal (hfg z hz))⟩

theorem contract_cast_off {n : ℕ} (Γ : Block (n + 1)) (ε : ℝ)
    {G : ↥Γ.greenEdges → Kernel} {h : T4 → ℝ} {g : ↥Γ.greenEdges → T4 → ℝ}
    (hh : ∀ z, z ≠ 0 → H ε z = (h z : ℂ))
    (hg : ∀ s z, z ≠ 0 → G s ε z = (g s z : ℂ)) (x : T4) :
    contract ρ Γ H G ε x = (realContract ρ ε Γ h g x : ℂ) := by
  rw [contract, insertBlock, realContract, pointsMeasure, paperMeasure_eq_volume, ← volume_pi,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  have hx : ∀ᵐ w : Slot (singleOrder (n + 1)) → T4, w (pos 0) ≠ x := by
    rw [volume_pi, ← paperMeasure_eq_volume]
    let : NullSingletonClass paperMeasure := ⟨paperMeasure_singleton⟩
    exact Measure.ae_eval_ne _ _ _
  filter_upwards [hx, compl_mem_ae_iff.mpr volume_collisionSet] with w hw hc
  have he (s : ↥Γ.greenEdges) :
      G s ε (w s - w (nextSlot s.val)) = (g s (w s - w (nextSlot s.val)) : ℂ) :=
    hg s _ fun h => hc ⟨_, _, Γ.edges_ne (.inl s), sub_eq_zero.mp h⟩
  simp only [hh _ (sub_ne_zero.mpr hw.symm), defect, zero_sub, greenFn_memE.neg_invariant,
    blockWeight, etaProduct_eq_prod, he, realIntegrand, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub]

end

end Anderson4D.Prop36.Extract
