module

public import Anderson4D.Prop36.Asymp.RenormFourier

@[expose] public section

/-!
# A logarithmic bound for a translated inverse-square potential

A uniform polynomial cutoff on the potential is enough to truncate
one of the two inverse squares. The resulting critical kernel has mass
at most logarithmic in the cutoff. This uses only the total mass of the
source, even when it is concentrated away from zero.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Real


def critical (δ : ℝ) (q : T4) : ℝ := invSqKer q * min (invSqKer q) (δ⁻¹ ^ 2)

theorem critical_nonneg (δ : ℝ) (q : T4) : 0 ≤ critical δ q :=
  mul_nonneg (invSqKer_nonneg _) (le_min (invSqKer_nonneg _) (sq_nonneg _))

theorem critical_cross {δ : ℝ} {a : T4} (ha : invSqKer a ≤ δ⁻¹ ^ 2) (b : T4) :
    invSqKer a * invSqKer b ≤ critical δ a + critical δ b := by
  rcases le_total (invSqKer a) (invSqKer b) with h|h
  · apply le_add_of_nonneg_of_le (critical_nonneg _ _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_min h ha) (invSqKer_nonneg _)
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_min h (h.trans ha))
      (invSqKer_nonneg _)) (critical_nonneg _ _)

theorem dist_mul_inv (q : T4) (hq : q ≠ 0) : torusDistSq q * invSqKer q = 1 :=
  mul_inv_cancel₀ (mt (torusDistSq_eq_zero_iff q).mp hq)

theorem critical_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      Integrable (critical δ) paperMeasure ∧
      (∫ t, critical δ t ∂paperMeasure) ≤ C * (1 + |log δ|) := by
  obtain ⟨C, hC, hc⟩ := exists_critical_moment
  refine ⟨C, hC, ?_⟩
  intro δ hd hd'
  have hm : Measurable (critical δ) :=
    measurable_invSqKer.mul (measurable_invSqKer.min measurable_const)
  have hb (q : T4) (hq : q ≠ 0) : ‖q‖ ^ 2 * invSqKer q ≤ 1 :=
    (mul_le_mul_of_nonneg_right (sq_norm_le_torusDistSq _) (invSqKer_nonneg _)).trans_eq
      (dist_mul_inv q hq)
  have h := hc (d := 0) hd hd' zero_le_one hm (fun q hq => by
    rw [Nat.add_zero, abs_of_nonneg (critical_nonneg _ _), critical, ← mul_assoc]
    exact mul_le_mul (hb q hq) (min_le_right _ _) (le_min (invSqKer_nonneg _) (sq_nonneg _))
      zero_le_one) (fun q hq => by
    rw [Nat.add_zero, abs_of_nonneg (critical_nonneg _ _), critical,
      show ‖q‖ ^ 4 = ‖q‖ ^ 2 * ‖q‖ ^ 2 by ring, mul_mul_mul_comm]
    simpa only [one_mul] using mul_le_mul (hb q hq)
      ((mul_le_mul_of_nonneg_left (min_le_left _ (δ⁻¹ ^ 2)) (sq_nonneg ‖q‖)).trans (hb q hq))
      (mul_nonneg (sq_nonneg _) (le_min (invSqKer_nonneg _) (sq_nonneg _))) zero_le_one)
  exact ⟨h.integrable_zero hm, by
    simpa only [pow_zero, one_mul, mul_one, abs_of_nonneg (critical_nonneg _ _)] using h.mass⟩

local instance : paperMeasure.IsAddRightInvariant := by
  rw [paperMeasure_eq_volume]
  infer_instance

theorem ae_edge_integrable {f g : T4 → ℝ} (hf : Integrable f paperMeasure)
    (hg : Integrable g paperMeasure) :
    ∀ᵐ q ∂paperMeasure, Integrable (fun u => f u * g (q - u)) paperMeasure :=
  (hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg).prod_right_ae

theorem edge_integral {f g : T4 → ℝ} (hf : Integrable f paperMeasure)
    (hg : Integrable g paperMeasure) :
    (∫ q, edgeConv f g q ∂paperMeasure) =
      (∫ q, f q ∂paperMeasure) * ∫ q, g q ∂paperMeasure :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Only the first, coarse bound on W sees the small scale δ. -/
theorem potential_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ A D : ℝ} {f W : T4 → ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ A → 0 ≤ D →
      (∀ q, 0 ≤ f q) → Integrable f paperMeasure → (∫ q, f q ∂paperMeasure) ≤ A →
      (∀ q, 0 ≤ W q) → (∀ᵐ q ∂paperMeasure, W q ≤ D * A * δ⁻¹ ^ 2) →
      (∀ᵐ q ∂paperMeasure, W q ≤ D * (A * invSqKer q + edgeConv f invSqKer q)) →
      ∀ y : T4, ∃ g : T4 → ℝ, Integrable g paperMeasure ∧
        (∀ᵐ q ∂paperMeasure, invSqKer (y - q) * W q ≤ g q) ∧
        (∫ q, g q ∂paperMeasure) ≤ C * D * A * (1 + |log δ|) := by
  obtain ⟨C, hC, hc⟩ := critical_mass
  refine ⟨4 * C, by positivity, ?_⟩
  intro δ A D f W hd hd' ha hD hf hi hm _ hw hb y
  obtain ⟨hj, hh⟩ := hc hd hd'
  have hy : Integrable (fun q => critical δ (q - y)) paperMeasure := by
    rw [paperMeasure_eq_volume] at hj ⊢
    exact hj.comp_sub_right y
  have he : (∫ q, critical δ (q - y) ∂paperMeasure) = ∫ q, critical δ q ∂paperMeasure := by
    rw [paperMeasure_eq_volume, integral_sub_right_eq_self]
  have ht := integrable_edgeConv hi hj
  refine ⟨_, ((((hy.add hj).const_mul A).add
    ((hy.mul_const A).add ht)).const_mul D), ?_, ?_⟩
  · filter_upwards [hw, hb, ae_edge_integrable hi hj] with q hq hq' hiq
    simp only [Pi.add_apply]
    rw [invSqKer_sub_comm y q]
    have hn := critical_nonneg δ (q - y)
    have hn' := critical_nonneg δ q
    have hn'' : 0 ≤ edgeConv f (critical δ) q :=
      integral_nonneg fun _ => mul_nonneg (hf _) (critical_nonneg _ _)
    by_cases h : invSqKer (q - y) ≤ δ⁻¹ ^ 2
    · apply (mul_le_mul_of_nonneg_left hq' (invSqKer_nonneg _)).trans
      rw [mul_left_comm, mul_add, mul_left_comm _ A]
      apply mul_le_mul_of_nonneg_left _ hD
      refine add_le_add (mul_le_mul_of_nonneg_left (critical_cross h q) ha) ?_
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hm hn) _)
      unfold edgeConv
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) hiq]
      refine integral_mono_of_nonneg ?_ ((hi.const_mul _).add hiq) ?_
      · exact Eventually.of_forall fun _ =>
          mul_nonneg (invSqKer_nonneg _) (mul_nonneg (hf _) (invSqKer_nonneg _))
      · filter_upwards with u
        rw [mul_left_comm, mul_comm (critical δ _) (f u), ← mul_add]
        exact mul_le_mul_of_nonneg_left (critical_cross h _) (hf _)
    · apply (mul_le_mul_of_nonneg_left hq (invSqKer_nonneg _)).trans
      rw [show invSqKer (q - y) * (D * A * δ⁻¹ ^ 2) = D * (A * critical δ (q - y)) by
        rw [critical, min_eq_right (le_of_not_ge h)]; ring]
      gcongr
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hn') ha) (by positivity)
  · rw [integral_const_mul, integral_add' ((hy.add hj).const_mul _) ((hy.mul_const _).add ht),
      integral_const_mul, integral_add' hy hj, integral_add' (hy.mul_const _) ht,
      integral_mul_const, he, edge_integral hi hj]
    have hn := integral_nonneg (μ := paperMeasure) (f := critical δ) (critical_nonneg δ)
    have hfn := integral_nonneg (μ := paperMeasure) (f := f) hf
    calc
      _ ≤ D * (A * (C * (1 + |log δ|) + C * (1 + |log δ|)) +
          (C * (1 + |log δ|) * A + A * (C * (1 + |log δ|)))) := by gcongr
      _ = _ := by ring

end

end Anderson4D.Prop36.Extract
