module

public import Anderson4D.Prop36.Asymp.LabelLimit

@[expose] public section

/-!
# Squeezing a complex mass by real integrals

For every fixed relative tolerance there can be a different comparison
region. First take the small-scale limit at fixed tolerance, then shrink
the tolerance to zero.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Filter Topology

theorem tendsto_of_real_comparisons {F : ℝ → ℂ} {c : ℝ} (k : ℕ)
    (h : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ f g : ℝ → ℝ,
      Tendsto f (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun ε => F ε - (g ε : ℂ)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - τ) ^ k * f ε ≤ g ε ∧ g ε ≤ (1 + τ) ^ k * f ε) :
    Tendsto F (𝓝[>] 0) (𝓝 (c : ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun τ : ℝ => (1 - τ) ^ k * c) (𝓝[>] 0) (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow k).mul_const c
  have h2 : Tendsto (fun τ : ℝ => (1 + τ) ^ k * c) (𝓝[>] 0) (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hid).pow k).mul_const c
  obtain ⟨τ, ht, ht', hlow, hupp⟩ := ((show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
    ((h1.eventually (eventually_gt_nhds (show c - η / 2 < c by linarith))).and
      (h2.eventually (eventually_lt_nhds (show c < c + η / 2 by linarith)))))).exists
  obtain ⟨f, g, hf, hg, hfg⟩ := h τ ht ht'
  filter_upwards [hfg, (hf.const_mul ((1 - τ) ^ k)).eventually (eventually_gt_nhds hlow),
    (hf.const_mul ((1 + τ) ^ k)).eventually (eventually_lt_nhds hupp),
    Metric.tendsto_nhds.mp hg (η / 2) (half_pos hη)] with ε hb hl hu he
  have hle : c - η / 2 < g ε := lt_of_lt_of_le hl hb.1
  have hue : g ε < c + η / 2 := lt_of_le_of_lt hb.2 hu
  rw [dist_zero_right, ← dist_eq_norm] at he
  have hr : dist (g ε : ℂ) (c : ℂ) < η / 2 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  exact (dist_triangle (F ε) (g ε : ℂ) (c : ℂ)).trans_lt (by linarith)

end Anderson4D.Prop36
