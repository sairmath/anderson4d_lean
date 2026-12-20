module

public import Anderson4D.Prop36.Asymp.TorusShell
public import Anderson4D.Prop36.PowerCountingTwoKind

@[expose] public section

/-!
# The number of available dyadic levels

The exact cutoff index differs from L / log 2 by a bounded amount, where
L = |log ε|. Removing a fixed number of levels to allow for separation
does not change the simplex constant in the ordered-label count.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Real Filter Topology

lemma log_scale (k : ℕ) : log (scale k) = log π - k * log 2 := by
  rw [scale, log_mul pi_pos.ne' (by positivity), log_pow, one_div, log_inv, mul_neg, sub_eq_add_neg]

theorem etaCut_log_bounds {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hπ : A * ε ≤ π) :
    |log ε| + (log π - log A - log 2) < (etaCut A ε : ℝ) * log 2 ∧
    (etaCut A ε : ℝ) * log 2 ≤ |log ε| + (log π - log A) := by
  have hp := mul_pos hA hε
  have hl := log_lt_log (scale_pos _) (scale_exactLabel_succ_lt hp)
  have hu := log_le_log hp (le_scale_exactLabel hp hπ)
  rw [log_scale, log_mul hA.ne' hε.ne'] at hl hu
  rw [etaCut, abs_of_nonpos (log_nonpos hε.le hε1)]
  push_cast at hl
  constructor <;> linarith

theorem tendsto_etaCut_ratio {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ε => (etaCut A ε : ℝ) / |log ε|) (𝓝[>] 0) (𝓝 (1 / log 2)) := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have he (C : ℝ) : Tendsto (fun ε => (1 + C / |log ε|) / log 2)
      (𝓝[>] 0) (𝓝 (1 / log 2)) := by
    simpa only [add_zero] using
      ((tendsto_const_div_abs_log_nhdsGT_zero C).const_add 1).div_const (log 2)
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 + (log π - log A - log 2) / |log ε|) / log 2 ≤ (etaCut A ε : ℝ) / |log ε| ∧
      (etaCut A ε : ℝ) / |log ε| ≤ (1 + (log π - log A) / |log ε|) / log 2 := by
    filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
      eventually_smallScale_le (div_pos pi_pos hA), eventually_abs_log_pos] with ε hε hε1 hc hL
    obtain ⟨hl, hu⟩ := etaCut_log_bounds hA hε hε1 ((le_div_iff₀' hA).mp hc)
    rw [div_le_iff₀ h2, le_div_iff₀ h2, div_mul_eq_mul_div, one_add_div hL.ne',
      one_add_div hL.ne', div_le_div_iff_of_pos_right hL, div_le_div_iff_of_pos_right hL]
    exact ⟨hl.le, hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (he _) (he _) (hs.mono fun _ h => h.1)
    (hs.mono fun _ h => h.2)

/-- Shifting either end of the label range by O(1) preserves its normalized size. -/
theorem tendsto_level_ratio {A : ℝ} (hA : 0 < A) {f : ℝ → ℕ} (C : ℕ)
    (h : ∀ ε, f ε ≤ etaCut A ε + C ∧ etaCut A ε ≤ f ε + C) :
    Tendsto (fun ε => (f ε : ℝ) / |log ε|) (𝓝[>] 0) (𝓝 (1 / log 2)) := by
  have ht := tendsto_etaCut_ratio hA
  have hc := tendsto_const_div_abs_log_nhdsGT_zero C
  have hl := ht.sub hc
  have hu := ht.add hc
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards with ε
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast (h ε).2))
      (abs_nonneg _)
  · filter_upwards with ε
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (h ε).1) (abs_nonneg _)

theorem tendsto_choose_levels {A : ℝ} (hA : 0 < A) (s C : ℕ) :
    Tendsto (fun ε => ((etaCut A ε - C).choose s : ℝ) / |log ε| ^ s)
      (𝓝[>] 0) (𝓝 ((1 / log 2) ^ s / s.factorial)) := by
  let n := fun ε => etaCut A ε - C
  have hl := ((tendsto_level_ratio hA (f := fun ε => n ε + 1 - s) (C + s + 1)
    (by intro ε; unfold n; omega)).pow s).div_const (s.factorial : ℝ)
  have hu := ((tendsto_level_ratio hA (f := n) C
    (by intro ε; unfold n; omega)).pow s).div_const (s.factorial : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards with ε
    rw [div_pow, div_right_comm]
    exact div_le_div_of_nonneg_right (Nat.pow_le_choose s (n ε)) (by positivity)
  · filter_upwards with ε
    rw [div_pow, div_right_comm]
    exact div_le_div_of_nonneg_right (Nat.choose_le_pow_div s (n ε)) (by positivity)

end Anderson4D.Prop36
