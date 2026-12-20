module

public import Anderson4D.Prop36.Asymp.BubbleShell

@[expose] public section

/-!
# Uniform comparison with a nearby pole

Two displacements need only have close radii. This also handles edges
whose orientation is opposite to that chosen for the merge.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Real

private lemma pole_comparison {z w : T4} {δ : ℝ} (hr : 0 < radius z)
    (hd : |radius z - radius w| ≤ δ * radius z) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2) :
    0 < radius w ∧ pole w ≤ 4 * pole z ∧ |pole w - pole z| ≤ 12 * δ * pole z := by
  have hlo : radius z / 2 ≤ radius w := by nlinarith [(abs_le.mp hd).2]
  have hhi : radius w ≤ 2 * radius z := by nlinarith [(abs_le.mp hd).1]
  have hw := (half_pos hr).trans_le hlo
  have he : pole w = (radius z ^ 2 / radius w ^ 2) * pole z := by
    rw [pole_eq_inv_sq, pole_eq_inv_sq]
    field_simp
  have hle : radius z ^ 2 / radius w ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (half_pos hr).le hlo 2]
  refine ⟨hw, ?_, ?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_right hle (pole_nonneg _)
  · rw [he, ← sub_one_mul, abs_mul, abs_of_nonneg (pole_nonneg z)]
    apply mul_le_mul_of_nonneg_right _ (pole_nonneg _)
    rw [div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < radius w ^ 2),
      show radius z ^ 2 - radius w ^ 2 = (radius z - radius w) * (radius z + radius w)
        by ring, abs_mul, abs_of_pos (by positivity : 0 < radius z + radius w),
      div_le_iff₀ (by positivity)]
    calc
      |radius z - radius w| * (radius z + radius w) ≤ δ * radius z * (3 * radius z) :=
        mul_le_mul hd (by linarith) (by positivity) (by positivity)
      _ = 12 * δ * (radius z / 2) ^ 2 := by ring
      _ ≤ 12 * δ * radius w ^ 2 := by gcongr

theorem exists_green_comparison {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ z w : T4, 0 < radius z → radius z ≤ δ →
      |radius z - radius w| ≤ δ * radius z →
        (1 - τ) * pole z ≤ greenFn w ∧ greenFn w ≤ (1 + τ) * pole z := by
  let C := 4 * π ^ 2 * greenLocalImprovedBound
  have hC : 0 < C := by unfold C; have := greenLocalImprovedBound_pos; positivity
  let δ := min (1 / 8) (τ / (8 * C + 12))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1 / 8 := min_le_left _ _
  have hτ' : (8 * C + 12) * δ ≤ τ := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨δ, hδ, hs, fun z w hz hr hd => ?_⟩
  obtain ⟨hw, hle, hdiff⟩ := pole_comparison hz hd hδ.le (by linarith)
  have hn : w ≠ 0 := by
    rintro rfl
    simp [radius, (torusDistSq_eq_zero_iff 0).mpr rfl] at hw
  have hu : radius w ≤ 2 * δ := by nlinarith [(abs_le.mp hd).1]
  have h : |greenFn w - pole z| ≤ τ * pole z := calc
    _ ≤ |greenFn w - pole w| + |pole w - pole z| := abs_sub_le _ _ _
    _ ≤ C * (2 * δ) * (4 * pole z) + 12 * δ * pole z :=
      add_le_add ((abs_greenFn_sub_pole_relative hn).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hu hC.le) hle (pole_nonneg _) (by positivity))) hdiff
    _ = (8 * C + 12) * δ * pole z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hτ' (pole_nonneg _)
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

end Anderson4D.Prop36
