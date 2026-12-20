module

public import Anderson4D.Prop36.Asymp.RenormFourier

@[expose] public section

/-!
# Two singular factors with separated poles

Multiplication by the squared endpoint distance cancels either singularity.
This keeps a coarse inverse-square estimate through any fixed number of
convolutions.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory

theorem dist_sq_triangle (x z : T4) :
    torusDistSq x ≤ 8 * (torusDistSq z + torusDistSq (x - z)) := by
  have h := norm_add_le (x - z) z
  rw [sub_add_cancel] at h
  apply (torusDistSq_le_four_mul_sq_norm x).trans
  nlinarith [sq_norm_le_torusDistSq z, sq_norm_le_torusDistSq (x - z),
    sq_nonneg (‖x - z‖ - ‖z‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem cancel_pole (q : T4) : torusDistSq q * invSqKer q ≤ 1 := by
  unfold invSqKer
  by_cases h : torusDistSq q = 0 <;> simp [h]

theorem two_poles (x z : T4) :
    torusDistSq x * (invSqKer z * invSqKer (x - z)) ≤
      8 * (invSqKer (x - z) + invSqKer z) := by
  refine (mul_le_mul_of_nonneg_right (dist_sq_triangle x z)
    (mul_nonneg (invSqKer_nonneg _) (invSqKer_nonneg _))).trans ?_
  calc
    _ = 8 * ((torusDistSq z * invSqKer z) * invSqKer (x - z) +
          (torusDistSq (x - z) * invSqKer (x - z)) * invSqKer z) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (invSqKer_nonneg _) (cancel_pole _))
        (mul_le_of_le_one_left (invSqKer_nonneg _) (cancel_pole _))) (by norm_num)

theorem pole_le {x : T4} (hx : x ≠ 0) {v a : ℝ}
    (h : torusDistSq x * v ≤ a) : v ≤ a * invSqKer x := by
  have hp : 0 < torusDistSq x := lt_of_le_of_ne (torusDistSq_nonneg _)
    (Ne.symm (mt (torusDistSq_eq_zero_iff _).mp hx))
  rw [invSqKer, ← div_eq_mul_inv, le_div_iff₀' hp]
  exact h

end

end Anderson4D.Prop36.Extract
