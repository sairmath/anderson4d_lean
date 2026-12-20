module

public import Anderson4D.Prop36.Extract.UnitKernel
public import Anderson4D.Prop36.Extract.Limits

@[expose] public section

/-!
# A single primitive estimate suffices for the physical bound

All kernel inputs in the estimate are real, measurable, invariant
under signed permutations and bounded by the inverse square everywhere.
The free logarithmic factors are restored only after contraction.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset

def PrimitiveStep (ρ : SmoothCutoff) : Prop :=
  ∀ {n : ℕ} (Γ : Block (n + 1)), IsPrimitive (Γ.internal 0) → 2 ≤ n + 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ (h : T4 → ℝ) (g : ↥Γ.greenEdges → T4 → ℝ), UnitKernel h → (∀ s, UnitKernel (g s)) →
      ∀ x : T4, x ≠ 0 →
        |realContract ρ ε Γ h g x| ≤ C * |Real.log ε| ^ ((n + 1) / 2) * invSqKer x

variable {ρ : SmoothCutoff}

theorem physical_of_primitiveStep (hstep : PrimitiveStep ρ) : Physical ρ := by
  intro d H h
  induction h with
  | green => exact free_spatial
  | @insert n d Γ hp hn H G e hh hg ih ig =>
    obtain ⟨C, hC, h⟩ := hstep Γ hp hn
    obtain ⟨A, hA, ha⟩ := hh.unit ih
    choose B hB hb using fun s => (hg s).unit (ig s)
    have hbp : 0 < ∏ s, B s := prod_pos fun _ _ => hB _
    refine ⟨A * (∏ s, B s) * C, ?_⟩
    filter_upwards [ha, eventually_all.mpr hb, h, eventually_abs_log_pos] with ε hh' hg' hc hl
    obtain ⟨f, hf, he⟩ := hh'
    choose g hgn hge using hg'
    intro x hx
    have heq := contract_cast_off (ρ := ρ) (H := H) (G := G)
      (h := fun z => A * |Real.log ε| ^ d * f z)
      (g := fun s z => B s * |Real.log ε| ^ e s * g s z) Γ ε he hge x
    rw [heq, realContract_scale, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      prod_mul_distrib, prod_pow_eq_pow_sum, abs_of_pos (by positivity)]
    have hi : invSqKer x ≤ ‖x‖⁻¹ ^ 2 := by
      rw [invSqKer, inv_pow]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
        (sq_norm_le_torusDistSq x)
    have hb' := (hc f g hf hgn x hx).trans (mul_le_mul_of_nonneg_left hi (by positivity))
    refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq ?_
    rw [pow_add, pow_add]
    ring

theorem prop36CorrectedFamily_of_primitiveStep (M : NoiseModel) (h : PrimitiveStep ρ) :
    Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_physical M (physical_of_primitiveStep h)

end

end Anderson4D.Prop36.Extract
