module

public import Anderson4D.Prop36.Extract.Path

@[expose] public section

/-!
# Insertion with logarithmic losses on the internal edges

An inner block can cost its full number of pairs in the pointwise
estimate. Normalizing each internal edge separately still leaves the
logarithmic saving from the outer primitive block.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology MeasureTheory ChainDiagram Finset

section

variable {I : Type} [Fintype I] {P : (I → T4) → ℂ} {H : T4 → ℂ}

theorem insertBlock_at (ht : ∀ w z, P (w + fun _ => z) = P w)
    (i j : I) (x y : T4) :
    (∫ w, H (x - w i) * defect P i j y w) = insertBlock H P i j (x - y) := by
  rw [← integral_add_right_eq_self (fun w => H (x - w i) * defect P i j y w)
    (fun _ => y)]
  simp only [insertBlock, defect_translate ht, Pi.add_apply,
    show ∀ z : T4, x - (z + y) = x - y - z by intro z; abel]

attribute [local instance] volume_neg

theorem insertBlock_even (hH : ∀ x, H (-x) = H x) (he : ∀ w, P (-w) = P w)
    (i j : I) (x : T4) : insertBlock H P i j (-x) = insertBlock H P i j x := by
  have hn : (volume : Measure (I → T4)).IsNegInvariant := by
    constructor
    unfold Measure.neg
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : I => (volume : Measure T4))
      (fun _ : I => (volume : Measure T4))
      (f := fun _ x => -x) fun _ => Measure.measurePreserving_neg _).map_eq
  rw [insertBlock, ← integral_neg_eq_self (fun w => H (-x - w i) * defect P i j 0 w)]
  simp only [insertBlock, defect, he, Pi.neg_apply, zero_sub, neg_neg,
    greenFn_memE.neg_invariant, show ∀ z : T4, -x - -z = -(x - z) by intro z; abel, hH]

end

variable {n : ℕ} (Γ : Block (n + 1)) (ρ : SmoothCutoff)

private theorem normalize_block (ε : ℝ) (hl : 0 < |Real.log ε|)
    (G : ↥Γ.greenEdges → T4 → ℂ) (e : ↥Γ.greenEdges → ℕ) (w) :
    blockWeight Γ ρ ε G w = ((|Real.log ε| ^ (∑ s, e s) : ℝ) : ℂ) *
      blockWeight Γ ρ ε (fun s z => ((|Real.log ε| ^ e s : ℝ) : ℂ)⁻¹ * G s z) w := by
  have h : ((|Real.log ε| ^ (∑ s, e s) : ℝ) : ℂ) ≠ 0 := by positivity
  rw [blockWeight, blockWeight, prod_mul_distrib, prod_inv_distrib,
    ← Complex.ofReal_prod, prod_pow_eq_pow_sum, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul]

theorem nested_multiplier_bound (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n + 1)
    (A : ℝ) (e : ↥Γ.greenEdges → ℕ) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (G : ↥Γ.greenEdges → T4 → ℂ),
      (∀ s z, G s (-z) = G s z) →
      (∀ s z, z ≠ 0 → ‖G s z‖ ≤ A * |Real.log ε| ^ e s * ‖z‖⁻¹ ^ 2) →
      ∀ (i j : Fin (n + 1)) (k : Z4),
        ‖blockMultiplier (blockWeight Γ ρ ε G) (pos i) (pos j) k‖ ≤
          C * |Real.log ε| ^ ((n + 1) / 2 - 1 + ∑ s, e s) := by
  obtain ⟨C, hC⟩ := primitive_multiplier_bound Γ ρ hp hn A
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_abs_log_pos] with ε hc hl
  intro G he hG i j k
  let F := fun s z => ((|Real.log ε| ^ e s : ℝ) : ℂ)⁻¹ * G s z
  have hF (s z) (hz : z ≠ 0) : ‖F s z‖ ≤ A * ‖z‖⁻¹ ^ 2 := by
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hl _), inv_mul_le_iff₀ (pow_pos hl _)]
    exact (hG s z hz).trans_eq (by ring)
  have h := hc F (by intro s z; simp only [F, he]) hF i j k
  let c : ℂ := ((|Real.log ε| ^ (∑ s, e s) : ℝ) : ℂ)
  have hmul : blockMultiplier (blockWeight Γ ρ ε G) (pos i) (pos j) k =
      c * blockMultiplier (blockWeight Γ ρ ε F) (pos i) (pos j) k := by
    rw [blockMultiplier, blockMultiplier, mul_left_comm c]
    apply congrArg (fun t : ℂ => (resolvent k : ℂ) * t)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [normalize_block Γ ρ ε hl G e, mul_assoc]
  rw [hmul, norm_mul, show ‖c‖ = |Real.log ε| ^ (∑ s, e s) by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hl _)],
    pow_add, ← mul_assoc, mul_comm _ (|Real.log ε| ^ (∑ s, e s))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end

end Anderson4D.Prop36.Extract
