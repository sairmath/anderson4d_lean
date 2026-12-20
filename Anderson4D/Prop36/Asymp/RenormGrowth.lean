module

public import Anderson4D.Prop36.Asymp.RenormInsert

@[expose] public section

/-!
# Logarithmic powers under nesting and successive insertions

Position estimates control the interior of the next block. Fourier
estimates apply at termination. A surrounding pair uses the position
exponent, while an insertion into a live edge adds no extra Fourier log.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

/-- Uniform bounds for a family of block kernels before the outgoing difference. -/
def BlockGrowth (J : ℝ → T4 → ℝ) (n : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    Measurable (J ε) ∧ MemEClassT4 (J ε) ∧
    BlockMoment (J ε) 0 (A * (1 + |log ε|) ^ n * ε⁻¹ ^ 2) ∧
    BlockMoment (J ε) 2 (A * (1 + |log ε|) ^ n)

/-- The two exponents are respectively for position and Fourier space. -/
def EdgeGrowth (F : ℝ → T4 → ℝ) (p d : ℕ) : Prop :=
  ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    EdgeBounds (F ε) (B * (1 + |log ε|) ^ p) (D * (1 + |log ε|) ^ d)

/-- Only the Fourier bound is needed on the surviving chains. -/
def FrequencyGrowth (F : ℝ → T4 → ℝ) (d : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    Integrable (F ε) paperMeasure ∧
    ∀ q, ‖edgeCoeff (F ε) q‖ ≤ D * (1 + |log ε|) ^ d * greenModeWeight q

variable {F J : ℝ → T4 → ℝ} {p d n : ℕ}

theorem EdgeGrowth.frequency (h : EdgeGrowth F p d) : FrequencyGrowth F d := by
  obtain ⟨_, D, _, hD, ht⟩ := h
  exact ⟨D, hD, fun he he' => ⟨(ht he he').integrable, (ht he he').frequency⟩⟩

theorem edgeGrowth_green : EdgeGrowth (fun _ => greenFn) 0 0 := by
  obtain ⟨B, hB, hb⟩ := exists_green_edgeBounds
  refine ⟨B, 1, hB, zero_lt_one, ?_⟩
  intro ε _ _
  simpa only [pow_zero, mul_one] using hb

theorem EdgeGrowth.insert (h : EdgeGrowth F p d) (hj : BlockGrowth J n) :
    EdgeGrowth (fun ε => edgeConv (renormEdge (J ε)) (F ε)) (p + n + 1) (d + n) := by
  obtain ⟨B, D, hB, hD, hb⟩ := h
  obtain ⟨A, hA, ha⟩ := hj
  obtain ⟨C, hC, hc⟩ := exists_insert_bounds
  refine ⟨C * A * B, 2 * A * D, by positivity, by positivity, ?_⟩
  intro ε he he'
  obtain ⟨hm, hs, h0, h2⟩ := ha he he'
  have ht := hc he he' (hb he he') hm hs h0 h2
  rw [pow_succ, pow_add, pow_add]
  convert ht using 1 <;> ring

/-- An outer covariance converts the full position bound back to two moments. -/
theorem EdgeGrowth.enclose (h : EdgeGrowth F p d) (ρ : SmoothCutoff) :
    BlockGrowth (fun ε x => F ε x * ρ.etaEpsT4 ε x) p := by
  obtain ⟨B, _, hB, _, hb⟩ := h
  obtain ⟨A, hA, ha⟩ := exists_local_block_moments ρ hB
  refine ⟨A, hA, ?_⟩
  intro ε he he'
  let c := (1 + |log ε|) ^ p
  have hc : 0 < c := by unfold c; positivity
  let K := fun x => F ε x * ρ.etaEpsT4 ε x
  have hf := hb he he'
  have hm : Measurable K := hf.measurable.mul (ρ.measurable_etaEpsT4 ε)
  refine ⟨hm, hf.symmetric.mul (ρ.etaEpsT4_memE ε), ?_⟩
  have hi : Measurable (fun x => c⁻¹ * K x) := measurable_const.mul hm
  have hpt (x : T4) (hx : x ≠ 0) :
      |c⁻¹ * K x| ≤ B * invSqKer x * ρ.etaEpsT4 ε x := by
    have hη := ρ.etaEpsT4_nonneg ε x
    unfold K
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), abs_mul, abs_of_nonneg hη, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hη
    rw [inv_mul_le_iff₀ hc]
    exact (hf.position x hx).trans_eq (by unfold c; ring)
  obtain ⟨h0, h2⟩ := ha he he' hi hpt
  have eq : (fun x => c * (c⁻¹ * K x)) = K := funext fun _ => mul_inv_cancel_left₀ hc.ne' _
  have hz := h0.const_mul hc.le
  have ht := h2.const_mul hc.le
  rw [eq, ← mul_assoc, mul_comm c A] at hz
  rw [eq, mul_comm c A] at ht
  exact ⟨hz, ht⟩

theorem blockGrowth_pair (ρ : SmoothCutoff) : BlockGrowth (pairBlock ρ) 0 :=
  edgeGrowth_green.enclose ρ

theorem blockGrowth_crossing (ρ : SmoothCutoff) : BlockGrowth (crossingBlock ρ) 1 := by
  obtain ⟨A, hA, ha⟩ := exists_crossingBlock_moments ρ
  refine ⟨A, hA, ?_⟩
  intro ε he he'
  obtain ⟨h0, h2⟩ := ha he he'
  rw [pow_one]
  exact ⟨measurable_crossingBlock ρ ε, crossingBlock_memE ρ ε,
    h0.mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)), h2⟩

theorem BlockGrowth.enclosingPair (h : BlockGrowth J n) (ρ : SmoothCutoff) :
    BlockGrowth (fun ε => Prop36.enclosingPair ρ ε (J ε)) (n + 1) := by
  have ht := (edgeGrowth_green.insert h).enclose ρ
  rw [zero_add] at ht
  exact ht

end

end Anderson4D.Prop36
