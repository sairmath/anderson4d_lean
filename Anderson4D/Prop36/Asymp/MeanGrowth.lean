module

public import Anderson4D.Prop36.Asymp.MeanKernel
public import Anderson4D.Prop36.Asymp.MeanMoments
public import Anderson4D.Prop36.Asymp.RenormFull

@[expose] public section

/-!
# Effective edges for fully contracted chains

The index counts the pairs already integrated into an edge, including all
its nested insertions. A nonempty edge saves at least one logarithm at
the final Fourier evaluation.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open SingleChain MeasureTheory Filter Topology Real Finset

/-- An edge containing p pairs. -/
def Live (F : ℝ → T4 → ℝ) (p : ℕ) : Prop :=
  ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    EdgeBounds (F ε) (B * |log ε| ^ p) (D * |log ε| ^ (p - 1))

theorem live_green : Live (fun _ => greenFn) 0 := by
  obtain ⟨B, hb, h⟩ := exists_green_edgeBounds
  exact ⟨B, 1, hb, zero_lt_one, Eventually.of_forall fun ε => by
    simpa only [Nat.zero_sub, pow_zero, mul_one] using h⟩

variable {n p : ℕ} {ρ : SmoothCutoff} {hn : 1 ≤ n}
    {κ : PartialPairing (Fin (2 * n))} {F : ℝ → T4 → ℝ}

private lemma majorant_eq {ε : ℝ} (hl : 0 < |log ε|) (S C : ℝ) (hn : 1 ≤ n) (z : T4) :
    |log ε| ^ n * primitiveKernelMajorant C 1 ε S n z =
      C ^ (2 * n) * |log ε| ^ (n - 1) * envelope S ε z := by
  have hpow : |log ε| ^ n = |log ε| ^ (n - 1) * |log ε| := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  unfold primitiveKernelMajorant envelope localPole regularizedInvCube
  field_simp

/-- A primitive block with arbitrary integrated edges has the two required moments. -/
theorem pinned_moments (hp : PrimitiveControl ρ n hn) (hk : κ ∈ primitiveFullPairings n)
    {G : Fin (2 * n - 1) → ℝ → T4 → ℝ} {e : Fin (2 * n - 1) → ℕ}
    (hg : ∀ i, Live (G i) (e i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let J := pinned ρ hn κ ε (fun i => G i ε)
      let M := A * |log ε| ^ ((∑ i, e i) + (n - 1))
      Measurable J ∧ MemEClassT4 J ∧ BlockMoment J 0 (M * ε⁻¹ ^ 2) ∧ BlockMoment J 2 M := by
  obtain ⟨S, C, hS, hC, h⟩ := hp
  obtain ⟨K, hK, hh⟩ := envelope_moments hS
  unfold Live at hg
  choose B D hB _ hG using hg
  let R := (∏ i, B i) * C ^ (2 * n)
  have hR : 0 < R := mul_pos (prod_pos fun i _ => hB i) (pow_pos hC _)
  refine ⟨K * R, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hG, h, self_mem_nhdsWithin,
    eventually_one_le_abs_log, eventually_smallScale_le zero_lt_one] with ε hg' h' he hl he'
  have hpos := zero_lt_one.trans_le hl
  have hs := fun i => (hg' i).symmetric
  have hm := measurable_pinned ρ hn κ ε _ fun i => (hg' i).measurable
  refine ⟨hm, pinned_memE ρ hn κ ε _ hs, ?_⟩
  rw [mul_assoc K]
  apply hh he he' hl (by positivity) hm
  intro x hx
  have ht (i) : 0 < B i * |log ε| ^ e i := mul_pos (hB i) (pow_pos hpos _)
  apply (pinned_le ρ hn κ hk hpos h' ht hs (fun i => (hg' i).position) hx).trans_eq
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, majorant_eq hpos S C hn, pow_add]
  unfold R
  ring

/-- Contract the block against the incoming edge, keeping one logarithmic
saving at the new Fourier coefficient. -/
theorem Live.insert (hf : Live F p) (hp : PrimitiveControl ρ n hn)
    (hk : κ ∈ primitiveFullPairings n)
    {G : Fin (2 * n - 1) → ℝ → T4 → ℝ} {e : Fin (2 * n - 1) → ℕ}
    (hg : ∀ i, Live (G i) (e i)) :
    Live (fun ε => edgeConv (renormEdge (pinned ρ hn κ ε (fun i => G i ε))) (F ε))
      (p + (∑ i, e i) + n) := by
  obtain ⟨A, ha, hj⟩ := pinned_moments hp hk hg
  obtain ⟨B, D, hb, hd, hh⟩ := hf
  obtain ⟨C, hc, h⟩ := exists_insert_bounds
  refine ⟨2 * C * A * B, 2 * A * D, by positivity, by positivity, ?_⟩
  filter_upwards [hj, hh, self_mem_nhdsWithin, eventually_one_le_abs_log,
    eventually_smallScale_le zero_lt_one] with ε hm hF he hl he'
  obtain ⟨hmeas, hsym, h0, h2⟩ := hm
  have ht := h he he' hF hmeas hsym h0 h2
  let d := (∑ i, e i) + (n - 1)
  have h₁ : C * (A * |log ε| ^ d) * (B * |log ε| ^ p) * (1 + |log ε|) ≤
      2 * C * A * B * |log ε| ^ (p + (∑ i, e i) + n) := by
    rw [show p + (∑ i, e i) + n = p + d + 1 by unfold d; omega, pow_succ, pow_add _ p d]
    apply (mul_le_mul_of_nonneg_left (show 1 + |log ε| ≤ 2 * |log ε| by linarith)
      (show 0 ≤ C * (A * |log ε| ^ d) * (B * |log ε| ^ p) by positivity)).trans_eq
    ring
  have h₂ : 2 * (A * |log ε| ^ d) * (D * |log ε| ^ (p - 1)) ≤
      2 * A * D * |log ε| ^ (p + (∑ i, e i) + n - 1) := by
    rw [show p + (∑ i, e i) + n - 1 = d + p by unfold d; omega, pow_add _ d p]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (Nat.sub_le p 1)) hd.le) (by positivity :
        0 ≤ 2 * (A * |log ε| ^ d))).trans_eq
    ring
  exact ⟨by positivity, ht.measurable, ht.symmetric, ht.integrable,
    fun x hx => (ht.position x hx).trans (mul_le_mul_of_nonneg_right h₁ (invSqKer_nonneg x)),
    fun k => (ht.frequency k).trans (mul_le_mul_of_nonneg_right h₂ (greenModeWeight_nonneg k))⟩

theorem Live.full (hf : Live F p) (a b : Z4) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖fullEdgeIntegral a b (F ε)‖ ≤ C * |log ε| ^ (p - 1) := by
  obtain ⟨_, D, _, _, h⟩ := hf
  let c : ℂ := if a + b = 0 then (((2 * π) ^ dim : ℝ) : ℂ) else 0
  refine ⟨‖c‖ * D * greenModeWeight (-b), ?_⟩
  filter_upwards [h] with ε hε
  rw [fullEdgeIntegral_eq, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hε.frequency (-b)) (norm_nonneg c)).trans_eq (by ring)

end

end Anderson4D.Prop36.Extract
