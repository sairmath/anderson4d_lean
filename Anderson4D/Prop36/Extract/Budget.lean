module

public import Anderson4D.Prop36.Extract.Nested

@[expose] public section

/-!
# Fourier bounds on live edges

Each primitive insertion with q pairs adds at most q-1 powers of the
absolute logarithm. The estimate can be iterated at the same edge.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram

/-- Fourier estimate with the Green decay and a power of the logarithm. -/
def EdgeBound (H : ℝ → T4 → ℂ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (H ε) paperMeasure ∧
    ∀ k, ‖symbol (H ε) k‖ ≤ C * |Real.log ε| ^ d * resolvent k

theorem green_edge : EdgeBound (fun _ z => greenFn z) 0 := by
  refine ⟨1, zero_le_one, Eventually.of_forall fun ε => ⟨integrable_greenFn_paper.ofReal, ?_⟩⟩
  intro k
  have hs : symbol (fun z => greenFn z) k = translatedGreenMode k 0 := by
    simp [symbol, translatedGreenMode]
  rw [hs, mode_eq, norm_mul, norm_charT4, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (resolvent_nonneg k), pow_zero, one_mul, one_mul, one_mul]

theorem mass_pos : 0 < paperMeasure.real Set.univ := by
  rw [measureReal_def, paperMeasure_eq_volume]
  exact ENNReal.toReal_pos volume_univ_T4_ne_zero volume_univ_T4_ne_top

variable {n d : ℕ} {H : ℝ → T4 → ℂ} (Γ : Block (n + 1)) (ρ : SmoothCutoff)

/-- F3. An arbitrary already integrated incoming edge can be used again. -/
theorem EdgeBound.insert_nested (hH : EdgeBound H d)
    (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n + 1)
    (G : ℝ → ↥Γ.greenEdges → T4 → ℂ) (A : ℝ) (e : ↥Γ.greenEdges → ℕ)
    (hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ s, Integrable (G ε s) paperMeasure) ∧
      (∀ s z, G ε s (-z) = G ε s z) ∧
      (∀ s z, z ≠ 0 → ‖G ε s z‖ ≤ A * |Real.log ε| ^ e s * ‖z‖⁻¹ ^ 2))
    (i j : Fin (n + 1)) :
    EdgeBound (fun ε => insertBlock (H ε) (blockWeight Γ ρ ε (G ε)) (pos i) (pos j))
      (d + ((n + 1) / 2 - 1 + ∑ s, e s)) := by
  obtain ⟨B, hb, hh⟩ := hH
  obtain ⟨C, hc⟩ := nested_multiplier_bound Γ ρ hp hn A e
  have hv := mass_pos
  refine ⟨B * |C| / paperMeasure.real Set.univ, by positivity, ?_⟩
  filter_upwards [hh, hG, hc, self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one]
    with ε hH' hg hC he he'
  have hP := blockWeight_integrable Γ ρ he he' (G ε) hg.1
  have ht := blockWeight_translate Γ ρ ε (G ε)
  refine ⟨insertBlock_integrable hH'.1 hP ht _ _, fun k => ?_⟩
  have hsym := congrArg norm (symbol_insertBlock hH'.1 hP ht (pos i) (pos j) k)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at hsym
  apply le_of_mul_le_mul_left _ hv
  rw [hsym]
  have hmul := hC (G ε) hg.2.1 hg.2.2 j i k
  refine (mul_le_mul (hH'.2 k)
    (hmul.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (norm_nonneg _) (mul_nonneg (by positivity) (resolvent_nonneg k))).trans_eq ?_
  rw [pow_add _ d]
  field_simp

theorem EdgeBound.insert (hH : EdgeBound H d)
    (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n + 1)
    (G : ℝ → ↥Γ.greenEdges → T4 → ℂ) (A : ℝ)
    (hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ s, Integrable (G ε s) paperMeasure) ∧
      (∀ s z, G ε s (-z) = G ε s z) ∧
      (∀ s z, z ≠ 0 → ‖G ε s z‖ ≤ A * ‖z‖⁻¹ ^ 2))
    (i j : Fin (n + 1)) :
    EdgeBound (fun ε => insertBlock (H ε) (blockWeight Γ ρ ε (G ε)) (pos i) (pos j))
      (d + ((n + 1) / 2 - 1)) := by
  simpa only [Finset.sum_const_zero, add_zero] using
    hH.insert_nested Γ ρ hp hn G A (fun _ => 0) (by simpa only [pow_zero, mul_one]) i j

/-- In particular no physical estimates on H are needed for consecutive
primitive blocks with unmodified internal edges. -/
theorem EdgeBound.insert_green (hH : EdgeBound H d)
    (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n + 1) (i j : Fin (n + 1)) :
    EdgeBound (fun ε => insertBlock (H ε) (blockWeight Γ ρ ε (fun _ z => greenFn z))
      (pos i) (pos j)) (d + ((n + 1) / 2 - 1)) := by
  obtain ⟨A, ha, hG⟩ := greenFn_le
  refine hH.insert Γ ρ hp hn (fun _ _ z => greenFn z) A
    (Eventually.of_forall fun _ => ⟨fun _ => integrable_greenFn_paper.ofReal,
      fun _ z => congrArg Complex.ofReal (greenFn_memE.neg_invariant z), ?_⟩) i j
  intro _ z hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (greenFn_nonneg z),
    inv_pow, ← div_eq_mul_inv]
  exact (hG z (mt (torusDistSq_eq_zero_iff z).mp hz)).trans
    (div_le_div_of_nonneg_left ha.le (by positivity) (sq_norm_le_torusDistSq z))

end

end Anderson4D.Prop36.Extract
