module

public import Anderson4D.Prop36.Asymp.MeanGrowth
public import Anderson4D.Prop36.LimitAssembly

@[expose] public section

/-!
# Logarithmic savings for contracted intervals on surviving chains

The contraction of a fully paired interval gives a live edge whose index
counts the removed pairs. At termination its Fourier estimate costs one
fewer logarithm if the interval was nonempty. Sum these estimates over
all edges, including the two exterior edges of each chain.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology Finset MeasureTheory

private theorem collect_live {I : Type} (s : Finset I)
    {F : I → ℝ → T4 → ℝ} {d : I → ℕ} (h : ∀ i ∈ s, Live (F i) (d i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ B : I → ℝ,
      (∀ i ∈ s, 0 ≤ B i) ∧ (∀ i ∈ s, Integrable (F i ε) paperMeasure) ∧
      (∀ i ∈ s, ∀ q, ‖edgeCoeff (F i ε) q‖ ≤ B i * greenModeWeight q) ∧
      (∏ i ∈ s, B i) = C * |Real.log ε| ^ (∑ i ∈ s, (d i - 1)) := by
  unfold Live at h
  choose! A D _ hD hb using h
  refine ⟨∏ i ∈ s, D i, prod_pos hD, ?_⟩
  filter_upwards [(eventually_all_finset s).2 hb] with ε he
  refine ⟨fun i => D i * |Real.log ε| ^ (d i - 1), fun i hi => ?_,
    fun i hi => (he i hi).integrable, fun i hi => (he i hi).frequency, ?_⟩
  · exact mul_nonneg (hD i hi).le (by positivity)
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum]

private theorem sum_saved {I : Type} (s : Finset I) (d : I → ℕ) :
    (∑ i ∈ s, (d i - 1)) ≤ (∑ i ∈ s, d i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

variable {r : ℕ} {m n : Fin r → ℕ} {ρ : SmoothCutoff}
    {Γ : ChainDiagram m} {L R : Fin r → ℝ → T4 → ℝ} {F : Slot m → ℝ → T4 → ℝ}
    {a b : Fin r → ℕ} {d : Slot m → ℕ}

/-- The Fourier exponent is strictly smaller than the total number of
removed pairs as soon as at least one edge has absorbed a pair. -/
theorem terminalExponent_saved (hp : 0 < terminalExponent Γ a b d) :
    terminalExponent Γ (fun j => a j - 1) (fun j => b j - 1) (fun i => d i - 1) <
      terminalExponent Γ a b d := by
  simp only [terminalExponent] at hp ⊢
  have ha := sum_saved univ a
  have hb := sum_saved univ b
  have hd := sum_saved Γ.greenEdges d
  omega

/-- A factorization into contracted intervals and an admissible diagram
only needs the exact slot count. The live edges supply the strict saving. -/
theorem scaledSpatial_of_live (hr : 1 ≤ r) (hm : ∀ j, 1 ≤ m j)
    (u : Fin r → Z4 × Z4) (Δ : ChainDiagram n) (ha : Γ.Admissible)
    (hL : ∀ j, Live (L j) (a j)) (hR : ∀ j, Live (R j) (b j))
    (hF : ∀ i ∈ Γ.greenEdges, Live (F i) (d i))
    (hp : 0 < terminalExponent Γ a b d)
    (hc : (∑ j, n j) = (∑ j, m j) + 2 * terminalExponent Γ a b d)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), diagramValue ρ ε n u Δ =
      terminalSpatial hm u Γ ρ ε (fun j => L j ε) (fun j => R j ε) (fun i => F i ε)) :
    Tendsto (scaledSpatial ρ u Δ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, h₁⟩ := collect_live univ (fun j _ => hL j)
  obtain ⟨B, hB, h₂⟩ := collect_live univ (fun j _ => hR j)
  obtain ⟨D, hD, h₃⟩ := collect_live _ hF
  obtain ⟨K, _, hk⟩ := exists_norm_diagramValue_le ρ hm u Γ ha
  let e := terminalExponent Γ (fun j => a j - 1) (fun j => b j - 1) (fun i => d i - 1)
  let z := zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt
  have hsave : e < terminalExponent Γ a b d := terminalExponent_saved hp
  have hz : 2 * z ≤ (∑ j, m j) - r := Γ.log_exponent_le hr hm
  have hmr : r ≤ ∑ j, m j := by simpa using sum_le_sum (s := univ) (fun j _ => hm j)
  apply scaledSpatial_tendsto_zero (C := A * B * D * K) (z := e + z) (by omega)
  filter_upwards [heq, h₁, h₂, h₃, self_mem_nhdsWithin,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε hl hr' hf he he'
  obtain ⟨X, hX, hiX, hfX, hx⟩ := hl
  obtain ⟨Y, hY, hiY, hfY, hy⟩ := hr'
  obtain ⟨Z, hZ, hiZ, hfZ, hz'⟩ := hf
  rw [hε]
  apply (norm_terminalSpatial_le hm u ρ he ha
    (fun j => hX j (mem_univ _)) (fun j => hY j (mem_univ _))
    (fun j => hiX j (mem_univ _)) (fun j => hiY j (mem_univ _))
    (fun j => hfX j (mem_univ _) _) (fun j => hfY j (mem_univ _) _) hiZ hZ hfZ).trans
  rw [hx, hy, hz']
  refine (mul_le_mul_of_nonneg_left (hk ε he he') (by positivity)).trans_eq ?_
  unfold e z terminalExponent
  rw [pow_add, pow_add, pow_add]
  ring

end

end Anderson4D.Prop36.Extract
