module

public import Anderson4D.Prop36.Asymp.RenormGrowth
public import Anderson4D.Prop36.Asymp.RenormSpatial
public import Anderson4D.Prop36.DiagramScaling

@[expose] public section

/-!
# The log deficit after passing to a terminal diagram

When the removed slots outnumber twice the sum of the surviving Fourier
exponents, the original normalized diagram tends to zero. No uniformity
in the order, the diagram or the external modes is required.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset Filter Topology Real

private lemma collect_frequency {I : Type} (s : Finset I) {F : I → ℝ → T4 → ℝ} {d : I → ℕ}
    (h : ∀ i ∈ s, FrequencyGrowth (F i) (d i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ B : I → ℝ,
      (∀ i ∈ s, 0 ≤ B i) ∧ (∀ i ∈ s, Integrable (F i ε) paperMeasure) ∧
      (∀ i ∈ s, ∀ q, ‖edgeCoeff (F i ε) q‖ ≤ B i * greenModeWeight q) ∧
      (∏ i ∈ s, B i) = C * (1 + |log ε|) ^ (∑ i ∈ s, d i) := by
  unfold FrequencyGrowth at h
  choose! D hD hb using h
  refine ⟨∏ i ∈ s, D i, prod_pos hD, ?_⟩
  intro ε he he'
  refine ⟨fun i => D i * (1 + |log ε|) ^ d i, fun i hi => ?_,
    fun i hi => (hb i hi he he').1, fun i hi => (hb i hi he he').2, ?_⟩
  · exact mul_nonneg (hD i hi).le (by positivity)
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum]

variable {r : ℕ} {m n : Fin r → ℕ} (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4)
  {Γ : ChainDiagram m} {ρ : SmoothCutoff}
  {L R : Fin r → ℝ → T4 → ℝ} {F : Slot m → ℝ → T4 → ℝ}
  {a b : Fin r → ℕ} {d : Slot m → ℕ}

/-- Total log cost on the surviving diagram, including both external ends. -/
def terminalExponent (Γ : ChainDiagram m) (a b : Fin r → ℕ) (d : Slot m → ℕ) :=
  (∑ j, a j) + (∑ j, b j) + ∑ i ∈ Γ.greenEdges, d i

theorem exists_norm_terminalSpatial_le (ρ : SmoothCutoff) (ha : Γ.Admissible)
    (hL : ∀ j, FrequencyGrowth (L j) (a j)) (hR : ∀ j, FrequencyGrowth (R j) (b j))
    (hF : ∀ i ∈ Γ.greenEdges, FrequencyGrowth (F i) (d i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖terminalSpatial hm u Γ ρ ε (fun j => L j ε) (fun j => R j ε) (fun i => F i ε)‖ ≤
      C * |log ε| ^ (terminalExponent Γ a b d + zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt) := by
  obtain ⟨A, hA, h₁⟩ := collect_frequency univ (fun j _ => hL j)
  obtain ⟨B, hB, h₂⟩ := collect_frequency univ (fun j _ => hR j)
  obtain ⟨D, hD, h₃⟩ := collect_frequency _ hF
  obtain ⟨K, hK, hk⟩ := exists_norm_diagramValue_le ρ hm u Γ ha
  let e := terminalExponent Γ a b d
  let z := zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt
  refine ⟨A * B * D * 2 ^ e * K, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_one_le_abs_log,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε he hl he'
  have hp : 0 < ε := he
  have hu : ε ≤ 1 := by linarith
  obtain ⟨X, hX, hiX, hfX, hx⟩ := h₁ hp hu
  obtain ⟨Y, hY, hiY, hfY, hy⟩ := h₂ hp hu
  obtain ⟨Z, hZ, hiZ, hfZ, hz⟩ := h₃ hp hu
  apply (norm_terminalSpatial_le hm u ρ hp ha
    (fun j => hX j (mem_univ _)) (fun j => hY j (mem_univ _))
    (fun j => hiX j (mem_univ _)) (fun j => hiY j (mem_univ _))
    (fun j => hfX j (mem_univ _) _) (fun j => hfY j (mem_univ _) _) hiZ hZ hfZ).trans
  rw [hx, hy, hz]
  have heq : A * (1 + |log ε|) ^ (∑ j, a j) * (B * (1 + |log ε|) ^ (∑ j, b j)) *
      (D * (1 + |log ε|) ^ (∑ i ∈ Γ.greenEdges, d i)) = A * B * D * (1 + |log ε|) ^ e := by
    unfold e terminalExponent
    rw [pow_add, pow_add]
    ring
  rw [heq]
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |log ε|)
    (show 1 + |log ε| ≤ 2 * |log ε| by linarith) e
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A * B * D))
    (hk ε hp he') (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_pow, pow_add |log ε|]
  ring

/-- After collapsing the extracted blocks, the log cost is at most the
number of removed pairs minus one. This suffices even on two chains. -/
theorem scaledSpatial_of_terminal (hr : 1 ≤ r) (ha : Γ.Admissible)
    (hL : ∀ j, FrequencyGrowth (L j) (a j)) (hR : ∀ j, FrequencyGrowth (R j) (b j))
    (hF : ∀ i ∈ Γ.greenEdges, FrequencyGrowth (F i) (d i))
    (hd : (∑ i, m i) + 2 * terminalExponent Γ a b d < ∑ i, n i)
    {Δ : ChainDiagram n}
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), diagramValue ρ ε n u Δ =
      terminalSpatial hm u Γ ρ ε (fun j => L j ε) (fun j => R j ε) (fun i => F i ε)) :
    Tendsto (scaledSpatial ρ u Δ) (𝓝[>] 0) (𝓝 0) := by
  have hg := Γ.card_greenEdges hm
  have he : ∃ e, Γ.edgeKind e = true := by
    have := Γ.two_mul_card_etaReps
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < Γ.etaReps.card)
    exact ⟨.inr ⟨s, hs⟩, rfl⟩
  have hz := two_mul_zmax₂_le he Γ.edgeSrc Γ.edgeTgt
  rw [Γ.green_edge_count] at hz
  obtain ⟨C, _, hc⟩ := exists_norm_terminalSpatial_le hm u ρ ha hL hR hF
  apply scaledSpatial_tendsto_zero (C := C)
    (z := terminalExponent Γ a b d + zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt) (by omega)
  filter_upwards [heq, hc] with ε he' hb
  rw [he']
  exact hb

end

end Anderson4D.Prop36
