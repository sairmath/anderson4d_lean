module

public import Anderson4D.Prop36.WickExpansion
public import Anderson4D.Prop36.CovarianceReduction

@[expose] public section

/-!
# Coupling-independent normalization of spatial integrals

A diagram has one inverse square root of the absolute logarithm per
internal Green edge. For a pair this is precisely the integer-power
normalization in the covariance reduction. A strict deficit in twice
the log exponent therefore implies a vanishing normalized term, also
for an odd number of chains.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff} {lam : ℝ}

/-- Spatial normalization by the number of Green edges. -/
def scaledSpatial (ρ : SmoothCutoff) (modes : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) (ε : ℝ) : ℂ :=
  ((Real.sqrt |Real.log ε| : ℂ)⁻¹) ^ ((∑ j, m j) - r) * diagramValue ρ ε m modes Γ

theorem normalizedDiagram_eq (hlam : 0 < lam) (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), normalizedDiagram ρ lam u Γ ε =
      (lam : ℂ) ^ ((∑ j, m j) - r) * scaledSpatial ρ u Γ ε := by
  filter_upwards [eventually_lamEps_ne_zero hlam] with ε hε
  have hn : r ≤ ∑ i, m i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  have ht : (lamEps lam ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [normalizedDiagram, ← mul_assoc, inv_pow, mul_comm ((_)⁻¹) _, ← pow_sub₀ _ ht hn,
    scaledSpatial, lamEps, Complex.ofReal_div, div_eq_mul_inv, mul_pow, mul_assoc]

theorem scaledSpatial_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u v : Z4 × Z4) (Γ : ChainDiagram (twoChains a b)) :
    scaledSpatial ρ ![u, v] Γ = scaledDiagram ρ u v Γ := by
  funext ε
  have he : ∑ i, twoChains a b i = a + b := by simp [twoChains, Fin.sum_univ_two]
  have hev := Γ.even_sum
  rw [he] at hev
  obtain ⟨n, hn⟩ := hev
  rw [scaledSpatial, scaledDiagram, he, show a + b - 2 = 2 * ((a + b) / 2 - 1) by omega,
    pow_mul, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]

/-- The same normalization argument applies to a signed sum of diagrams. -/
theorem tendsto_zero_of_log_growth {n z : ℕ} {f : ℝ → ℂ}
    (hz : 2 * z < n) {C : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f ε‖ ≤ C * |Real.log ε| ^ z) :
    Tendsto (fun ε => ((Real.sqrt |Real.log ε| : ℂ)⁻¹) ^ n * f ε)
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => (Real.sqrt |Real.log ε|)⁻¹ ^ (n - 2 * z) * C)
      (𝓝[>] 0) (𝓝 0) := by
    have ha := (Real.tendsto_sqrt_atTop.comp
      tendsto_abs_log_nhdsGT_zero_atTop).inv_tendsto_atTop
    simpa only [Function.comp_apply, Pi.inv_apply, zero_pow (by omega : n - 2 * z ≠ 0),
      zero_mul] using (ha.pow (n - 2 * z)).mul_const C
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h, eventually_abs_log_pos] with ε hε hpos
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq ?_
  have hs := (Real.sqrt_pos.2 hpos).ne'
  have he : |Real.log ε| ^ z = (Real.sqrt |Real.log ε|) ^ (2 * z) := by
    rw [pow_mul, Real.sq_sqrt (abs_nonneg _)]
  rw [inv_pow, inv_pow, pow_sub₀ _ hs hz.le, mul_inv_rev, inv_inv, he]
  ac_rfl

theorem scaledSpatial_tendsto_zero {u : Fin r → Z4 × Z4} {Γ : ChainDiagram m}
    {z : ℕ} (hz : 2 * z < (∑ i, m i) - r) {C : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖diagramValue ρ ε m u Γ‖ ≤ C * |Real.log ε| ^ z) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_of_log_growth (f := fun ε => diagramValue ρ ε m u Γ) hz h

end

end Anderson4D.Prop36
