module

public import Anderson4D.Prop36.Wick.PairBound

@[expose] public section

/-!
# Using the geometric second moment in Wick factorization

The existing second-moment estimate (3.24) at coupling one bounds the
whole normalized two-chain sum. Remove the bounded admissible sector
and the vanishing disconnected sector. Only the one-chain and higher
connected extraction sums then require decay estimates for C5.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology MeasureTheory Finset ChainDiagram

variable {ρ : SmoothCutoff} {M : NoiseModel} {K P : ℝ}

/-- Specialization of MainSecondMomentInput to the unit coupling. -/
def UnitSecondMoment (M : NoiseModel) (ρ : SmoothCutoff) (K P : ℝ) : Prop :=
  ∀ (s : ℕ) (modes : Fin s → Z4 × Z4), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ j : Fin s, ∀ n : ℕ, 1 ≤ n → n ≤ truncOrder ε →
      MemLp (pmCoeff M ρ 1 ε n (modes j).1 (modes j).2) 2 (volume : Measure M.Ω) ∧
      (∫ ω, ‖pmCoeff M ρ 1 ε n (modes j).1 (modes j).2 ω‖ ^ 2) ≤
        (‖(lamEps 1 ε : ℂ)‖ * K * (P * 1) ^ (n - 1)) ^ 2

/-- The decay input away from pairs. -/
def NonpairLimits (ρ : SmoothCutoff) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → k ≠ 2 → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
    ∀ u, Tendsto (connectedExtractionSum ρ n u) (𝓝[>] 0) (𝓝 0)

variable {m : Fin 2 → ℕ}

private theorem norm_pair_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ ω, f ω * g ω ∂μ‖ ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have h₁ : Integrable (fun ω => ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have h₂ : Integrable (fun ω => ‖g ω‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  rw [← integral_add h₁ h₂]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (h₁.add h₂) ?_)
  filter_upwards with ω
  simp only [norm_mul]
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), sq_nonneg ‖f ω‖, sq_nonneg ‖g ω‖]

theorem UnitSecondMoment.pair_bounded (h : UnitSecondMoment M ρ K P)
    (hm : ∀ i, 1 ≤ m i) (u : Fin 2 → Z4 × Z4) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε => ‖∑ Γ : ChainDiagram m, scaledSpatial ρ u Γ ε‖) := by
  let B := fun i => K * (P * 1) ^ (m i - 1)
  apply isBoundedUnder_of_eventually_le (a := B 0 ^ 2 + B 1 ^ 2)
  filter_upwards [h 2 u, eventually_le_truncOrder (m 0), eventually_le_truncOrder (m 1),
    self_mem_nhdsWithin, eventually_lamEps_ne_zero zero_lt_one,
    eventually_all.mpr (fun Γ : ChainDiagram m =>
      normalizedDiagram_eq (ρ := ρ) zero_lt_one hm u Γ)] with ε he h₀ h₁ hε hn hd
  have hs (Γ : ChainDiagram m) : scaledSpatial ρ u Γ ε = normalizedDiagram ρ 1 u Γ ε := by
    simpa only [Complex.ofReal_one, one_pow, one_mul] using (hd Γ).symm
  obtain ⟨hf, hF⟩ := he 0 _ (hm 0) h₀
  obtain ⟨hg, hG⟩ := he 1 _ (hm 1) h₁
  have hp := (norm_pair_le hf hg).trans (add_le_add hF hG)
  simp_rw [hs, normalizedDiagram]
  rw [← mul_sum, ← mul_sum, ← integral_prod_pmCoeff M ρ 1 hε m u]
  simp_rw [Fin.prod_univ_two]
  have hne : 0 < ‖(lamEps 1 ε : ℂ)‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hn)
  rw [norm_mul, norm_pow, norm_inv, inv_pow, inv_mul_le_iff₀ (pow_pos hne _)]
  exact hp.trans_eq (by unfold B; ring)

private theorem disconnected_error (h : NonpairLimits ρ)
    (hm : ∀ i, 1 ≤ m i) (u : Fin 2 → Z4 × Z4) :
    Tendsto (weightedExtractions ρ u (fun Γ : ChainDiagram m => if Γ.Connected then 0 else 1))
      (𝓝[>] 0) (𝓝 0) := by
  apply weightedExtractions_tendsto
  · intro Γ Δ he
    have hh : Γ.Connected ↔ Δ.Connected :=
      ⟨fun hΓ => (cuts_eq_iff_connected hΓ).mp he.symm,
        fun hΔ => (cuts_eq_iff_connected hΔ).mp he⟩
    simp only [hh]
  intro Γ hn
  apply partitionError_of_smaller hm u Γ (fun hc => hn (ite_eq_left hc))
  intro k hk n h₁ v Δ
  rcases (show k = 0 ∨ k = 1 by omega) with h0|h1
  · subst k
    exact partitionError_empty v Δ
  · subst k
    have hc : Δ.Connected := fun f _ i j => congrArg f (Subsingleton.elim i j)
    rw [partitionError_eq_connectedExtractionSum v hc]
    exact h le_rfl (by decide) n h₁ v

theorem UnitSecondMoment.connected_pair_bounded (hs : UnitSecondMoment M ρ K P)
    (h : NonpairLimits ρ) (hm : ∀ i, 1 ≤ m i) (u : Fin 2 → Z4 × Z4) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ connectedExtractionSum ρ m u) := by
  let S := univ.filter (fun Γ : ChainDiagram m => Γ.Admissible)
  have hb := isBoundedUnder_le_sum (u := fun Γ : ChainDiagram m => norm ∘ scaledSpatial ρ u Γ)
    S fun Γ hΓ => scaledSpatial_bounded ρ (by decide) hm u Γ (mem_filter.mp hΓ).2
  have hd := (disconnected_error h hm u).norm.isBoundedUnder_le
  apply (isBoundedUnder_le_add (isBoundedUnder_le_add (hs.pair_bounded hm u) hb) hd).mono_le
  filter_upwards with ε
  let w := fun Γ : ChainDiagram m => if Γ.Connected then (0 : ℂ) else 1
  have he : connectedExtractionSum ρ m u ε =
      ((∑ Γ : ChainDiagram m, scaledSpatial ρ u Γ ε) - ∑ Γ ∈ S, scaledSpatial ρ u Γ ε) -
      weightedExtractions ρ u w ε := by
    rw [← sum_filter_add_sum_filter_not univ Admissible (fun Γ : ChainDiagram m =>
      scaledSpatial ρ u Γ ε)]
    unfold S
    rw [add_sub_cancel_left, eq_sub_iff_add_eq, connectedExtractionSum, weightedExtractions,
      show (univ.filter fun Γ : ChainDiagram m => Γ.Connected ∧ ¬ Γ.Admissible) =
        (univ.filter fun Γ : ChainDiagram m => ¬ Γ.Admissible).filter Connected by
          simp only [filter_filter, and_comm], sum_filter Connected, ← sum_add_distrib]
    apply sum_congr rfl
    intro Γ _
    by_cases hc : Γ.Connected <;> simp [w, hc]
  simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, he]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)

/-- The (3.24) input for any one noise model supplies the bounded pair
part of C5 for all models and all positive couplings. -/
theorem wickSumBounds_of_secondMoment (hs : UnitSecondMoment M ρ K P) (h : NonpairLimits ρ) :
    WickSumBounds ρ := by
  intro k hk n hn u
  by_cases h2 : k = 2
  · subst k
    exact ⟨hs.connected_pair_bounded h hn u, fun hn => (hn rfl).elim⟩
  have ht := h hk h2 n hn u
  exact ⟨ht.norm.isBoundedUnder_le, fun _ => ht⟩

/-- With the geometric second-moment bound, only off-pair decay is left. -/
theorem wick_of_secondMoment (hs : UnitSecondMoment M ρ K P) (h : NonpairLimits ρ)
    (N : NoiseModel) {lam : ℝ} (hlam : 0 < lam)
    {r : ℕ} (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff N ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum N ρ lam ε family)) (𝓝[>] 0) (𝓝 0) :=
  wick_of_sum_bounds N hlam (wickSumBounds_of_secondMoment hs h) family hm

end

end Anderson4D.Prop36
