module

public import Anderson4D.Prop36.Wick.Weighted

@[expose] public section

/-!
# Exact connected criterion for the corrected proposition

Given the admissible two-chain limits, the remaining input is equivalent
to decay of one signed sum per connected family. The forward implication
uses the raw covariance for two chains and Wick subtraction at every other
size. In both cases the disconnected contribution vanishes by induction.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology Finset ChainDiagram MeasureTheory

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff} {lam : ℝ} {M : NoiseModel}

/-- C4 from the two summed sectors. -/
theorem covariance_of_connectedSumLimits (M : NoiseModel) (hlam : 0 < lam)
    (hp : PairLimits ρ) (h : ConnectedSumLimits ρ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u v : Z4 × Z4) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) := by
  apply (covariance_iff_extracted_sum u v M hlam ha hb (hp ha hb u v)).mpr
  have hm : ∀ i, 1 ≤ twoChains a b i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  simpa only [scaledSpatial_two ha hb] using h.extractions_tendsto hm ![u, v]

theorem prop36CorrectedFamily_of_connectedSumLimits (M : NoiseModel) (hp : PairLimits ρ)
    (h : ConnectedSumLimits ρ) : Prop36CorrectedFamily M ρ := by
  intro lam hlam
  obtain ⟨hmeas, hint⟩ := coefficient_regularity M ρ lam
  refine ⟨abs_coeffTable_le' hlam.le, coeffTable_antidiagonal_sum' lam, hmeas, hint,
    wick_of_connectedSumLimits M hlam h, ?_⟩
  exact fun _ _ ha hb α β γ δ =>
    covariance_of_connectedSumLimits M hlam hp h ha hb (α, β) (γ, δ)

/-- A connected diagram on a nonempty family can respect a full chain
pairing only on exactly two chains. -/
theorem ChainDiagram.wickCount_zero_of_connected (hr : 1 ≤ r) (hne : r ≠ 2)
    {Γ : ChainDiagram m} (hc : Γ.Connected) : Γ.wickCount = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro κ hκ
  obtain ⟨hk, hres⟩ := mem_filter.mp hκ
  have hfull := (mem_filter.mp hk).2
  let i : Fin r := ⟨0, hr⟩
  let f := fun j => decide (j = i ∨ j = κ i)
  have hf (j) : f (κ j) = f j := by
    have he : κ j = i ↔ j = κ i :=
      ⟨fun h => by rw [← h, κ.apply_apply], fun h => by rw [h, κ.apply_apply]⟩
    simp only [f, he, κ.injective.eq_iff, or_comm]
  have hcut := respects_iff_cuts.mp hres f hf
  have hu : (univ : Finset (Fin r)) = {i, κ i} := by
    ext j
    have he := hc f (mem_cuts.mp hcut) j i
    simpa [f] using he
  exact hne (by simpa [hfull i, (hfull i).symm] using congrArg card hu)

/-- Use the constant weight on pairs and the Wick error weight elsewhere. -/
private def weight (Γ : ChainDiagram m) : ℂ :=
  if r = 2 then 1 else 1 - (Γ.wickCount : ℂ)

private theorem weight_connected (hr : 1 ≤ r) {Γ : ChainDiagram m} (hc : Γ.Connected) :
    weight Γ = 1 := by
  by_cases h : r = 2
  · simp [weight, h]
  · simp [weight, h, wickCount_zero_of_connected hr h hc]

private theorem tendsto_weight_of_corrected (hlam : 0 < lam) (hp : PairLimits ρ)
    (hc : Prop36Corrected M ρ lam) (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4) :
    Tendsto (weightedExtractions ρ u (weight (m := m))) (𝓝[>] 0) (𝓝 0) := by
  by_cases hr : r = 2
  · subst r
    have ha := hm 0
    have hb := hm 1
    have h := (covariance_iff_extracted_sum (u 0) (u 1) M hlam ha hb
      (hp ha hb (u 0) (u 1))).mp (hc.covariance _ _ ha hb _ _ _ _)
    have hm' : m = twoChains (m 0) (m 1) := by funext i; fin_cases i <;> rfl
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hm', hu]
    unfold weightedExtractions
    simpa only [weight, ite_true, one_mul, scaledSpatial_two ha hb] using h
  · let family := fun i => (u i, m i)
    have he : weight (m := m) = fun Γ => 1 - (Γ.wickCount : ℂ) :=
      funext fun _ => ite_eq_right hr
    rw [he]
    exact (wick_iff_weightedExtractions M ρ hlam family hm).mp (hc.wick family hm)

private theorem partitionError_of_corrected (hlam : 0 < lam) (hp : PairLimits ρ)
    (hc : Prop36Corrected M ρ lam) (hm : ∀ i, 1 ≤ m i) (u : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) :
    Tendsto (partitionError ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      exact partitionError_empty u Γ
    have hd (Δ : ChainDiagram m) (hΔ : ¬ Δ.Connected) :
        Tendsto (partitionError ρ u Δ) (𝓝[>] 0) (𝓝 0) :=
      partitionError_of_smaller hm u Δ hΔ (fun k hk _ hn => ih k hk hn)
    by_cases hΓ : Γ.Connected
    · let w := fun Δ : ChainDiagram m => if Δ.cuts = Γ.cuts then (0 : ℂ) else weight Δ
      have hw : Tendsto (weightedExtractions ρ u w) (𝓝[>] 0) (𝓝 0) := by
        apply weightedExtractions_tendsto
        · intro Δ E he
          simp only [w, weight, he, wickCount_eq_of_cuts he]
        · intro Δ hΔ
          exact hd Δ fun h => hΔ (ite_eq_left ((cuts_eq_iff_connected hΓ).mpr h))
      have ht := (tendsto_weight_of_corrected hlam hp hc hm u).sub hw
      rw [sub_zero] at ht
      refine ht.congr' (Eventually.of_forall fun ε => ?_)
      rw [weightedExtractions, weightedExtractions, ← sum_sub_distrib, partitionError,
        show (univ.filter fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts ∧ ¬ Δ.Admissible) =
          (univ.filter fun Δ : ChainDiagram m => ¬ Δ.Admissible).filter
            (fun Δ => Δ.cuts = Γ.cuts) by simp only [filter_filter, and_comm],
        sum_filter (fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts)]
      apply sum_congr rfl
      intro Δ _
      by_cases he : Δ.cuts = Γ.cuts
      · have hw' := weight_connected (by omega : 1 ≤ r) ((cuts_eq_iff_connected hΓ).mp he)
        simp [w, he, hw']
      · simp [w, he]
    exact hd Γ hΓ

/-- Necessity requires just one model and one positive coupling. -/
theorem connectedSumLimits_of_corrected (hlam : 0 < lam) (hp : PairLimits ρ)
    (hc : Prop36Corrected M ρ lam) : ConnectedSumLimits ρ := by
  intro k _ n hn u
  by_cases he : ∃ Γ : ChainDiagram n, Γ.Connected
  · obtain ⟨Γ, hΓ⟩ := he
    rw [← partitionError_eq_connectedExtractionSum u hΓ]
    exact partitionError_of_corrected hlam hp hc hn u Γ
  push Not at he
  have h : connectedExtractionSum ρ n u = fun _ => 0 := by
    funext ε
    simp [connectedExtractionSum, he]
  rw [h]
  exact tendsto_const_nhds

theorem corrected_iff_connectedSumLimits (M : NoiseModel) (hlam : 0 < lam)
    (hp : PairLimits ρ) : Prop36Corrected M ρ lam ↔ ConnectedSumLimits ρ :=
  ⟨connectedSumLimits_of_corrected hlam hp, fun h =>
    prop36CorrectedFamily_of_connectedSumLimits M hp h lam hlam⟩

end

end Anderson4D.Prop36
