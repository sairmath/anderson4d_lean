module

public import Anderson4D.Prop36.Extract.SerialCases

@[expose] public section

/-!
# Unconditional covariance and Wick limits through cubic order

The per-chain condition on available kernels is inherited under a cut.
Thus the serial estimates extend to disconnected diagrams, with no
hypothesis on the number of chains. Through order three there is at
most one extraction on any chain.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

variable {ρ : SmoothCutoff} {lam : ℝ} {r : ℕ} {m : Fin r → ℕ}

theorem diagramEstimate_available (hlam : 0 < lam)
    (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4) (Γ : ChainDiagram m)
    (ha : ∀ j, Available ρ (Γ.internal j)) : DiagramEstimate ρ lam u Γ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases had : Γ.Admissible
    · exact diagramEstimate_admissible ρ hlam hm u Γ had
    by_cases hc : Γ.Connected
    · have hr : 1 ≤ r := by
        by_contra! h
        obtain rfl : r = 0 := by omega
        exact had fun j => Fin.elim0 j
      have ht := (connected_limit hr hm u hc had ha).const_mul
        ((lam : ℂ) ^ ((∑ j, m j) - r))
      rw [mul_zero] at ht
      have he : Tendsto (normalizedDiagram ρ lam u Γ) (𝓝[>] 0) (𝓝 0) :=
        ht.congr' ((normalizedDiagram_eq hlam hm u Γ).mono fun _ h => h.symm)
      exact ⟨he.norm.isBoundedUnder_le, fun _ => he⟩
    unfold ChainDiagram.Connected at hc
    push Not at hc
    obtain ⟨f, hf, i, j, hij⟩ := hc
    obtain ⟨D, rfl⟩ := (ChainBlocks.cut f).exists_combine (ChainBlocks.closed_cut hf)
    refine (ChainBlocks.cut f).diagramEstimate_combine fun b =>
      ih _ (ChainBlocks.cut_size_lt hij b) (fun k => hm ((ChainBlocks.cut f).idx b k))
        (u ∘ (ChainBlocks.cut f).idx b) (D b) ?_
    intro k
    rw [← (ChainBlocks.cut f).internal_combine D]
    exact ha _

theorem available_of_le_three (ρ : SmoothCutoff) {n : ℕ} (h : n ≤ 3)
    (κ : PartialPairing (Fin n)) : Available ρ κ := by
  have he := extract_reduction_budget κ
  exact .inr (serial_of_length (by omega))

theorem covariance_le_three (M : NoiseModel) (ρ : SmoothCutoff) (hlam : 0 < lam)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ 3) (hb' : b ≤ 3)
    (u v : Z4 × Z4) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) := by
  apply covariance_of_diagram_limits u v M hlam ha hb (pairLimits ρ ha hb u v)
  intro Γ hn
  have hm (j) : 1 ≤ twoChains a b j := by fin_cases j; exact ha; exact hb
  have h3 (j) : twoChains a b j ≤ 3 := by fin_cases j; exact ha'; exact hb'
  have h := diagramEstimate_available (lam := 1) zero_lt_one hm ![u, v] Γ
    (fun j => available_of_le_three ρ (h3 j) _)
  rw [← scaledSpatial_two ha hb]
  refine (h.2 (fun hp => hn hp.1)).congr' ?_
  filter_upwards [normalizedDiagram_eq (ρ := ρ) (lam := 1) zero_lt_one hm ![u, v] Γ] with ε he
  simpa only [Complex.ofReal_one, one_pow, one_mul] using he

theorem wick_le_three (M : NoiseModel) (ρ : SmoothCutoff) (hlam : 0 < lam)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ j, 1 ≤ (family j).2)
    (h3 : ∀ j, (family j).2 ≤ 3) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) := by
  let n := fun j => (family j).2
  let u := fun j => (family j).1
  have hs : Tendsto (fun ε => ∑ Γ : ChainDiagram n,
        (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam u Γ ε)
      (𝓝[>] 0) (𝓝 (∑ _Γ : ChainDiagram n, (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro Γ _
    exact (diagramEstimate_available hlam hm u Γ
      (fun j => available_of_le_three ρ (h3 j) _)).wick_error hm
  rw [Finset.sum_const_zero] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (wick_subtraction M ρ lam hε family).symm

end

end Anderson4D.Prop36.Extract
