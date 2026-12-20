module

public import Anderson4D.Prop36.Statement
public import Anderson4D.Prop36.PairBlocks

@[expose] public section

/-!
# Fixed-family moment limit at the corrected interface

This is the analytic step used by the fixed-truncation assignment
argument. The pair limits are needed only at the finitely many modes in
the given family. No rate or uniformity in the modes is required.
-/

set_option warningAsError true

namespace Anderson4D

noncomputable section

open Filter MeasureTheory Topology Finset

variable {r : ℕ} {M : NoiseModel} {ρ : SmoothCutoff} {lam : ℝ}

namespace Prop36

private theorem twice_card_reps {κ : PartialPairing (Fin r)} (hk : κ.IsFull) :
    2 * (κ.pairSupport.filter fun i => i < κ i).card = r := by
  have he := Fintype.card_congr (ChainBlocks.pairs hk).enum
  change Fintype.card (Σ _ : ChainBlocks.Reps κ, Fin 2) = Fintype.card (Fin r) at he
  simpa only [Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, ChainBlocks.Reps,
    Fintype.card_coe, smul_eq_mul, mul_comm] using he

/-- A normalized Wick sum converges to the Wick sum of the pair limits. -/
theorem tendsto_wickSum_of_pair_limits (family : Fin r → (Z4 × Z4) × ℕ)
    (K : Fin r → Fin r → ℂ)
    (hpair : ∀ i j, Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε (family i).2 (family i).1.1 (family i).1.2 ω *
        pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω)
      (𝓝[>] 0) (𝓝 (K i j))) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r * prop36WickSum M ρ lam ε family)
      (𝓝[>] 0) (𝓝 (∑ κ ∈ univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
        ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i), K i (κ i))) := by
  simp only [prop36WickSum, mul_sum]
  apply tendsto_finsetSum
  intro κ hκ
  have hc := twice_card_reps (mem_filter.mp hκ).2
  have ht := tendsto_finsetProd (κ.pairSupport.filter fun i => i < κ i)
    fun i _ => hpair i (κ i)
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  rw [prod_mul_distrib, prod_const, ← pow_mul, hc]

/-- Fixed-family normalized moment limit from C5 and the relevant
instances of C4. The table used by the consumer can be arbitrary. -/
theorem tendsto_product_of_limits (family : Fin r → (Z4 × Z4) × ℕ)
    (K : Fin r → Fin r → ℂ)
    (hwick : Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0))
    (hpair : ∀ i j, Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε (family i).2 (family i).1.1 (family i).1.2 ω *
        pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω)
      (𝓝[>] 0) (𝓝 (K i j))) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω)
      (𝓝[>] 0) (𝓝 (∑ κ ∈ univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
        ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i), K i (κ i))) := by
  have ht := hwick.add (tendsto_wickSum_of_pair_limits family K hpair)
  simpa only [zero_add, mul_sub, sub_add_cancel] using ht

end Prop36

/-- The corrected fields give the limiting joint moment directly. -/
theorem Prop36Corrected.tendsto_normalized_product (h : Prop36Corrected M ρ lam)
    (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ i, 1 ≤ (family i).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω)
      (𝓝[>] 0) (𝓝 (∑ κ ∈ univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
        ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
          (Prop36.coeffTable lam (family i).2 (family (κ i)).2 : ℂ) *
            fourPointHCoeff (family i).1.1 (family i).1.2
              (family (κ i)).1.1 (family (κ i)).1.2)) := by
  let K := fun i j => (Prop36.coeffTable lam (family i).2 (family j).2 : ℂ) *
    fourPointHCoeff (family i).1.1 (family i).1.2 (family j).1.1 (family j).1.2
  exact Prop36.tendsto_product_of_limits family K (h.wick family hm)
    fun i j => h.covariance _ _ (hm i) (hm j) _ _ _ _

end

end Anderson4D
