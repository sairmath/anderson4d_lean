module

public import Anderson4D.Prop36.Extract.Complete
public import Anderson4D.Prop36.Wick.ProductLimit

@[expose] public section

/-!
# Proposition 3.6 for fixed orders and modes

The covariance and Wick limits hold for every positive coupling. The
joint moment limit follows by applying the covariance limit to each
of the finitely many pairs in the Wick expansion.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter MeasureTheory Topology Finset

variable (M : NoiseModel) (ρ : SmoothCutoff) {lam : ℝ} (hlam : 0 < lam) {r : ℕ}

include hlam

theorem covariance_limit {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u v : Z4 × Z4) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) :=
  (Extract.prop36CorrectedFamily M ρ lam hlam).covariance a b ha hb _ _ _ _

theorem wick_limit (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ j, 1 ≤ (family j).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω) -
        prop36WickSum M ρ lam ε family)) (𝓝[>] 0) (𝓝 0) :=
  (Extract.prop36CorrectedFamily M ρ lam hlam).wick family hm

theorem normalized_product_limit (family : Fin r → (Z4 × Z4) × ℕ) (hm : ∀ j, 1 ≤ (family j).2) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ r *
      ∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2 (family j).1.1 (family j).1.2 ω)
      (𝓝[>] 0) (𝓝 (∑ κ ∈ univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
        ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
          (coeffTable lam (family i).2 (family (κ i)).2 : ℂ) *
            fourPointHCoeff (family i).1.1 (family i).1.2
              (family (κ i)).1.1 (family (κ i)).1.2)) :=
  (Extract.prop36CorrectedFamily M ρ lam hlam).tendsto_normalized_product family hm

end

end Anderson4D.Prop36
