module

public import Anderson4D.Prop36.Statement

@[expose] public section

/-!
# Corrected Proposition 3.6 and the small-coupling threshold

The main proof uses the normalized Wick and covariance limits in
`Prop36Corrected`. The explicit table has geometric bound constant one
at every positive coupling, so the threshold is uniform in the truncation
and moment order.

`Prop36WithConstant` records the original printed rates for reference.
The rate in (3.26) fails for some odd families. None of the main proofs
uses this historical definition.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Anderson4D

noncomputable section

open MeasureTheory

/-- **Proposition 3.6 with one named geometric constant.**  The paper's
generic constant `C` in the global coefficient bound is uniform in the
fixed truncation parameters `B` and `r`.  Keeping it as an explicit
parameter is essential for the corner-tail estimate in Step 3. -/
def Prop36WithConstant
    (M : NoiseModel) (ρ : SmoothCutoff) (lam C : ℝ) : Prop :=
  ∀ B r : ℕ, ∃ 𝔛 : ℕ → ℕ → ℝ,
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      |𝔛 m₁ m₂| ≤ C * (C * lam) ^ (m₁ + m₂ - 2)) ∧
    (∀ m : ℕ, 2 ≤ m →
      (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter
          (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2), 𝔛 p.1 p.2) =
        if Even m then
          (lam / (Real.sqrt 2 * Real.pi)) ^ (m - 2)
        else 0) ∧
    ∀ modes : Fin r → (Z4 × Z4) × ℕ,
      (∀ j, 1 ≤ (modes j).2 ∧ (modes j).2 ≤ B) →
      (∀ ε : ℝ, ∀ j, Measurable
        (pmCoeff M ρ lam ε (modes j).2
          (modes j).1.1 (modes j).1.2)) ∧
      (∀ ε : ℝ, Integrable
        (fun ω => ∏ j, pmCoeff M ρ lam ε (modes j).2
          (modes j).1.1 (modes j).1.2 ω)) ∧
      ∃ C' : ℝ, 0 < C' ∧
        ∀ᶠ ε in nhdsWithin 0 (Set.Ioi (0 : ℝ)),
          (‖(∫ ω, ∏ j, pmCoeff M ρ lam ε (modes j).2 (modes j).1.1
                (modes j).1.2 ω) -
              ∑ κ ∈ Finset.univ.filter
                  (fun κ : PartialPairing (Fin r) => κ.IsFull),
                ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
                  (∫ ω, pmCoeff M ρ lam ε (modes i).2 (modes i).1.1
                      (modes i).1.2 ω *
                    pmCoeff M ρ lam ε (modes (κ i)).2 (modes (κ i)).1.1
                      (modes (κ i)).1.2 ω)‖
            ≤ C' * lamEps lam ε ^ r / |Real.log ε|) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ B →
            1 ≤ m₂ → m₂ ≤ B → ∀ α₁ β₁ α₂ β₂ : Z4,
            ‖(∫ ω, pmCoeff M ρ lam ε m₁ α₁ β₁ ω *
                pmCoeff M ρ lam ε m₂ α₂ β₂ ω) -
              (lamEps lam ε ^ 2 * 𝔛 m₁ m₂ : ℝ) •
                fourPointHCoeff α₁ β₁ α₂ β₂‖
              ≤ C' * lamEps lam ε ^ 2 / |Real.log ε|

/-- The corrected moment input at a single coupling. -/
structure Prop36 (M : NoiseModel) (ρ : SmoothCutoff) (lam : ℝ) : Prop where
  corrected : Prop36Corrected M ρ lam

namespace Prop36

variable {M : NoiseModel} {ρ : SmoothCutoff} {lam : ℝ}

/-- The same table works for every truncation and family size. -/
def coefficientTable (_h : Prop36 M ρ lam) (_B _r : ℕ) : ℕ → ℕ → ℝ :=
  coeffTable lam

/-- The geometric coefficient bound is uniform in all parameters. -/
def boundConstant (_h : Prop36 M ρ lam) : ℝ := 1

theorem boundConstant_pos (h : Prop36 M ρ lam) : 0 < h.boundConstant :=
  zero_lt_one

end Prop36

/-- The family premise of the conditional theorem, definitionally equal
to the corrected Proposition 3.6 for all positive couplings. -/
def Prop36Family (M : NoiseModel) (ρ : SmoothCutoff) : Prop :=
  Prop36CorrectedFamily M ρ

def Prop36Family.boundConstant
    {M : NoiseModel} {ρ : SmoothCutoff}
    (_h : Prop36Family M ρ) : ℝ := 1

theorem Prop36Family.boundConstant_pos
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) :
    0 < h.boundConstant :=
  zero_lt_one

/-- Specialize the family at any positive coupling. -/
theorem Prop36Family.prop36
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {lam : ℝ} (hlam : 0 < lam) :
    Prop36 M ρ lam :=
  ⟨h lam hlam⟩

@[simp] theorem Prop36Family.prop36_boundConstant
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {lam : ℝ} (hlam : 0 < lam) :
    (h.prop36 hlam).boundConstant = h.boundConstant :=
  rfl

/-- A concrete positive coupling threshold depending only on the one
family-wide coefficient constant.  The extra cutoff at one also gives
the paper's subcritical inequality `λ² < 2π²`. -/
noncomputable def Prop36Family.couplingThreshold
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) : ℝ :=
  min (1 / (2 * h.boundConstant)) 1

theorem Prop36Family.couplingThreshold_pos
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) :
    0 < h.couplingThreshold := by
  unfold couplingThreshold
  apply lt_min
  · exact div_pos zero_lt_one
      (mul_pos (by norm_num) h.boundConstant_pos)
  · norm_num

/-- Every coupling below the family threshold has geometric ratio
strictly smaller than one. -/
theorem Prop36Family.boundConstant_mul_lt_one
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 h.couplingThreshold) :
    h.boundConstant * lam < 1 := by
  have hlt :
      lam < 1 / (2 * h.boundConstant) := by
    exact (lt_min_iff.mp hlam.2).1
  have hden : 0 < 2 * h.boundConstant :=
    mul_pos (by norm_num) h.boundConstant_pos
  have hmul : lam * (2 * h.boundConstant) < 1 :=
    (lt_div_iff₀ hden).mp hlt
  nlinarith

/-- The same concrete threshold lies safely inside the paper's
subcritical range. -/
theorem Prop36Family.sq_lt_two_mul_pi_sq
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 h.couplingThreshold) :
    lam ^ 2 < 2 * Real.pi ^ 2 := by
  have hlt : lam < 1 := by
    exact (lt_min_iff.mp hlam.2).2
  have hlamSq : lam ^ 2 < 1 := by
    exact (sq_lt_one_iff₀ hlam.1.le).2 hlt
  have hpi : (1 : ℝ) < 2 * Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three]
  exact hlamSq.trans hpi

/-- Refine the external Proposition 3.6 threshold by a second positive
geometric constant.  The latter is the constant produced internally by
the deterministic second-moment estimate, so both geometric series can
be controlled by one coupling range. -/
noncomputable def Prop36Family.couplingThresholdWith
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) (powerConstant : ℝ) : ℝ :=
  min h.couplingThreshold (1 / (2 * powerConstant))

theorem Prop36Family.couplingThresholdWith_pos
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {powerConstant : ℝ}
    (hpower : 0 < powerConstant) :
    0 < h.couplingThresholdWith powerConstant := by
  unfold couplingThresholdWith
  apply lt_min
  · exact h.couplingThreshold_pos
  · exact div_pos zero_lt_one
      (mul_pos (by norm_num) hpower)

/-- The refined range remains inside the range selected from the
external coefficient table. -/
theorem Prop36Family.mem_couplingThreshold_of_mem_couplingThresholdWith
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {powerConstant lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0
      (h.couplingThresholdWith powerConstant)) :
    lam ∈ Set.Ioo 0 h.couplingThreshold :=
  ⟨hlam.1, (lt_min_iff.mp hlam.2).1⟩

/-- The internally produced geometric ratio is strictly less than one
throughout the refined coupling range. -/
theorem Prop36Family.powerConstant_mul_lt_one
    {M : NoiseModel} {ρ : SmoothCutoff}
    (h : Prop36Family M ρ) {powerConstant lam : ℝ}
    (hpower : 0 < powerConstant)
    (hlam : lam ∈ Set.Ioo 0
      (h.couplingThresholdWith powerConstant)) :
    powerConstant * lam < 1 := by
  have hlt :
      lam < 1 / (2 * powerConstant) :=
    (lt_min_iff.mp hlam.2).2
  have hden : 0 < 2 * powerConstant :=
    mul_pos (by norm_num) hpower
  have hmul : lam * (2 * powerConstant) < 1 :=
    (lt_div_iff₀ hden).mp hlt
  nlinarith

end

end Anderson4D
