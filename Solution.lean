module

public import Anderson4D.Main.Final
public import Solution.Statement

@[expose] public section

/-!
# Deng–Shen, Theorem 1.1 for finite families of Fourier modes

The two statements use the same models and cutoffs. We prove that the
registered extraction algorithm, counterterm, operators and laws agree
with those in the library.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Anderson4D

private theorem registered_noise : Palomar.xiEpsContinuousMap = xiEpsContinuousMap := rfl

-- The two presentations use the same set of candidate pairs and the same
-- integer key. Uniqueness makes the result independent of the decision procedures.
private theorem registered_select {m : ℕ} (κ : PartialPairing (Fin m))
    (s : Finset (Fin m)) (h : ∃ a b, Palomar.IsRelFullyPaired κ s a b) :
    Palomar.selectRel κ s h = selectRel κ s h := by
  have hset : Palomar.relCands κ s = relCands κ s := by
    ext p
    rw [Palomar.mem_relCands, mem_relCands]
    rfl
  have hkey : Palomar.minCandKey κ s h = minCandKey κ s h := by
    apply le_antisymm
    · apply Finset.min'_le
      rw [hset]
      exact Finset.min'_mem _ _
    · apply Finset.min'_le
      rw [← hset]
      exact Finset.min'_mem _ _
  apply (Palomar.exists_unique_minKey_cand κ s h).unique
  · exact ⟨Finset.choose_mem _ _ (Palomar.exists_unique_minKey_cand κ s h),
      Finset.choose_property _ _ (Palomar.exists_unique_minKey_cand κ s h)⟩
  · rw [hset, hkey]
    exact ⟨selectRel_mem_relCands κ s h, candKey_selectRel κ s h⟩

private theorem registered_extract : @Palomar.extract = @extract := by
  funext m κ
  suffices ∀ n s, Palomar.extractAux κ n s = extractAux κ n s from this m Finset.univ
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [Palomar.extractAux, extractAux_succ]
    by_cases h : ∃ a b, Palomar.IsRelFullyPaired κ s a b
    · have h' : ∃ a b, IsRelFullyPaired κ s a b := h
      rw [dite_eq_left h, dite_eq_left h', registered_select κ s h, ih]
      rfl
    · have h' : ¬∃ a b, IsRelFullyPaired κ s a b := h
      rw [dite_eq_right h, dite_eq_right h']

private theorem registered_integrand : Palomar.detJintegrand = detJintegrand := by
  unfold Palomar.detJintegrand detJintegrand
  rw [registered_extract]; rfl

private theorem registered_J : Palomar.detJ = detJ := by
  funext ρ lam ε q σ x y
  cases q with
  | zero => rfl
  | succ q => rw [Palomar.detJ, detJ, registered_integrand]; rfl

private theorem registered_order : Palomar.renormC2q = renormC2q := by
  funext ρ lam ε q
  unfold Palomar.renormC2q renormC2q
  refine Finset.sum_congr ?_ ?_
  · ext σ
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  · intro σ _
    rw [registered_J]; rfl

private theorem registered_counterterm : Palomar.renormCEps = renormCEps := by
  unfold Palomar.renormCEps renormCEps
  rw [registered_order]; rfl

private theorem registered_potential :
    Palomar.measurableMollifiedPotential = measurableMollifiedPotential := by
  unfold Palomar.measurableMollifiedPotential measurableMollifiedPotential
  rw [registered_noise, registered_counterterm]; rfl

private theorem registered_multiplication :
    Palomar.continuousMultiplicationCLM = continuousMultiplicationCLM := rfl

private theorem registered_green : Palomar.greenL2Op = greenL2Op := rfl

private theorem registered_K :
    Palomar.measurableAndersonK = measurableAndersonK := by
  unfold Palomar.measurableAndersonK measurableAndersonK
    Palomar.measurableMollifiedPotentialL2Op measurableMollifiedPotentialL2Op
  rw [registered_potential, registered_green, registered_multiplication]; rfl

private theorem registered_inverse :
    Palomar.measurableFredholmRecenteredInverse = measurableFredholmRecenteredInverse := by
  unfold Palomar.measurableFredholmRecenteredInverse measurableFredholmRecenteredInverse
  rw [registered_K, registered_green]; rfl

private theorem registered_matrix :
    Palomar.torusFourierMatrixCoeff = torusFourierMatrixCoeff := rfl

private theorem registered_coefficient :
    Palomar.measurableFredholmModeHcoeff = measurableFredholmModeHcoeff := by
  unfold Palomar.measurableFredholmModeHcoeff measurableFredholmModeHcoeff
  rw [registered_inverse, registered_matrix]; rfl

private theorem registered_law :
    Palomar.measurableFredholmFiniteModeLaw = measurableFredholmFiniteModeLaw := by
  unfold Palomar.measurableFredholmFiniteModeLaw measurableFredholmFiniteModeLaw
    Palomar.measurableFredholmFiniteModeVector measurableFredholmFiniteModeVector
  rw [registered_coefficient]; rfl

private theorem registered_gaussian : @Palomar.gaussianLimitLaw = @gaussianLimitLaw := rfl

/-- Equality of the registered and library propositions, including both finite-mode laws. -/
theorem registered_statement_eq (M : NoiseModel) (ρ : SmoothCutoff) :
    Palomar.MainLawStatement M ρ = MainLawStatement M ρ := by
  unfold Palomar.MainLawStatement MainLawStatement
  rw [registered_law, registered_gaussian]

/-- Joint convergence in law of the renormalized resolvent modes. -/
theorem theorem11 : ∀ (M : NoiseModel) (ρ : SmoothCutoff), Palomar.MainLawStatement M ρ :=
  fun M ρ => (registered_statement_eq M ρ).mpr (main_law M ρ)

end Anderson4D
