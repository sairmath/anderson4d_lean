module

public import Anderson4D.Prop36.HistoryCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The coefficient table of the corrected Proposition 3.6 (blueprint A0, A3)

The covariance coefficients of the corrected Proposition 3.6 form one
explicit table, independent of the noise model, of the cutoff and of all
finite truncation parameters:

`X_λ(m₁, m₂) = (λ²/8π²)^{v-1} / (v-1)! · H(m₁, m₂)` for `m₁, m₂ ≥ 1` and
`m₁ + m₂ = 2v`, and `0` otherwise,

where `H(m₁, m₂) = twoChainHistorySum m₁ m₂` counts the ranked bubble
contraction histories of admissible two-chain diagrams.

Given the counting identity `Σ_{m₁+m₂=2v} H(m₁,m₂) = 4^{v-1} (v-1)!`
(blueprint D6), the antidiagonal sums are the paper's (3.28),
`Σ_{m₁+m₂=m} X_λ(m₁,m₂) = (λ/(√2 π))^{m-2}` for even `m ≥ 2` and `0` for
odd `m`, and each entry obeys the coefficient bound with constant one.
-/

namespace Anderson4D

namespace Prop36

open Finset Real

/-- **Blueprint A0.** The explicit coefficient table `X_λ(m₁, m₂)`. -/
noncomputable def coeffTable (lam : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ Even (m₁ + m₂) then
    (lam ^ 2 / (8 * π ^ 2)) ^ ((m₁ + m₂) / 2 - 1) /
        ((m₁ + m₂) / 2 - 1).factorial *
      (twoChainHistorySum m₁ m₂ : ℝ)
  else 0

/-- The statement of the counting identity D6, as a proposition. -/
def HistoryCountIdentity : Prop :=
  ∀ v : ℕ, 1 ≤ v →
    ∑ p ∈ (antidiagonal (2 * v)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
      twoChainHistorySum p.1 p.2 = 4 ^ (v - 1) * (v - 1).factorial

theorem coeffTable_nonneg (lam : ℝ) (m₁ m₂ : ℕ) : 0 ≤ coeffTable lam m₁ m₂ := by
  unfold coeffTable
  split_ifs
  · have h8 : 0 ≤ lam ^ 2 / (8 * π ^ 2) := by positivity
    positivity
  · exact le_rfl

/-- The base of the geometric antidiagonal sums. -/
theorem div_sqrt_two_mul_pi_sq (lam : ℝ) :
    (lam / (Real.sqrt 2 * π)) ^ 2 = lam ^ 2 / (2 * π ^ 2) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Blueprint A3, (3.28).** Antidiagonal sums of the table. -/
theorem coeffTable_antidiagonal_sum (hD6 : HistoryCountIdentity) (lam : ℝ)
    (m : ℕ) (hm : 2 ≤ m) :
    (∑ p ∈ (antidiagonal m).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
        coeffTable lam p.1 p.2) =
      if Even m then (lam / (Real.sqrt 2 * π)) ^ (m - 2) else 0 := by
  have hcongr : ∀ p ∈ (antidiagonal m).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
      coeffTable lam p.1 p.2 =
        if Even m then
          (lam ^ 2 / (8 * π ^ 2)) ^ (m / 2 - 1) / (m / 2 - 1).factorial *
            (twoChainHistorySum p.1 p.2 : ℝ)
        else 0 := by
    intro p hp
    rw [mem_filter, mem_antidiagonal] at hp
    unfold coeffTable
    rw [hp.1]
    by_cases he : Even m
    · simp [he, hp.2.1, hp.2.2]
    · simp [he]
  rw [sum_congr rfl hcongr]
  by_cases he : Even m
  · obtain ⟨v, rfl⟩ := he
    have hv : 1 ≤ v := by omega
    have h2v : v + v = 2 * v := by ring
    simp only [show Even (v + v) from ⟨v, rfl⟩, ite_true]
    rw [← mul_sum, h2v]
    have hsum := hD6 v hv
    rw [show (∑ p ∈ (antidiagonal (2 * v)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
          (twoChainHistorySum p.1 p.2 : ℝ)) = ((4 ^ (v - 1) * (v - 1).factorial : ℕ) : ℝ) by
        rw [← hsum]; push_cast; rfl]
    rw [show 2 * v / 2 - 1 = v - 1 by omega, show 2 * v - 2 = 2 * (v - 1) by omega,
      pow_mul, div_sqrt_two_mul_pi_sq]
    have hfac : ((v - 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    rw [div_pow, div_pow, mul_pow, mul_pow]
    have h4 : (8 : ℝ) ^ (v - 1) = 4 ^ (v - 1) * 2 ^ (v - 1) := by
      rw [← mul_pow]; norm_num
    rw [h4]
    have h4ne : (4 : ℝ) ^ (v - 1) ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ (v - 1) ≠ 0 := by positivity
    have hpne : (π ^ 2) ^ (v - 1) ≠ 0 := by positivity
    field_simp
  · simp only [he, ite_false, sum_const_zero]

/-- **Blueprint A3, coefficient bound with constant one.** -/
theorem abs_coeffTable_le (hD6 : HistoryCountIdentity) {lam : ℝ} (hlam : 0 ≤ lam)
    (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    |coeffTable lam m₁ m₂| ≤ (lam / (Real.sqrt 2 * π)) ^ (m₁ + m₂ - 2) := by
  rw [abs_of_nonneg (coeffTable_nonneg lam m₁ m₂)]
  have hm : 2 ≤ m₁ + m₂ := by omega
  have hsum := coeffTable_antidiagonal_sum hD6 lam (m₁ + m₂) hm
  have hmem : (m₁, m₂) ∈ (antidiagonal (m₁ + m₂)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) := by
    simp [h₁, h₂]
  have hle := single_le_sum (fun p _ => coeffTable_nonneg lam p.1 p.2) hmem
  by_cases he : Even (m₁ + m₂)
  · simp only [hsum, he, ite_true] at hle
    exact hle
  · have h0 : coeffTable lam m₁ m₂ = 0 := by
      unfold coeffTable; simp [he]
    rw [h0]
    positivity

/-- **Blueprint D6**, as proved in `Prop36/HistoryCount.lean`. -/
theorem historyCountIdentity : HistoryCountIdentity :=
  fun v hv => sum_twoChainHistorySum v hv

/-- (3.28) for the explicit table, unconditionally. -/
theorem coeffTable_antidiagonal_sum' (lam : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ p ∈ (antidiagonal m).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
        coeffTable lam p.1 p.2) =
      if Even m then (lam / (Real.sqrt 2 * π)) ^ (m - 2) else 0 :=
  coeffTable_antidiagonal_sum historyCountIdentity lam m hm

/-- The coefficient bound with constant one, unconditionally. -/
theorem abs_coeffTable_le' {lam : ℝ} (hlam : 0 ≤ lam) (m₁ m₂ : ℕ)
    (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    |coeffTable lam m₁ m₂| ≤ (lam / (Real.sqrt 2 * π)) ^ (m₁ + m₂ - 2) :=
  abs_coeffTable_le historyCountIdentity hlam m₁ m₂ h₁ h₂

end Prop36

end Anderson4D
