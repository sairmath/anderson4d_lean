module

public import Anderson4D.Prop36.Asymp.MeanBound
public import Anderson4D.Prop36.Extract.Budget

@[expose] public section

/-!
# Reusing a contracted mean between surviving slots

An edge obtained by contracting a complete paired interval satisfies
the Fourier and physical estimates for the survivor argument. Its two
endpoints are free parameters in the section identity.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

variable {p n : ℕ} {F : ℝ → T4 → ℝ}

theorem Live.edgeBound (h : Live F p) :
    EdgeBound (fun ε z => (F ε z : ℂ)) (p - 1) := by
  obtain ⟨_, D, _, hd, h⟩ := h
  exact ⟨D, hd.le, h.mono fun _ he => ⟨he.integrable.ofReal, he.frequency⟩⟩

theorem Live.position (h : Live F p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x, F ε (-x) = F ε x) ∧
      (∀ x, x ≠ 0 → ‖(F ε x : ℂ)‖ ≤ A * |Real.log ε| ^ p * ‖x‖⁻¹ ^ 2) := by
  obtain ⟨A, _, ha, _, h⟩ := h
  refine ⟨A, ha, ?_⟩
  filter_upwards [h] with ε he
  refine ⟨he.symmetric.neg_invariant, fun x hx => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, inv_pow]
  exact (he.position _ hx).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos (norm_pos_iff.mpr hx) 2) (sq_norm_le_torusDistSq x)) he.nonneg)

/-- One modified interior Green edge for the survivor formula. -/
theorem contracted_edge (ρ : SmoothCutoff) (Γ : Block n)
    (hc : Proposition41 ρ ∨ n = 2 * (extract (Γ.internal 0)).length) :
    ∃ F, Contracts (original ρ Γ) F ∧
      EdgeBound (fun ε z => (F ε z : ℂ)) (n / 2 - 1) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ x, F ε (-x) = F ε x) ∧
        (∀ x, x ≠ 0 → ‖(F ε x : ℂ)‖ ≤ A * |Real.log ε| ^ (n / 2) * ‖x‖⁻¹ ^ 2) := by
  obtain ⟨H, hH, hL⟩ := contracts_full ρ Γ hc
  exact ⟨H, hH, hL.edgeBound, hL.position⟩

end

end Anderson4D.Prop36.Extract
