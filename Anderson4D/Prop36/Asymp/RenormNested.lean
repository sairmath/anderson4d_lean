module

public import Anderson4D.Prop36.Asymp.RenormMass

@[expose] public section

/-!
# Enclosing an extracted block in another covariance pair

For the four-slot word `abba`, put the final point at zero, the first at
`x`, and the two middle points at `q` and `q-u`. Integration in `u` gives
the two-slot outgoing edge at `q`. The other Green edge is `G(x-q)`,
so the interior integral is exactly `collapsedGreen (pairBlock ρ ε) x`.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Real

lemma BlockMoment.mono {J : T4 → ℝ} {d : ℕ} {A B : ℝ}
    (h : BlockMoment J d A) (hab : A ≤ B) : BlockMoment J d B :=
  ⟨h.nonneg.trans hab, fun u => (h.decay u).trans hab, h.integrable, h.mass.trans hab⟩

lemma BlockMoment.const_mul {J : T4 → ℝ} {d : ℕ} {A : ℝ}
    (h : BlockMoment J d A) {c : ℝ} (hc : 0 ≤ c) :
    BlockMoment (fun u => c * J u) d (c * A) := by
  have he (n : ℕ) (u : T4) : ‖u‖ ^ n * |c * J u| = c * (‖u‖ ^ n * |J u|) := by
    rw [abs_mul, abs_of_nonneg hc]; ring
  refine ⟨mul_nonneg hc h.nonneg, fun u => ?_, ?_, ?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_left (h.decay u) hc
  · simp_rw [he]
    exact h.integrable.const_mul c
  · simp_rw [he]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.mass hc

variable (ρ : SmoothCutoff)

/-- Add an outer covariance between the endpoints of a collapsed chain. -/
def enclosingPair (ε : ℝ) (J : T4 → ℝ) (x : T4) : ℝ :=
  collapsedGreen J x * ρ.etaEpsT4 ε x

/-- A surrounding pair costs at most one additional logarithm. -/
theorem exists_enclosingPair_moments :
    ∃ A : ℝ, 0 < A ∧ ∀ {J : T4 → ℝ} {ε K : ℝ}, 0 < ε → ε ≤ 1 → 0 < K →
      RenormProfile J ε K →
      BlockMoment (enclosingPair ρ ε J) 0 (A * K * (1 + |log ε|) * ε⁻¹ ^ 2) ∧
      BlockMoment (enclosingPair ρ ε J) 2 (A * K * (1 + |log ε|)) := by
  obtain ⟨B, hB, hb⟩ := exists_collapsedGreen_bound
  obtain ⟨A, hA, ha⟩ := exists_local_block_moments ρ hB
  refine ⟨A, hA, ?_⟩
  intro J ε K hε hε1 hK h
  let c := K * (1 + |log ε|)
  have hc : 0 < c := by unfold c; positivity
  let F := fun x => c⁻¹ * enclosingPair ρ ε J x
  have hF : Measurable F := measurable_const.mul
    ((measurable_collapsedGreen h.measurable).mul (ρ.measurable_etaEpsT4 ε))
  have hpt (x : T4) (hx : x ≠ 0) : |F x| ≤ B * invSqKer x * ρ.etaEpsT4 ε x := by
    have hη := ρ.etaEpsT4_nonneg ε x
    rw [show F x = c⁻¹ * (collapsedGreen J x * ρ.etaEpsT4 ε x) from rfl, abs_mul,
      abs_of_pos (inv_pos.mpr hc), abs_mul, abs_of_nonneg hη, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hη
    rw [inv_mul_le_iff₀ hc]
    exact (hb hε hε1 h x hx).2.trans_eq (by unfold c; ring)
  obtain ⟨h0, h2⟩ := ha hε hε1 hF hpt
  have eq : (fun x => c * F x) = enclosingPair ρ ε J := by
    funext x
    exact mul_inv_cancel_left₀ hc.ne' _
  rw [← eq, show A * K * (1 + |log ε|) = c * A by unfold c; ring, mul_assoc c A]
  exact ⟨h0.const_mul hc.le, h2.const_mul hc.le⟩

theorem exists_enclosingPair_profile :
    ∃ B : ℝ, 0 < B ∧ ∀ {J : T4 → ℝ} {ε K : ℝ}, 0 < ε → ε ≤ 1 → 0 < K →
      RenormProfile J ε K → RenormProfile (enclosingPair ρ ε J) ε (B * K * (1 + |log ε|)) := by
  obtain ⟨A, hA, ha⟩ := exists_enclosingPair_moments ρ
  obtain ⟨C, hC, hc⟩ := exists_profile_of_moments
  refine ⟨C * A, by positivity, ?_⟩
  intro J ε K hε hε1 hK h
  obtain ⟨h0, h2⟩ := ha hε hε1 hK h
  rw [mul_assoc C A K, mul_assoc C]
  exact hc ((measurable_collapsedGreen h.measurable).mul (ρ.measurable_etaEpsT4 ε))
    ((collapsedGreen_memE h.symmetric).mul (ρ.etaEpsT4_memE ε)) h0 h2

/-- Four-slot nested block, with both differences integrated in order. -/
theorem exists_nestedPair_profile :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      RenormProfile (enclosingPair ρ ε (pairBlock ρ ε)) ε (B * (1 + |log ε|)) := by
  obtain ⟨K, hK, hk⟩ := exists_pairBlock_profile ρ
  obtain ⟨B, hB, hb⟩ := exists_enclosingPair_profile ρ
  exact ⟨B * K, by positivity, fun hε hε1 => hb hε hε1 hK (hk hε hε1)⟩

end

end Anderson4D.Prop36
