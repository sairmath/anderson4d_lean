module

public import Anderson4D.Prop36.Extract.Transport
public import Anderson4D.Prop36.Extract.PrimitiveKernel

@[expose] public section

/-!
# Integrability of primitive insertions

Integrable kernels on successive differences give an integrable path
product. The internal covariance factors are bounded at fixed scale.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram

variable {n : ℕ}

theorem integrable_path (G : Fin n → T4 → ℂ) (hG : ∀ s, Integrable (G s) paperMeasure) :
    Integrable (fun w : Fin (n + 1) → T4 => ∏ i, G i (w i.castSucc - w i.succ))
      (pointsMeasure (Fin (n + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => T4) 0
    have he : MeasurePreserving e (pointsMeasure (Fin (n + 2)))
        (paperMeasure.prod (pointsMeasure (Fin (n + 1)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => paperMeasure) 0
    have hi := ih (fun i => G i.succ) (fun i => hG i.succ)
    rw [pointsMeasure, paperMeasure_eq_volume, ← volume_pi] at hi
    have hj := lift_edge (hG 0) hi 0
    rw [volume_pi, ← paperMeasure_eq_volume] at hj
    apply (he.integrable_comp_of_integrable hj).congr
    filter_upwards with w
    have ht (i : Fin (n + 1)) : (e w).2 i = w i.succ := by simp [e, Fin.tail]
    rw [Fin.prod_univ_succ]
    simp only [Function.comp_apply, ht, Fin.castSucc_zero]
    rfl

def pathIndex (Γ : Block (n + 1)) : Fin n ≃ ↥Γ.greenEdges where
  toFun i := ⟨pos i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_lt_succ i.isLt⟩⟩
  invFun s := ⟨s.val.2.val, Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp s.property).2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, hs⟩
    obtain ⟨i, rfl⟩ := pos_surjective s
    rfl

theorem blockWeight_integrable (Γ : Block (n + 1)) (ρ : SmoothCutoff) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (G : ↥Γ.greenEdges → T4 → ℂ)
    (hG : ∀ s, Integrable (G s) paperMeasure) : Integrable (blockWeight Γ ρ ε G) := by
  let e : Fin (n + 1) ≃ Slot (singleOrder (n + 1)) :=
    Equiv.ofBijective pos ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, pos_surjective⟩
  have hi : Integrable (fun w : Slot (singleOrder (n + 1)) → T4 =>
      ∏ s : ↥Γ.greenEdges, G s (w s - w (nextSlot s.val))) := by
    rw [volume_pi, ← paperMeasure_eq_volume]
    have hp := (measurePreserving_piCongrLeft (fun _ : Slot (singleOrder (n + 1)) =>
      paperMeasure) e).symm
    apply (hp.integrable_comp_of_integrable
      (integrable_path (fun i => G (pathIndex Γ i)) (fun i => hG _))).congr
    filter_upwards with w
    rw [← Equiv.prod_comp (pathIndex Γ)]
    apply Finset.prod_congr rfl
    intro i _
    have hx : nextSlot (pathIndex Γ i).val = pos i.succ := by
      change nextSlot (pos i.castSucc) = pos i.succ
      simp [pos, nextSlot, singleOrder]
      rfl
    rw [hx]
    rfl
  obtain ⟨C, _, hC⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  unfold blockWeight
  simp_rw [etaProduct_eq_prod]
  apply hi.mul_bdd (c := ∏ _s ∈ Γ.etaReps, ε⁻¹ ^ dim * C)
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro s _
    exact ((ρ.measurable_etaEpsT4 ε).comp
      ((measurable_pi_apply s).sub (measurable_pi_apply (Γ.partner s)))).complex_ofReal
  · filter_upwards with w
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro s _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _)]
    exact hC he he' _

end

end Anderson4D.Prop36.Extract
