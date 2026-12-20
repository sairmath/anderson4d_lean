module

public import Anderson4D.Prop36.Asymp.MeanStep

@[expose] public section

/-!
# Initializing the reduction at the original deterministic integrand

Restoring the exterior points turns predecessor and target into the two
assembled coordinates of each edge. Permuting the extraction list
preserves both its exclusions and its product of differences.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open MeasureTheory Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {ps : List (Fin m × Fin m)}
    (x y : T4) (w : Fin m → T4)

private theorem prev_univ (j : Fin (m + 1)) :
    prev x w univ j.val = assemble x y w j.castSucc := by
  cases j using Fin.cases with
  | zero => simp [prev]
  | succ i =>
    rw [prev_eq x w (mem_univ i) (show i.val < i.succ.val from Nat.lt_succ_self _)
      (fun _ _ h => Nat.le_of_lt_succ h),
      show i.succ.castSucc = varIdx i from Fin.ext rfl, assemble_varIdx]

private theorem dest_univ (j : Fin (m + 1)) :
    dest y w j.val = assemble x y w j.succ := by
  by_cases h : j.val < m
  · rw [dest, dite_eq_left h, show j.succ = varIdx (⟨_, h⟩ : Fin m) from Fin.ext rfl,
      assemble_varIdx]
  · have hj : j.val = m := by omega
    rw [dest, dite_eq_right h, show j.succ = Fin.last (m + 1) by
      ext; simp [hj], assemble_last]

private theorem delta_eq :
    delta y w = diffFactor (assemble x y w) := by
  funext p
  unfold delta diffFactor
  rw [assemble_varIdx, assemble_varIdx,
    dest_univ x y w (⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩ : Fin (m + 1))]
  rfl

theorem active_start (ρ : SmoothCutoff) (hf : κ.IsFull) (hp : ps.Perm (extract κ))
    (ε : ℝ) :
    activeFn ρ κ univ ps (fun _ _ => greenFn) ε x y w =
      detIntegrand ρ ε m κ (assemble x y w) := by
  let f := edge x y w univ ps (fun _ _ => greenFn) ε
  have hchain : (∏ t ∈ targets (univ : Finset (Fin m)), f t) =
      ∏ j : Fin (m + 1), if j.val ∈ (extract κ).map (fun p => p.2.val + 1) then 1
        else greenFn (assemble x y w j.castSucc - assemble x y w j.succ) := by
    have he : (∏ t ∈ targets (univ : Finset (Fin m)), f t) =
        ∏ j : Fin (m + 1), f j.val := by
      rw [prod_targets, Fin.prod_univ_castSucc, mul_comm]
      rfl
    rw [he]
    apply prod_congr rfl
    intro j _
    unfold f edge
    simp only [(hp.map (fun p => p.2.val + 1)).mem_iff, prev_univ x y w j, dest_univ x y w j]
  rw [activeFn, detIntegrand, hchain, (hp.map (delta y w)).prod_eq, delta_eq x y w,
    PartialPairing.isFull_iff_pairSupport_eq_univ.mp hf, prod_filter]
  simp only [assemble_varIdx, covariances]

theorem contracts_original {ρ : SmoothCutoff} {Γ : Block m} {F : ℝ → T4 → ℝ}
    (hp : ps.Perm (extract (Γ.internal 0)))
    (hc : Contracts (residual ρ (Γ.internal 0) univ ps (fun _ _ => greenFn)) F) :
    Contracts (original ρ Γ) F := by
  intro ε a b K hi
  let e : ↥(univ : Finset (Fin m)) ≃ Fin m :=
    ⟨Subtype.val, fun i => ⟨i, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => T4) e
  have he : MeasurePreserving E (pointsMeasure _) (pointsMeasure _) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => paperMeasure) e
  have heq (v : ↥(univ : Finset (Fin m)) → T4) :
      original ρ Γ ε a b (E v) =
        residual ρ (Γ.internal 0) univ ps (fun _ _ => greenFn) ε a b v := by
    have hv : E v = pad univ v := by
      funext i
      rw [pad, dite_eq_left (mem_univ _)]
      simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e]
    rw [hv, residual, active_start _ _ _ _ (block_full Γ) hp]
    rfl
  rw [← he.integral_comp']
  simp_rw [heq]
  exact hc _ _ _ _ ((he.integrable_comp_of_integrable hi).congr
    (Filter.Eventually.of_forall fun v => congrArg (fun z : ℝ => K * (z : ℂ)) (heq v)))

end

end Anderson4D.Prop36.Extract.SingleChain
