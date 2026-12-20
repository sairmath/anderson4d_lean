module

public import Anderson4D.Prop36.Extract.Step
public import Anderson4D.Prop36.Extract.Degree
public import Anderson4D.DetParametrix.Core.ReductionIteration

@[expose] public section

/-!
# Integrating all extracted blocks of a chain

The final carrier is exactly the one produced by the selector. The
identity holds at every fixed pair of external points where the original
slot integral is absolutely convergent. Serial blocks need no hypothesis
on nested spatial kernels.
-/

set_option warningAsError true
set_option maxHeartbeats 1400000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {A R : Finset (Fin m)}
    {l : List (Fin m × Fin m)} {ρ : SmoothCutoff}

theorem Plan.reduce (ht : Plan κ A l R) (hc : Closed κ A) (hi : Increasing l) (hr : Ready A l)
    {d : Fin (m + 1) → ℕ} {H : Fin (m + 1) → Kernel} (hb : Budget ρ A l d H) :
    ∃ d' H', Budget ρ R [] d' H' ∧
      ∀ (ε : ℝ) (x y : T4) (D : (Fin m → T4) → ℂ), OnSlots R D →
        Transfer (tested ρ ε κ A H l x y D) (tested ρ ε κ R H' [] x y D) := by
  induction ht generalizing d H with
  | nil => exact ⟨_, _, hb, fun _ _ _ _ _ hf => ⟨hf, rfl⟩⟩
  | @step A p l R hp ht ih =>
    have hn : 2 ≤ #(trace A p) := hp.valid.two_le_card
    obtain ⟨n, hsize⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #(trace A p) ≠ 0)
    let e := (trace A p).orderIsoOfFin hsize
    obtain ⟨Γ, hg, he⟩ := hp.reindex e
    have hk : p.2.succ ∈ live (A \ trace A p) :=
      stays (p := p) (q := p) le_rfl (hr p (by simp))
    obtain ⟨d', H', hb', h⟩ := ih (hc.remove hp) (List.pairwise_cons.mp hi).2
      (hr.tail hi) (hb.step hp hi hk e Γ hg)
    exact ⟨d', H', hb', fun ε x y D hd =>
      (transfer_step ρ ε x y hc hp ht hi hr H e Γ he hd).trans (h ε x y D hd)⟩

def Available (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) : Prop :=
  Physical ρ ∨ Serial (extract κ)

theorem reduce_chain (ha : Available ρ κ) :
    ∃ d H, Budget ρ (finalActive κ) [] d H ∧
      ∀ (ε : ℝ) (x y : T4) (D : (Fin m → T4) → ℂ), OnSlots (finalActive κ) D →
        Transfer (fun v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ) * D v)
          (tested ρ ε κ (finalActive κ) H [] x y D) := by
  obtain ⟨l, hl, ht, hi⟩ := schedule κ
  have hs : Physical ρ ∨ Serial l :=
    ha.imp_right fun h p hp q hq => h p (hl.mem_iff.mpr hp) q (hl.mem_iff.mpr hq)
  have hr : Ready univ l := fun _ _ => by simp
  obtain ⟨d, H, hb, h⟩ := ht.reduce (fun _ _ => mem_univ _) hi hr (Budget.start hs)
  refine ⟨d, H, hb, fun ε x y D hd => Transfer.trans ?_ (h ε x y D hd)⟩
  intro hf
  unfold tested
  simpa only [initial ρ ε x y _ hl] using
    start_pad (fun v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ) * D v) hf

theorem finalActive_lt (h : extract κ ≠ []) : #(finalActive κ) < m := by
  have he := extract_reduction_budget κ
  have hl := List.length_pos_iff.mpr h
  omega

end

end Anderson4D.Prop36.Extract
