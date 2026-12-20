module

public import Anderson4D.Prop36.Extract.Factor
public import Anderson4D.Prop36.Extract.Marginal

@[expose] public section

/-!
# Exact contraction of one live interval

An arbitrary test on the final slots passes through every integration.
Integrability is inherited from the original integrand at each step.
-/

set_option warningAsError true
set_option maxHeartbeats 1400000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A R : Finset (Fin m)}
    {l : List (Fin m × Fin m)} {p : Fin m × Fin m}

theorem Plan.subset (h : Plan κ A l R) : R ⊆ A := by
  induction h with
  | nil => exact Subset.rfl
  | step _ _ ih => exact Subset.trans ih sdiff_subset

def tested (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin m))
    (A : Finset (Fin m)) (H : Fin (m + 1) → Kernel) (l : List (Fin m × Fin m))
    (x y : T4) (D : (Fin m → T4) → ℂ) (u : ↥A → T4) : ℂ :=
  weight ρ ε κ A H l l x y (pad A u) * D (pad A u)

def OnSlots (R : Finset (Fin m)) (D : (Fin m → T4) → ℂ) : Prop :=
  ∀ v w, (∀ i ∈ R, v i = w i) → D v = D w

def Transfer {I J : Type} [Fintype I] [Fintype J] (f : (I → T4) → ℂ) (g : (J → T4) → ℂ) :=
  Integrable f (pointsMeasure I) → Integrable g (pointsMeasure J) ∧
    (∫ v, f v ∂pointsMeasure I) = ∫ v, g v ∂pointsMeasure J

theorem Transfer.trans {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {f : (I → T4) → ℂ} {g : (J → T4) → ℂ} {h : (K → T4) → ℂ}
    (h₁ : Transfer f g) (h₂ : Transfer g h) : Transfer f h :=
  fun hf => ⟨(h₂ (h₁ hf).1).1, (h₁ hf).2.trans (h₂ (h₁ hf).1).2⟩

theorem transfer_step (ρ : SmoothCutoff) (ε : ℝ) (x y : T4)
    (hc : Closed κ A) (hp : Piece κ A p) (ht : Plan κ (A \ trace A p) l R)
    (hi : Increasing (p :: l)) (hr : Ready A (p :: l))
    (H : Fin (m + 1) → Kernel) (e : Fin (n + 1) ≃o ↥(trace A p))
    (Γ : Block (n + 1)) (he : ∀ i, (e (Γ.internal 0 i)).val = κ (e i))
    {D : (Fin m → T4) → ℂ} (hd : OnSlots R D) :
    Transfer (tested ρ ε κ A H (p :: l) x y D)
      (tested ρ ε κ (A \ trace A p) (Function.update H p.2.succ
        (contract ρ Γ (H p.1.castSucc) (inner Γ e H))) l x y D) := by
  intro hf
  let B := A \ trace A p
  have hs : trace A p ⊆ A := relIcc_subset_active _ _ _
  have hk : p.2.succ ∈ live B := stays (p := p) (q := p) le_rfl (hr p (by simp))
  let P := blockWeight Γ ρ ε (fun s => inner Γ e H s ε)
  let F := fun (w : Slot (singleOrder (n + 1)) → T4) (u : ↥B → T4) =>
    H p.1.castSucc ε (prev B x (pad B u) p.2.succ - w (pos 0)) *
    defect P (pos 0) (pos (Fin.last n)) (target y (pad B u) p.2.succ) w *
    (weight ρ ε κ B H (p :: l) l x y (pad B u) * D (pad B u))
  apply marginal hs (blockSlots e)
    (fun v => weight ρ ε κ A H (p :: l) (p :: l) x y v * D v) hf F
  · intro u
    let v := pad A u
    let w := pad B (fun i => v i)
    have hw : ∀ i ∈ B, v i = w i := fun i hi => (pad_eq (fun j : ↥B => v j) hi).symm
    have hv := weight_congr ρ ε x y v hw (hc.remove hp) ht (hr.tail hi) H (p :: l)
    have hd' := hd v w fun i h => hw i (ht.subset h)
    change weight ρ ε κ A H (p :: l) (p :: l) x y v * D v = _
    rw [factor_weight ρ ε x y v H hp hi hk e Γ he, prev_congr x v hw, target_congr y v hw hk,
      hv, hd', mul_assoc]
    simp only [F, blockSlots, Equiv.coe_fn_mk, pos, (hp.ends e).1]
    rfl
  · intro u
    simp only [F, tested, integral_mul_const]
    rw [pointsMeasure, paperMeasure_eq_volume, ← volume_pi,
      insertBlock_at (blockWeight_translate Γ ρ ε _), restore ρ ε x y (pad B u) H hi hk,
      mul_assoc]
    rfl

end

end Anderson4D.Prop36.Extract
