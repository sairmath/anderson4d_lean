module

public import Anderson4D.Prop36.Extract.Reindex

@[expose] public section

/-!
# The internal path of a sparse block

The source index of a Green edge in the diagram corresponds to the
next slot in the target-indexed kernel family of the active chain.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open ChainDiagram Finset

variable {m n : ℕ} {B : Finset (Fin m)}

def inner {α : Type} (Γ : Block (n + 1)) (e : Fin (n + 1) ≃o ↥B)
    (H : Fin (m + 1) → α) (s : ↥Γ.greenEdges) :=
  H (e ((pathIndex Γ).symm s).succ).val.castSucc

theorem inner_prod (Γ : Block (n + 1)) (e : Fin (n + 1) ≃o ↥B)
    (H : Fin (m + 1) → Kernel) (v : Fin m → T4) (ε : ℝ) :
    (∏ i : Fin n, H (e i.succ).val.castSucc ε (v (e i.castSucc) - v (e i.succ))) =
      ∏ s : ↥Γ.greenEdges, inner Γ e H s ε (v (e s.val.2) - v (e (nextSlot s.val).2)) := by
  rw [← Equiv.prod_comp (pathIndex Γ)]
  apply prod_congr rfl
  intro i _
  have h : nextSlot (pathIndex Γ i).val = pos i.succ := by
    change nextSlot (pos i.castSucc) = pos i.succ
    simp [pos, nextSlot, singleOrder]
    rfl
  rw [h, inner, Equiv.symm_apply_apply]
  rfl

theorem sum_inner (Γ : Block (n + 1)) (e : Fin (n + 1) ≃o ↥B) (d : Fin (m + 1) → ℕ) :
    ∑ i ∈ B.image Fin.castSucc, d i =
      d (e 0).val.castSucc + ∑ s, inner Γ e d s := by
  rw [sum_image (fun i _ j _ h => Fin.castSucc_inj.mp h),
    sum_subtype B (fun _ => Iff.rfl), ← Equiv.sum_comp e.toEquiv,
    Fin.sum_univ_succ, ← Equiv.sum_comp (pathIndex Γ)]
  simp only [inner, Equiv.symm_apply_apply, OrderIso.coe_toEquiv]

def blockSlots (e : Fin (n + 1) ≃o ↥B) : Slot (singleOrder (n + 1)) ≃ ↥B where
  toFun s := e s.2
  invFun i := pos (e.symm i)
  left_inv s := by
    obtain ⟨i, rfl⟩ := pos_surjective s
    exact congrArg pos (e.symm_apply_apply i)
  right_inv i := e.apply_symm_apply i

theorem size_block (Γ : Block (n + 1)) (e : Fin (n + 1) ≃o ↥B) :
    #B = n + 1 ∧ 2 * ((n + 1) / 2) = n + 1 := by
  have h := Fintype.card_congr e.toEquiv
  have he := Γ.two_mul_card_etaReps
  rw [Fin.sum_univ_one, singleOrder] at he
  simp only [Fintype.card_fin, Fintype.card_coe] at h
  omega

end

end Anderson4D.Prop36.Extract
