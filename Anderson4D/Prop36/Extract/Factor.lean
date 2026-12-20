module

public import Anderson4D.Prop36.Extract.State

@[expose] public section

/-!
# Factoring out one primitive interval

The common factor has the outgoing edge masked and the corresponding
difference removed. The block integral restores this edge with the
contracted kernel.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset ChainDiagram

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {l : List (Fin m × Fin m)} {p : Fin m × Fin m}

variable (ρ : SmoothCutoff) (ε : ℝ) (x y : T4) (v : Fin m → T4)
  (H : Fin (m + 1) → Kernel)

theorem restore (hi : Increasing (p :: l)) (ht : p.2.succ ∈ live A) (K : Kernel) :
    weight ρ ε κ A (Function.update H p.2.succ K) l l x y v =
      K ε (prev A x v p.2.succ - target y v p.2.succ) *
        weight ρ ε κ A H (p :: l) l x y v := by
  have hn : p.2.succ.val ∉ mask l := by
    rintro h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    exact (List.pairwise_cons.mp hi).1 q hq |>.ne
      (Fin.ext (Nat.succ.inj he).symm)
  unfold weight
  rw [← mul_assoc, ← mul_assoc]
  congr 2
  rw [← mul_prod_erase _ _ ht]
  conv_rhs => rhs; rw [← mul_prod_erase _ _ ht]
  have hm : p.2.succ.val ∈ mask (p :: l) := by simp [mask]
  rw [ite_eq_right hn, edge, Function.update_self, ite_eq_left hm, one_mul]
  congr 1
  apply prod_congr rfl
  intro i hi'
  have hne := (mem_erase.mp hi').1
  have hv : i.val ≠ p.2.val + 1 := fun h => hne (Fin.ext h)
  simp only [mask, List.map_cons, List.mem_cons, hv, false_or, edge,
    Function.update_of_ne hne]

variable (hp : Piece κ A p) (hi : Increasing (p :: l)) (ht : p.2.succ ∈ live (A \ trace A p))
    (e : Fin (n + 1) ≃o ↥(trace A p)) (Γ : Block (n + 1))

include hp hi ht in
theorem split_edges :
    (∏ k ∈ live A, if k.val ∈ mask (p :: l) then 1 else edge A H ε x y v k) =
      H p.1.castSucc ε (prev (A \ trace A p) x v p.2.succ - v p.1) *
      (∏ s : ↥Γ.greenEdges, inner Γ e H s ε (v (e s.val.2) - v (e (nextSlot s.val).2))) *
      ∏ k ∈ live (A \ trace A p), if k.val ∈ mask (p :: l) then 1
        else edge (A \ trace A p) H ε x y v k := by
  have hs : trace A p ⊆ A := relIcc_subset_active _ _ _
  rw [live_split hs, prod_union live_disjoint]
  congr 1
  · rw [prod_image (fun i _ j _ h => Fin.castSucc_inj.mp h),
      prod_subtype (trace A p) (fun _ => Iff.rfl), ← Equiv.prod_comp e.toEquiv]
    have hn (i) : (e i).val.castSucc.val ∉ mask (p :: l) := by
      intro h
      obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      have hl : p.2 ≤ q.2 := by
        rcases List.mem_cons.mp hq with rfl|hq
        · exact le_rfl
        exact ((List.pairwise_cons.mp hi).1 q hq).le
      have hh := (mem_relIcc.mp (e i).property).2.2.trans hl
      exact Nat.not_succ_le_self _ (he.le.trans hh)
    simp only [OrderIso.coe_toEquiv, hn, ite_false]
    rw [Fin.prod_univ_succ, ← inner_prod Γ e H v ε, (hp.ends e).1, edge, target_cast,
      prev_first x v hp.valid.le]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [edge, target_cast, prev_inside x v e i]
  · apply prod_congr rfl
    intro k hk
    split
    · rfl
    next h =>
      have hne : k ≠ p.2.succ := by rintro rfl; exact h (by simp [mask])
      rw [edge, edge, prev_tail x v ht k hk hne]

include hp hi ht in
theorem factor_weight (he : ∀ i, (e (Γ.internal 0 i)).val = κ (e i)) :
    weight ρ ε κ A H (p :: l) (p :: l) x y v =
      H p.1.castSucc ε (prev (A \ trace A p) x v p.2.succ - v p.1) *
      defect (blockWeight Γ ρ ε (fun s => inner Γ e H s ε))
        (pos 0) (pos (Fin.last n)) (target y v p.2.succ) (fun s => v (e s.2)) *
      weight ρ ε κ (A \ trace A p) H (p :: l) l x y v := by
  have hs : trace A p ⊆ A := relIcc_subset_active _ _ _
  unfold weight
  rw [split_edges ε x y v H hp hi ht e Γ, List.map_cons, List.prod_cons,
    ← prod_sdiff (f := cov ρ ε κ v) hs, cov_block ρ ε v e Γ he]
  simp only [defect, pos, (hp.ends e).1, (hp.ends e).2, jump, blockWeight]
  ring

end

end Anderson4D.Prop36.Extract
