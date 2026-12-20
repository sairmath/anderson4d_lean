module

public import Anderson4D.Prop36.Asymp.SlotCounts
public import Anderson4D.Prop36.PowerCountingTwoKind

@[expose] public section

/-!
# The two-kind power counting graph of a chain diagram

Keep the slots distinct and use one η-edge for each matched pair, including
same-chain pairs. This gives the graph on which single linkage is performed.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

abbrev SlotEdge := ↥Γ.greenEdges ⊕ ↥Γ.vertices

def slotKind : SlotEdge Γ → Bool := Sum.elim (fun _ => false) (fun _ => true)

def slotSrc : SlotEdge Γ → Slot m := Sum.elim Subtype.val Subtype.val

def slotTgt : SlotEdge Γ → Slot m :=
  Sum.elim (fun s => nextSlot s.val) (fun s => Γ.partner s.val)

lemma slot_ne : ∀ e, slotSrc Γ e ≠ slotTgt Γ e := by
  rintro (⟨s, hs⟩ | ⟨s, _⟩)
  · change s ≠ nextSlot s
    rw [nextSlot, dite_eq_left (mem_filter.mp hs).2]
    intro he
    exact Nat.ne_of_lt (Nat.lt_succ_self s.2.val) (congrArg (fun t : Slot m => t.2.val) he)
  · exact (Γ.partner_ne s).symm

lemma slot_gEdgesIn (S : Finset (Slot m)) :
    gEdgesIn (slotKind Γ) (slotSrc Γ) (slotTgt Γ) S = (slotGreens Γ S).card := by
  rw [gEdgesIn_eq, card_filter, Fintype.sum_sum_type, slotGreens, card_filter]
  simp only [slotKind, slotSrc, slotTgt, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false,
    false_and, true_and, ite_false, sum_const_zero, add_zero]
  exact sum_coe_sort Γ.greenEdges (fun s => if s ∈ S ∧ nextSlot s ∈ S then (1 : ℕ) else 0)

lemma slot_etaEdgesIn (S : Finset (Slot m)) :
    etaEdgesIn (slotKind Γ) (slotSrc Γ) (slotTgt Γ) S = (slotPairs Γ S).card := by
  rw [etaEdgesIn_eq, card_filter, Fintype.sum_sum_type, slotPairs, card_filter]
  simp only [slotKind, slotSrc, slotTgt, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
    false_and, true_and, ite_false, sum_const_zero, zero_add]
  exact sum_coe_sort Γ.vertices (fun s => if s ∈ S ∧ Γ.partner s ∈ S then (1 : ℕ) else 0)

theorem slotGraph_uv (S : Finset (Slot m)) (hs : 2 ≤ S.card) :
    2 * gEdgesIn (slotKind Γ) (slotSrc Γ) (slotTgt Γ) S < 4 * (S.card - 1) := by
  rw [slot_gEdgesIn]
  exact slot_uv Γ hs

theorem slotGraph_ir (hΓ : Γ.Admissible) (S : Finset (Slot m)) (hs : 2 ≤ S.card) :
    2 * gEdgesIn (slotKind Γ) (slotSrc Γ) (slotTgt Γ) S +
      4 * etaEdgesIn (slotKind Γ) (slotSrc Γ) (slotTgt Γ) S ≤ 4 * (S.card - 1) := by
  rw [slot_gEdgesIn, slot_etaEdgesIn]
  exact slot_ir Γ hΓ hs

noncomputable abbrev slotExponent := zmax₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ)

end Anderson4D.Prop36
