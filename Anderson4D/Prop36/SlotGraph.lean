module

public import Anderson4D.Prop36.ConnectedBlocks
public import Anderson4D.Prop36.SlotCounts
public import Anderson4D.Prop36.ConnectedPower

@[expose] public section

/-!
# Power counting for the slot graph

Use one edge for every pair of consecutive slots and one for each
covariance. The run bounds give both power-counting inequalities. The
strict bound on the logarithmic exponent uses chain connectivity only
when the number of chains is at least three.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.ChainDiagram

noncomputable section

open Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

abbrev SlotEdge := ↥Γ.greenEdges ⊕ ↥Γ.etaReps

def edgeKind : Γ.SlotEdge → Bool := Sum.elim (fun _ => false) (fun _ => true)

def edgeSrc : Γ.SlotEdge → Slot m := Sum.elim Subtype.val Subtype.val

def edgeTgt : Γ.SlotEdge → Slot m :=
  Sum.elim (fun e => nextSlot e.val) (fun e => Γ.partner e.val)

theorem edges_ne (e : Γ.SlotEdge) : Γ.edgeSrc e ≠ Γ.edgeTgt e := by
  rcases e with ⟨⟨j, i⟩, h⟩ | ⟨s, _⟩
  · have hlt : i.val + 1 < m j := (mem_filter.mp h).2
    change (⟨j, i⟩ : Slot m) ≠ nextSlot ⟨j, i⟩
    simp [nextSlot, hlt, Fin.ext_iff]
  · exact (Γ.partner_ne s).symm

private theorem count_subtype {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #{i : ↥s | p i.val} = #(s.filter p) := by
  apply Finset.card_bij (fun i _ => i.val)
  · exact fun i hi => mem_filter.mpr ⟨i.property, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    exact ⟨⟨i, (mem_filter.mp hi).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩

theorem count_green (S : Finset (Slot m)) :
    gEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S = #(greenIn S) := by
  rw [gEdgesIn_eq, Finset.card_filter, Fintype.sum_sum_type]
  simp only [edgeKind, edgeSrc, edgeTgt, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false,
    false_and, ite_false, sum_const_zero, add_zero, true_and]
  rw [← Finset.card_filter]
  change #{e : {s // s ∈ Γ.greenEdges} | e.val ∈ S ∧ nextSlot e.val ∈ S} = _
  refine (count_subtype Γ.greenEdges
    (fun s => s ∈ S ∧ nextSlot s ∈ S)).trans ?_
  congr 1
  ext s
  simp [greenEdges, greenIn, and_left_comm]

theorem count_eta (S : Finset (Slot m)) :
    etaEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S = #(Γ.etaIn S) := by
  rw [etaEdgesIn_eq, Finset.card_filter, Fintype.sum_sum_type]
  simp only [edgeKind, edgeSrc, edgeTgt, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
    false_and, ite_false, sum_const_zero, zero_add, true_and]
  rw [← Finset.card_filter]
  change #{e : {s // s ∈ Γ.etaReps} | e.val ∈ S ∧ Γ.partner e.val ∈ S} = _
  exact count_subtype Γ.etaReps (fun s => s ∈ S ∧ Γ.partner s ∈ S)

theorem graph_UV (S : Finset (Slot m)) (h : 2 ≤ #S) :
    2 * gEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S < 4 * (#S - 1) := by
  rw [count_green]
  have := card_greenIn_lt (card_pos.mp (by omega : 0 < #S))
  omega

theorem graph_IR (ha : Γ.Admissible) (S : Finset (Slot m)) (h : 2 ≤ #S) :
    2 * gEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S +
      4 * etaEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S ≤ 4 * (#S - 1) := by
  rw [count_green, count_eta]
  exact Γ.slot_deficit ha h

theorem card_greenEdges (hm : ∀ i, 1 ≤ m i) : #Γ.greenEdges + r = ∑ i, m i := by
  rw [greenEdges, Finset.card_filter, Fintype.sum_sigma]
  have hr : r = ∑ _i : Fin r, 1 := by simp
  conv_lhs => rhs; rw [hr]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin (m i), if j.val + 1 < m i then 1 else 0) + 1 = m i
  rw [← Finset.card_filter]
  let e : Fin (m i) := ⟨m i - 1, by have := hm i; omega⟩
  have he : univ.filter (fun j : Fin (m i) => j.val + 1 < m i) = univ.erase e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff, e]
    omega
  rw [he, card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]

theorem green_edge_count :
    #{e | Γ.edgeKind e = false} = #Γ.greenEdges := by
  have h := Γ.count_green univ
  rw [gEdgesIn_eq] at h
  simpa [greenIn, greenEdges] using h

theorem eta_edge_count :
    #{e | Γ.edgeKind e = true} = #Γ.etaReps := by
  simpa [etaEdgesIn_eq, etaIn] using Γ.count_eta univ

theorem graph_connected (hm : ∀ i, 1 ≤ m i) (hc : Γ.Connected)
    (f : Slot m → Bool) (hf : ∀ e, f (Γ.edgeSrc e) = f (Γ.edgeTgt e)) :
    ∀ s t, f s = f t := by
  let g (j : Fin r) := f ⟨j, ⟨0, hm j⟩⟩
  have hg (s : Slot m) : f s = g s.1 := by
    rcases s with ⟨j, i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := hf (.inl ⟨⟨j, ⟨i, by omega⟩⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
      change f ⟨j, ⟨i, _⟩⟩ = f (nextSlot ⟨j, ⟨i, _⟩⟩) at h
      simp only [nextSlot, hi, dite_true] at h
      exact h.symm.trans (ih (by omega))
  have hp (s : Slot m) : g (Γ.partner s).1 = g s.1 := by
    rw [← hg, ← hg]
    rcases Γ.etaReps_cases s with h|h
    · exact (hf (.inr ⟨s, h⟩)).symm
    · exact (hf (.inr ⟨_, h⟩)).trans (congrArg f (Γ.partner_partner s))
  exact fun s t => (hg s).trans ((hc g hp _ _).trans (hg t).symm)

private theorem green_pos (hm : ∀ i, 1 ≤ m i) (hc : Γ.Connected) (hr : 3 ≤ r) :
    0 < #Γ.greenEdges := by
  have hn : 3 ≤ Fintype.card (Slot m) := by
    have := Γ.card_greenEdges hm
    simp only [Slot, Fintype.card_sigma, Fintype.card_fin]
    omega
  obtain ⟨s⟩ : Nonempty (Slot m) := Fintype.card_pos_iff.mp (by omega)
  by_contra! hz
  let f := fun t => decide (t = s ∨ Γ.partner t = s)
  have hf (e : Γ.SlotEdge) : f (Γ.edgeSrc e) = f (Γ.edgeTgt e) := by
    rcases e with e|e
    · exact (not_lt.mpr hz (card_pos.mpr ⟨_, e.property⟩)).elim
    · change f e.val = f (Γ.partner e.val)
      simp [f, partner_partner, Bool.or_comm]
  have hall : (univ : Finset (Slot m)) ⊆ {s, Γ.partner s} := by
    intro t _
    have ht : t = s ∨ Γ.partner t = s := by
      simpa [f] using Γ.graph_connected hm hc f hf t s
    rw [mem_insert, mem_singleton]
    exact ht.imp_right fun h => (Γ.partner_partner t).symm.trans (congrArg Γ.partner h)
  have hcard := (card_le_card hall).trans (card_insert_le _ _)
  rw [card_univ, card_singleton] at hcard
  omega

/-- V4 on admissible connected blocks of three or more chains. -/
theorem strict_log_deficit (hm : ∀ i, 1 ≤ m i) (hc : Γ.Connected) (hr : 3 ≤ r) :
    2 * zmax₂ Γ.edgeKind Γ.edgeSrc Γ.edgeTgt < (∑ i, m i) - r := by
  have hg := Γ.card_greenEdges hm
  have ha := Γ.two_mul_card_etaReps
  have he : ∃ e, Γ.edgeKind e = true := by
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < #Γ.etaReps)
    exact ⟨.inr ⟨s, hs⟩, rfl⟩
  rw [show (∑ i, m i) - r = #Γ.greenEdges by omega, ← Γ.green_edge_count]
  apply two_mul_zmax₂_lt he (Γ.graph_connected hm hc)
  · rw [green_edge_count]
    exact Γ.green_pos hm hc hr
  · rw [green_edge_count, eta_edge_count]
    simp only [Slot, Fintype.card_sigma, Fintype.card_fin]
    omega

end

end Anderson4D.Prop36.ChainDiagram
