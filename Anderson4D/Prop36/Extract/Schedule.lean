module

public import Anderson4D.Prop36.Extract.Budget

@[expose] public section

/-!
# Scheduling contractions from left to right

The extraction selector orders the blocks by size. The closed formula
points each difference at the original successor of its right endpoint.
Sorting by that endpoint keeps this successor live. Only disjoint steps
are exchanged, preserving the actual sparse blocks and their pairings.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

open Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {A B R : Finset (Fin m)}
  {p q : Fin m × Fin m} {l : List (Fin m × Fin m)}

def trace (A : Finset (Fin m)) (p : Fin m × Fin m) := relIcc A p.1 p.2

structure Piece (κ : PartialPairing (Fin m)) (A : Finset (Fin m))
    (p : Fin m × Fin m) : Prop where
  valid : IsRelFullyPaired κ A p.1 p.2
  primitive : ∀ a b, IsRelFullyPaired κ (trace A p) a b →
    relIcc (trace A p) a b = trace A p

theorem Piece.selected (h : ∃ a b, IsRelFullyPaired κ A a b) :
    Piece κ A (selectRel κ A h) := by
  refine ⟨selectRel_isRelFullyPaired κ A h, ?_⟩
  intro a b hab
  have he : relIcc (trace A (selectRel κ A h)) a b = relIcc A a b := by
    have ha := (mem_relIcc.mp hab.left_mem).2
    have hb := (mem_relIcc.mp hab.right_mem).2
    ext i
    simp only [trace, mem_relIcc]
    exact ⟨fun hi => ⟨hi.1.1, hi.2⟩, fun hi =>
      ⟨⟨hi.1, ha.1.trans hi.2.1, hi.2.2.trans hb.2⟩, hi.2⟩⟩
  apply eq_of_subset_of_card_le (relIcc_subset_active _ _ _)
  rw [he]
  exact selectRel_card_le h (a := a) (b := b)
    ⟨(mem_relIcc.mp hab.left_mem).1, (mem_relIcc.mp hab.right_mem).1, hab.le,
      he ▸ hab.isFullyPairedOn⟩

theorem Piece.transfer (hp : Piece κ A p) (he : trace B p = trace A p) : Piece κ B p := by
  have ha : p.1 ∈ trace B p := he.symm ▸ hp.valid.left_mem_relIcc
  have hb : p.2 ∈ trace B p := he.symm ▸ hp.valid.right_mem_relIcc
  refine ⟨⟨(mem_relIcc.mp ha).1, (mem_relIcc.mp hb).1, hp.valid.le, ?_⟩, ?_⟩
  · change IsFullyPairedOn κ (trace B p)
    rw [he]
    exact hp.valid.isFullyPairedOn
  · rw [he]
    exact hp.primitive

inductive Plan (κ : PartialPairing (Fin m)) :
    Finset (Fin m) → List (Fin m × Fin m) → Finset (Fin m) → Prop
  | nil (A : Finset (Fin m)) : Plan κ A [] A
  | step {A : Finset (Fin m)} {p : Fin m × Fin m} {l : List (Fin m × Fin m)}
      {R : Finset (Fin m)} : Piece κ A p → Plan κ (A \ trace A p) l R → Plan κ A (p :: l) R

theorem plan_aux (κ : PartialPairing (Fin m)) (n : ℕ) (A : Finset (Fin m)) :
    Plan κ A (extractAux κ n A) (extractAuxS κ n A).2 := by
  induction n generalizing A with
  | zero => exact .nil _
  | succ n ih =>
    by_cases h : ∃ a b, IsRelFullyPaired κ A a b
    · rw [extractAux_succ_pos n h, extractAuxS_succ_pos n h]
      exact .step (.selected h) (ih _)
    · rw [extractAux_succ_neg n h, extractAuxS_succ_neg n h]
      exact .nil _

private theorem commute (hp : Piece κ A p) (hq : Piece κ (A \ trace A p) q)
    (hle : q.2 ≤ p.2) :
    Piece κ A q ∧ Piece κ (A \ trace A q) p ∧
    (A \ trace A p) \ trace (A \ trace A p) q =
      (A \ trace A q) \ trace (A \ trace A q) p := by
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hq.valid.right_mem
  have hlt : q.2 < p.1 := lt_of_not_ge fun h => hn (mem_relIcc.mpr ⟨ha, h, hle⟩)
  have he : trace (A \ trace A p) q = trace A q := by
    ext i
    simp only [trace, mem_relIcc, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun hn => (not_le.mpr hlt) (hn.2.1.trans h.2.2)⟩, h.2⟩⟩
  have hf : trace (A \ trace A q) p = trace A p := by
    ext i
    simp only [trace, mem_relIcc, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun hn => (not_le.mpr hlt) (h.2.1.trans hn.2.2)⟩, h.2⟩⟩
  refine ⟨hq.transfer he.symm, hp.transfer hf, ?_⟩
  rw [he, hf, sdiff_sdiff_left, sdiff_sdiff_left, union_comm]

abbrev Increasing (l : List (Fin m × Fin m)) := l.Pairwise (fun p q => p.2 < q.2)

private theorem insert_step (hp : Piece κ A p) (ht : Plan κ (A \ trace A p) l R)
    (hl : Increasing l) :
    ∃ u, (p :: l).Perm u ∧ Plan κ A u R ∧ Increasing u := by
  induction l generalizing A with
  | nil => exact ⟨_, .refl _, .step hp ht, by simp [Increasing]⟩
  | cons q l ih =>
    obtain ⟨hql, hl⟩ := List.pairwise_cons.mp hl
    rcases lt_or_ge p.2 q.2 with h|h
    · exact ⟨_, .refl _, .step hp ht, List.pairwise_cons.mpr
        ⟨fun r hr => (List.mem_cons.mp hr).elim (fun e => e.symm ▸ h)
          (fun hr => h.trans (hql r hr)), List.pairwise_cons.mpr ⟨hql, hl⟩⟩⟩
    cases ht with
    | step hq ht =>
      obtain ⟨hq', hp', he⟩ := commute hp hq h
      have hne : q.2 ≠ p.2 := by
        intro heq
        have hz := (mem_sdiff.mp hq.valid.right_mem).2
        rw [heq] at hz
        exact hz hp.valid.right_mem_relIcc
      rw [he] at ht
      obtain ⟨u, hu, hplan, hinc⟩ := ih hp' ht hl
      refine ⟨q :: u, (List.Perm.swap q p l).trans (hu.cons q), .step hq' hplan,
        List.pairwise_cons.mpr ⟨?_, hinc⟩⟩
      intro r hr
      rcases List.mem_cons.mp (hu.mem_iff.mpr hr) with rfl|hr
      · exact lt_of_le_of_ne h hne
      · exact hql r hr

theorem Plan.sort (h : Plan κ A l R) :
    ∃ u, l.Perm u ∧ Plan κ A u R ∧ Increasing u := by
  induction h with
  | nil => exact ⟨[], .refl _, .nil _, .nil⟩
  | @step A p l R hp _ ih =>
    obtain ⟨u, hu, ht, hl⟩ := ih
    obtain ⟨v, hv, hplan, hi⟩ := insert_step hp ht hl
    exact ⟨v, (hu.cons p).trans hv, hplan, hi⟩

theorem schedule (κ : PartialPairing (Fin m)) :
    ∃ u, (extract κ).Perm u ∧ Plan κ univ u (finalActive κ) ∧ Increasing u :=
  (plan_aux κ m univ).sort

end Anderson4D.Prop36.Extract
