module

public import Anderson4D.DetParametrix.Core.ReductionIteration

@[expose] public section

/-!
# Scheduling the actual extraction of a full pairing

Intervals can be processed by increasing right endpoint. An adjacent
inversion consists of disjoint intervals, so swapping them keeps the
same two primitive traces and the same residual carrier. In this order
the slot just after each block is still present.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract.SingleChain

open Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {p q : Fin m × Fin m} {ps : List (Fin m × Fin m)}

/-- The trace removed at an extraction, with no reference to its priority. -/
structure Step (κ : PartialPairing (Fin m)) (A : Finset (Fin m))
    (p : Fin m × Fin m) : Prop where
  paired : IsRelFullyPaired κ A p.1 p.2
  primitive : ∀ i j, IsRelFullyPaired κ (relIcc A p.1 p.2) i j →
    relIcc (relIcc A p.1 p.2) i j = relIcc A p.1 p.2

theorem Step.selected (h : ∃ a b, IsRelFullyPaired κ A a b) : Step κ A (selectRel κ A h) := by
  refine ⟨selectRel_isRelFullyPaired _ _ _, ?_⟩
  generalize hp : selectRel κ A h = s
  intro i j hij
  obtain ⟨hi, hl, _⟩ := mem_relIcc.mp hij.left_mem
  obtain ⟨hj, _, hr⟩ := mem_relIcc.mp hij.right_mem
  have he : relIcc (relIcc A s.1 s.2) i j = relIcc A i j := by
    ext x
    simp only [mem_relIcc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hl.trans h.2.1, h.2.2.trans hr⟩, h.2⟩⟩
  have hm : IsRelFullyPaired κ A i j :=
    ⟨hi, hj, hij.le, he ▸ hij.isFullyPairedOn⟩
  apply eq_of_subset_of_card_le (relIcc_subset_active _ _ _)
  rw [he, ← hp]
  exact selectRel_card_le h hm

/-- A complete sequence of primitive removals. -/
def Plan (κ : PartialPairing (Fin m)) (A : Finset (Fin m)) :
    List (Fin m × Fin m) → Prop
  | [] => A = ∅
  | p :: ps => Step κ A p ∧ Plan κ (A \ relIcc A p.1 p.2) ps

private theorem plan_aux (κ : PartialPairing (Fin m)) (fuel : ℕ) (A : Finset (Fin m))
    (he : (extractAuxS κ fuel A).2 = ∅) : Plan κ A (extractAux κ fuel A) := by
  induction fuel generalizing A with
  | zero => exact he
  | succ t ih =>
    by_cases h : ∃ a b, IsRelFullyPaired κ A a b
    · rw [extractAuxS_succ_pos t h] at he
      rw [extractAux_succ_pos t h]
      exact ⟨Step.selected h, ih _ he⟩
    · rw [extractAuxS_succ_neg t h] at he
      rw [extractAux_succ_neg t h]
      exact he

theorem plan_extract (hf : κ.IsFull) : Plan κ univ (extract κ) :=
  plan_aux κ m univ (finalActive_eq_empty_of_full hf)

private theorem Step.transfer {B : Finset (Fin m)} (hp : Step κ A p)
    (he : relIcc A p.1 p.2 = relIcc B p.1 p.2) : Step κ B p := by
  have hl := hp.paired.left_mem_relIcc
  have hr := hp.paired.right_mem_relIcc
  rw [he] at hl hr
  refine ⟨⟨(mem_relIcc.mp hl).1, (mem_relIcc.mp hr).1, hp.paired.le, ?_⟩, ?_⟩
  · rw [← he]
    exact hp.paired.isFullyPairedOn
  · rw [← he]
    exact hp.primitive

theorem Plan.swap (h : Plan κ A (p :: q :: ps)) (hlt : q.2 ≤ p.2) :
    Plan κ A (q :: p :: ps) := by
  obtain ⟨hp, hq, ht⟩ := h
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hq.paired.right_mem
  have hqp : q.2 < p.1 := lt_of_not_ge fun he => hb (mem_relIcc.mpr ⟨ha, he, hlt⟩)
  have he : relIcc (A \ relIcc A p.1 p.2) q.1 q.2 = relIcc A q.1 q.2 := by
    ext i
    simp only [mem_relIcc, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun hh => (h.2.2.trans_lt hqp).not_ge hh.2.1⟩, h.2⟩⟩
  have he' : relIcc (A \ relIcc A q.1 q.2) p.1 p.2 = relIcc A p.1 p.2 := by
    ext i
    simp only [mem_relIcc, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun hh => (hqp.trans_le h.2.1).not_ge hh.2.2⟩, h.2⟩⟩
  refine ⟨hq.transfer he, hp.transfer he'.symm, ?_⟩
  rw [he] at ht
  rw [he', sdiff_sdiff_comm]
  exact ht

private abbrev byRight (p q : Fin m × Fin m) := p.2 ≤ q.2

private theorem Plan.insert (h : Plan κ A (p :: ps)) :
    Plan κ A (ps.orderedInsert byRight p) := by
  induction ps generalizing A with
  | nil => rwa [List.orderedInsert_nil]
  | cons q ps ih =>
    rw [List.orderedInsert_cons]
    split
    · exact h
    · have hs := h.swap (le_of_not_ge ‹¬ byRight p q›)
      exact ⟨hs.1, ih hs.2⟩

private theorem Plan.sort (h : Plan κ A ps) : Plan κ A (ps.insertionSort byRight) := by
  induction ps generalizing A with
  | nil => rwa [List.insertionSort_nil]
  | cons p ps ih =>
    rw [List.insertionSort_cons]
    exact Plan.insert (p := p) (ps := ps.insertionSort byRight) ⟨h.1, ih h.2⟩

/-- The new order still removes exactly the entire carrier. -/
theorem ordered_plan (hf : κ.IsFull) :
    ∃ ps, ps.Perm (extract κ) ∧ Plan κ univ ps ∧
      ps.Pairwise (fun p q => p.2 < q.2) := by
  let ps := (extract κ).insertionSort byRight
  have hp : ps.Perm (extract κ) := List.perm_insertionSort byRight _
  refine ⟨ps, hp, (plan_extract hf).sort, ?_⟩
  have hn : ps.Pairwise (fun p q => p.2 ≠ q.2) :=
    List.pairwise_map.mp ((hp.map Prod.snd).nodup_iff.mpr (extract_map_snd_nodup κ))
  let _ : Std.Total (@byRight m) := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans _ (@byRight m) := ⟨fun _ _ _ => le_trans⟩
  have hl : ps.Pairwise byRight := List.pairwise_insertionSort byRight _
  exact hl.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) hn

end Anderson4D.Prop36.Extract.SingleChain
