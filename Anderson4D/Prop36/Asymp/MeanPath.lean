module

public import Anderson4D.Prop36.Asymp.MeanTrace

@[expose] public section

/-!
# Neighboring points in the path of active slots

An edge is indexed by its target, with index m for the right external
point. Removing a trace changes the predecessor of just one surviving
target, namely the point immediately after the trace.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {p : Fin m × Fin m} {ps : List (Fin m × Fin m)}

abbrev traceOf (A : Finset (Fin m)) (p : Fin m × Fin m) := relIcc A p.1 p.2
abbrev restOf (A : Finset (Fin m)) (p : Fin m × Fin m) := A \ traceOf A p

def targets (A : Finset (Fin m)) : Finset ℕ := insert m (A.image Fin.val)

@[simp] lemma mem_targets {t : ℕ} :
    t ∈ targets A ↔ t = m ∨ ∃ i ∈ A, i.val = t := by simp [targets]

def dest (y : T4) (w : Fin m → T4) (t : ℕ) := if h : t < m then w ⟨t, h⟩ else y

@[simp] theorem dest_val (y : T4) (w : Fin m → T4) (i : Fin m) :
    dest y w i.val = w i := by simp [dest]

def prev (x : T4) (w : Fin m → T4) (A : Finset (Fin m)) (t : ℕ) : T4 :=
  if h : (A.filter (fun i => i.val < t)).Nonempty then
    w ((A.filter (fun i => i.val < t)).max' h)
  else x

theorem prev_eq (x : T4) (w : Fin m → T4) {i : Fin m} {t : ℕ}
    (hi : i ∈ A) (hlt : i.val < t) (h : ∀ j ∈ A, j.val < t → j ≤ i) :
    prev x w A t = w i := by
  let S := A.filter fun j => j.val < t
  have hm : i ∈ S := mem_filter.mpr ⟨hi, hlt⟩
  have hs : S.Nonempty := ⟨i, hm⟩
  have ha := mem_filter.mp (S.max'_mem hs)
  rw [prev, dite_eq_left hs]
  exact congrArg w (le_antisymm (h _ ha.1 ha.2) (S.le_max' _ hm))

theorem prev_congr (x : T4) {v w : Fin m → T4} (h : ∀ i ∈ A, v i = w i) (t : ℕ) :
    prev x v A t = prev x w A t := by
  unfold prev
  split
  · exact h _ (mem_filter.mp (max'_mem _ _)).1
  · rfl

theorem dest_congr (y : T4) {v w : Fin m → T4} (h : ∀ i ∈ A, v i = w i)
    {t : ℕ} (ht : t ∈ targets A) : dest y v t = dest y w t := by
  rcases mem_targets.mp ht with rfl|⟨i, hi, rfl⟩
  · simp [dest]
  · simpa using h i hi

theorem Plan.endpoints (h : Plan κ A ps) {q : Fin m × Fin m} (hq : q ∈ ps) :
    q.1 ∈ A ∧ q.2 ∈ A := by
  induction ps generalizing A with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨h.1.paired.left_mem, h.1.paired.right_mem⟩
    · obtain ⟨hl, hr⟩ := ih h.2 hq
      exact ⟨(mem_sdiff.mp hl).1, (mem_sdiff.mp hr).1⟩

/-- Every outgoing target of the scheduled intervals is still available. -/
def Ready (A : Finset (Fin m)) (ps : List (Fin m × Fin m)) :=
  ∀ p ∈ ps, p.2.val + 1 ∈ targets A

theorem ready_univ (ps : List (Fin m × Fin m)) : Ready univ ps := by
  intro p _
  rw [mem_targets]
  rcases (Nat.succ_le_of_lt p.2.isLt).eq_or_lt with h|h
  · exact .inl h
  · exact .inr ⟨⟨_, h⟩, mem_univ _, rfl⟩

theorem mem_targets_rest {t : ℕ} (ht : t ∈ targets A) (hlt : p.2.val < t) :
    t ∈ targets (restOf A p) := by
  rw [mem_targets] at ht ⊢
  rcases ht with h|⟨i, hi, rfl⟩
  · exact .inl h
  · exact .inr ⟨i, mem_sdiff.mpr ⟨hi, fun h => hlt.not_ge (mem_relIcc.mp h).2.2⟩, rfl⟩

theorem Ready.tail (h : Ready A (p :: ps)) (ho : ∀ q ∈ ps, p.2 < q.2) :
    Ready (restOf A p) ps :=
  fun q hq => mem_targets_rest (h q (List.mem_cons_of_mem _ hq))
    (Nat.lt_succ_of_lt (ho q hq))

theorem prev_entry (x : T4) (w : Fin m → T4) (hp : Step κ A p) :
    prev x w A p.1.val = prev x w (restOf A p) (p.2.val + 1) := by
  have he : A.filter (fun i => i.val < p.1.val) =
      (restOf A p).filter (fun i => i.val < p.2.val + 1) := by
    ext i
    simp only [mem_filter, restOf, traceOf, mem_sdiff, mem_relIcc]
    have := hp.paired.le
    grind
  unfold prev
  rw [he]

theorem prev_outside (x : T4) (w : Fin m → T4) (hp : Step κ A p)
    (hr : p.2.val + 1 ∈ targets (restOf A p)) {t : ℕ} (ht : t ∈ targets (restOf A p))
    (hne : t ≠ p.2.val + 1) :
    prev x w A t = prev x w (restOf A p) t := by
  have hle := hp.paired.le
  by_cases hl : t ≤ p.1.val
  · have he : A.filter (fun i => i.val < t) = (restOf A p).filter (fun i => i.val < t) := by
      ext i
      simp only [mem_filter, restOf, traceOf, mem_sdiff, mem_relIcc]
      grind
    unfold prev
    rw [he]
  have hgt : p.2.val + 1 < t := by
    rcases mem_targets.mp ht with rfl|⟨i, hi, rfl⟩
    · omega
    · have h := mem_sdiff.mp hi
      have := h.2
      rw [traceOf, mem_relIcc] at this
      grind
  obtain ⟨i, hi, he⟩ := (mem_targets.mp hr).resolve_left (by
    rcases mem_targets.mp ht with rfl|⟨j, _, rfl⟩ <;> omega)
  let S := (restOf A p).filter (fun j => j.val < t)
  have hs : i ∈ S := mem_filter.mpr ⟨hi, he ▸ hgt⟩
  have hS : S.Nonempty := ⟨_, hs⟩
  let j := S.max' hS
  obtain ⟨hj, hjt⟩ := mem_filter.mp (S.max'_mem hS)
  have hjm : ∀ k ∈ restOf A p, k.val < t → k ≤ j :=
    fun k hk hk' => le_max' S _ (mem_filter.mpr ⟨hk, hk'⟩)
  rw [prev_eq x w (mem_sdiff.mp hj).1 hjt, prev_eq x w hj hjt hjm]
  intro k hk hkt
  by_cases hb : k ∈ traceOf A p
  · have := (mem_relIcc.mp hb).2.2
    exact le_trans (show k ≤ i by omega) (S.le_max' i hs)
  exact hjm _ (mem_sdiff.mpr ⟨hk, hb⟩) hkt

theorem prev_internal (x : T4) (w : Fin m → T4) (hn : 1 ≤ n)
    (e : Fin (2 * n) ≃o traceOf A p) (j : Fin (2 * n - 1)) :
    prev x w A (e (primitiveEdgeRight n hn j)).val.val = w (e (primitiveEdgeLeft n hn j)) := by
  let l := primitiveEdgeLeft n hn j
  let r := primitiveEdgeRight n hn j
  obtain ⟨hl, hpl, _⟩ := mem_relIcc.mp (e l).property
  have hr := (mem_relIcc.mp (e r).property).2.2
  apply prev_eq x w hl (e.strictMono (show l < r from Nat.lt_succ_self _))
  intro i hi hir
  by_contra! hil
  have hm := mem_relIcc.mpr ⟨hi, hpl.trans hil.le, (show i < (e r).val from hir).le.trans hr⟩
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hm⟩
  have hlk : l < k := e.lt_iff_lt.mp (by rw [hk]; exact hil)
  have hkr : k < r := e.lt_iff_lt.mp (by rw [hk]; exact hir)
  exact (Nat.not_lt_of_ge (show r.val ≤ k.val from hlk)) hkr

end

end Anderson4D.Prop36.Extract.SingleChain
