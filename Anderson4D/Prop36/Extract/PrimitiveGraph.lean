module

public import Anderson4D.Prop36.LimitAssembly

@[expose] public section

/-!
# Power counting for a primitive extracted block

On a primitive full pairing, only the entire set of slots can violate
the infrared inequality. Removing any one Green edge restores it.
This is the graph used when a quadratic weight cancels that edge.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset ChainDiagram

abbrev singleOrder (n : ℕ) := fun _ : Fin 1 => n
abbrev Block (n : ℕ) := ChainDiagram (singleOrder n)

variable {n : ℕ} (Γ : Block n)

def pos (i : Fin n) : Slot (singleOrder n) := ⟨0, i⟩

theorem pos_surjective : Function.Surjective (pos (n := n)) := by
  rintro ⟨j, i⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨i, rfl⟩

theorem block_full : (Γ.internal 0).IsFull := by
  intro i hi
  exact (Γ.mem_singles_iff (pos i)).mp (PartialPairing.mem_singles.mpr hi) (Subsingleton.elim _ _)

theorem block_partner (i : Fin n) : Γ.partner (pos i) = pos (Γ.internal 0 i) :=
  Γ.partner_of_internal (block_full Γ i)

private theorem next_mem {S : Finset (Slot (singleOrder n))}
    {i : ℕ} (hi : i + 1 < n) :
    pos ⟨i, by omega⟩ ∈ greenIn S ↔ pos ⟨i, by omega⟩ ∈ S ∧ pos ⟨i + 1, hi⟩ ∈ S := by
  simp [greenIn, pos, singleOrder, nextSlot, hi]

private theorem interval_of_one_end (S : Finset (Slot (singleOrder n)))
    (he : #(S \ greenIn S) = 1) :
    ∃ i j : Fin n, i ≤ j ∧ ∀ k : Fin n, pos k ∈ S ↔ k ∈ Icc i j := by
  obtain ⟨s, hs⟩ := card_eq_one.mp he
  have hS : S.Nonempty := ⟨s, (mem_sdiff.mp (hs.symm ▸ mem_singleton_self s :
    s ∈ S \ greenIn S)).1⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image S (fun u => u.2.val) hS
  obtain ⟨y, hy, hmax⟩ := exists_max_image S (fun u => u.2.val) hS
  obtain ⟨i, rfl⟩ := pos_surjective x
  obtain ⟨j, rfl⟩ := pos_surjective y
  have hend : pos j ∈ S \ greenIn S := by
    refine mem_sdiff.mpr ⟨hy, fun h => ?_⟩
    have hj : j.val + 1 < n := (mem_filter.mp h).2.1
    exact (Nat.not_succ_le_self _) (hmax _ ((next_mem hj).mp h).2)
  rw [hs, mem_singleton] at hend
  subst s
  refine ⟨i, j, hmin _ hy, fun k => ⟨fun hk => mem_Icc.mpr ⟨hmin _ hk, hmax _ hk⟩, ?_⟩⟩
  intro hk
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
  have hr (m : ℕ) (hm : i.val ≤ m) (hj : m ≤ j.val) : pos ⟨m, by omega⟩ ∈ S := by
    induction m, hm using Nat.le_induction with
    | base => exact hx
    | succ m _ ih =>
      have hi' : pos (n := n) ⟨m, by omega⟩ ∈ S := ih (by omega)
      suffices hg : pos (n := n) ⟨m, by omega⟩ ∈ greenIn S from
        ((next_mem (by omega : m + 1 < n)).mp hg).2
      by_contra hn
      have h := mem_sdiff.mpr ⟨hi', hn⟩
      rw [hs, mem_singleton] at h
      have heq : m = j.val := congrArg (fun u => u.2.val) h
      omega
  exact hr _ h₁ h₂

theorem proper_IR (hp : IsPrimitive (Γ.internal 0)) (S : Finset (Slot (singleOrder n)))
    (hs : S ≠ univ) (hS : 2 ≤ #S) :
    2 * gEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S +
      4 * etaEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S ≤ 4 * (#S - 1) := by
  rw [Γ.count_green, Γ.count_eta]
  have h₁ := card_greenIn_lt (card_pos.mp (by omega : 0 < #S))
  have h₂ := card_filter_le S (fun s => Γ.partner s ∈ S)
  rw [← Γ.two_mul_card_etaIn] at h₂
  by_contra! h
  have he : #(S \ greenIn S) = 1 := by
    rw [card_sdiff_of_subset (show greenIn S ⊆ S from filter_subset _ _)]
    omega
  have ht : S.filter (fun s => Γ.partner s ∈ S) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [← Γ.two_mul_card_etaIn]; omega)
  obtain ⟨i, j, hij, hmem⟩ := interval_of_one_end S he
  have hi : Icc i j = univ := by
    refine hp _ _ hij ⟨fun k _ => block_full Γ k, fun k hk => ?_⟩
    rw [← hmem, ← block_partner]
    exact filter_eq_self.mp ht _ ((hmem k).mpr hk)
  apply hs
  apply eq_univ_of_forall
  intro s
  obtain ⟨k, rfl⟩ := pos_surjective s
  rw [hmem, hi]
  exact mem_univ _

/-- Edges other than the cancelled Green edge. -/
abbrev Kept (e : Γ.SlotEdge) := {f : Γ.SlotEdge // f ≠ e}

variable (e : Γ.SlotEdge)

def keptKind (f : Kept Γ e) := Γ.edgeKind f.val
def keptSrc (f : Kept Γ e) := Γ.edgeSrc f.val
def keptTgt (f : Kept Γ e) := Γ.edgeTgt f.val

theorem kept_ne (f : Kept Γ e) : keptSrc Γ e f ≠ keptTgt Γ e f :=
  Γ.edges_ne f.val

private theorem kept_green_le (S : Finset (Slot (singleOrder n))) :
    gEdgesIn (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) S ≤
      gEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S := by
  erw [gEdgesIn_eq, gEdgesIn_eq, card_filter_subtype (P := fun f => f ≠ e)
    (fun f => Γ.edgeKind f = false ∧ Γ.edgeSrc f ∈ S ∧ Γ.edgeTgt f ∈ S)]
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩

private theorem kept_eta_le (S : Finset (Slot (singleOrder n))) :
    etaEdgesIn (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) S ≤
      etaEdgesIn Γ.edgeKind Γ.edgeSrc Γ.edgeTgt S := by
  erw [etaEdgesIn_eq, etaEdgesIn_eq, card_filter_subtype (P := fun f => f ≠ e)
    (fun f => Γ.edgeKind f = true ∧ Γ.edgeSrc f ∈ S ∧ Γ.edgeTgt f ∈ S)]
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩

theorem kept_UV (S : Finset (Slot (singleOrder n))) (hS : 2 ≤ #S) :
    2 * gEdgesIn (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) S < 4 * (#S - 1) :=
  (Nat.mul_le_mul_left _ (kept_green_le Γ e S)).trans_lt (Γ.graph_UV S hS)

theorem kept_count (he : Γ.edgeKind e = false) :
    #{f | keptKind Γ e f = false} + 2 ≤ n := by
  have hn : 1 ≤ n := Nat.zero_lt_of_lt (show (Γ.edgeSrc e).2.val < n from (Γ.edgeSrc e).2.isLt)
  have hg := Γ.card_greenEdges (fun _ => hn)
  rw [← Γ.green_edge_count, Fin.sum_univ_one] at hg
  erw [card_filter_subtype (P := fun f => f ≠ e) (fun f => Γ.edgeKind f = false)]
  have ht : #{f | f ≠ e ∧ Γ.edgeKind f = false} < #{f | Γ.edgeKind f = false} := by
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩, fun h => ?_⟩
    exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, he⟩))).2.1 rfl
  change _ + 1 = n at hg
  omega

theorem kept_IR (hp : IsPrimitive (Γ.internal 0)) (he : Γ.edgeKind e = false)
    (S : Finset (Slot (singleOrder n))) (hS : 2 ≤ #S) :
    2 * gEdgesIn (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) S +
      4 * etaEdgesIn (keptKind Γ e) (keptSrc Γ e) (keptTgt Γ e) S ≤ 4 * (#S - 1) := by
  have heta := kept_eta_le Γ e S
  by_cases hs : S = univ
  · subst S
    have heq := Γ.two_mul_card_etaReps
    rw [Γ.count_eta] at heta
    simp [etaIn] at heta
    rw [gEdgesIn_eq]
    simp only [mem_univ, and_self, and_true, card_univ, Slot, Fintype.card_sigma,
      Fintype.card_fin, Fin.sum_univ_one, singleOrder] at heq ⊢
    have := kept_count Γ e he
    omega
  · have hir := proper_IR Γ hp S hs hS
    have := kept_green_le Γ e S
    omega

end

end Anderson4D.Prop36.Extract
