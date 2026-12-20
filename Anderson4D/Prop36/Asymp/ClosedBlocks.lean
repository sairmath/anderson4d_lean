module

public import Anderson4D.Prop36.Asymp.SlotGraph

@[expose] public section

/-!
# Merges of blocks closed under the matching

At and after the pinning step each block is a union of matched pairs.
On such blocks the deficit simplifies to twice the difference between
the number of slots minus two and the number of internal Green edges.
A merge preserving zero deficits thus joins exactly two Green edges.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {A B : Finset (Slot m)}

def PairClosed (Γ : ChainDiagram m) (A : Finset (Slot m)) : Prop :=
  ∀ s ∈ A, Γ.partner s ∈ A

lemma PairClosed.union (ha : PairClosed Γ A) (hb : PairClosed Γ B) :
    PairClosed Γ (A ∪ B) := by
  intro s hs
  exact mem_union.mpr ((mem_union.mp hs).imp (ha s) (hb s))

lemma vertex_or_partner (Γ : ChainDiagram m) (s : Slot m) :
    Γ.vertex s = s ∨ Γ.vertex s = Γ.partner s := by
  unfold vertex
  split <;> simp

lemma PairClosed.vertex_mem (ha : PairClosed Γ A) (s : Slot m) :
    Γ.vertex s ∈ A ↔ s ∈ A := by
  rcases vertex_or_partner Γ s with h | h
  · rw [h]
  · rw [h]
    exact ⟨fun hs => Γ.partner_partner s ▸ ha _ hs, ha s⟩

lemma PairClosed.mem_project (ha : PairClosed Γ A) (s : Slot m) :
    Γ.vertex s ∈ A ∩ Γ.vertices ↔ s ∈ A := by
  rw [mem_inter, ha.vertex_mem, and_iff_left (show Γ.vertex s ∈ Γ.vertices from
    mem_image_of_mem _ (mem_univ _))]

lemma PairClosed.project_inj (ha : PairClosed Γ A) (hb : PairClosed Γ B)
    (h : A ∩ Γ.vertices = B ∩ Γ.vertices) : A = B := by
  ext s
  rw [← ha.mem_project s, ← hb.mem_project s, h]

lemma PairClosed.pairs_eq (ha : PairClosed Γ A) : slotPairs Γ A = A ∩ Γ.vertices := by
  ext s
  simp only [slotPairs, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ha s h.1⟩⟩

lemma PairClosed.card_pairs (ha : PairClosed Γ A) :
    2 * (slotPairs Γ A).card = A.card := by
  refine le_antisymm (slotPairs_count Γ A).1 ?_
  have hsub : A ⊆ slotPairs Γ A ∪ (slotPairs Γ A).image Γ.partner := by
    intro s hs
    have hv : Γ.vertex s ∈ slotPairs Γ A := ha.pairs_eq.symm ▸ (ha.mem_project s).mpr hs
    rcases vertex_or_partner Γ s with h | h
    · exact mem_union_left _ (h ▸ hv)
    · exact mem_union_right _ (mem_image.mpr ⟨Γ.vertex s, hv, by rw [h, Γ.partner_partner]⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

theorem twice_card_vertices (Γ : ChainDiagram m) :
    2 * Γ.vertices.card = Fintype.card (Slot m) := by
  have h : PairClosed Γ univ := fun _ _ => mem_univ _
  simpa only [h.pairs_eq, univ_inter, card_univ] using h.card_pairs

lemma PairClosed.tight (ha : PairClosed Γ A)
    (hd : deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) A = 0) :
    (slotGreens Γ A).card + 2 = A.card := by
  rw [deficit₂, slot_gEdgesIn, slot_etaEdgesIn] at hd
  have := ha.card_pairs
  omega

/-- Internal Green edges in the union split into three disjoint classes. -/
theorem PairClosed.greens_union (ha : PairClosed Γ A) (hb : PairClosed Γ B)
    (hd : Disjoint A B) :
    (slotGreens Γ (A ∪ B)).card = (slotGreens Γ A).card + (slotGreens Γ B).card +
      Γ.edgesBetween (A ∩ Γ.vertices) (B ∩ Γ.vertices) := by
  unfold slotGreens edgesBetween
  simp only [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp only [mem_union, ha.mem_project, hb.mem_project]
  have hs : s ∈ A → s ∉ B := fun h => disjoint_left.mp hd h
  have ht : nextSlot s ∈ A → nextSlot s ∉ B := fun h => disjoint_left.mp hd h
  by_cases h1 : s ∈ A
  · by_cases h2 : nextSlot s ∈ A
    · simp [h1, h2, hs h1, ht h2]
    · simp [h1, h2, hs h1]
  · by_cases h2 : nextSlot s ∈ A
    · simp [h1, h2, ht h2]
    · simp [h1, h2]

theorem PairClosed.double_edge (ha : PairClosed Γ A) (hb : PairClosed Γ B)
    (hd : Disjoint A B)
    (hA : deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) A = 0)
    (hB : deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) B = 0)
    (hU : deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) (A ∪ B) = 0) :
    Γ.edgesBetween (A ∩ Γ.vertices) (B ∩ Γ.vertices) = 2 := by
  have hu := (ha.union hb).tight hU
  rw [ha.greens_union hb hd, card_union_of_disjoint hd] at hu
  have := ha.tight hA
  have := hb.tight hB
  omega

end Anderson4D.Prop36
