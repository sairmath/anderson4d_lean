module

public import Anderson4D.Prop36.Asymp.HistorySectors
public import Anderson4D.Prop36.SlotBridge

@[expose] public section

/-!
# Partitions along a merge history

Blocks of effective vertices are nonempty and disjoint. Each link between
distinct blocks disappears at precisely the step joining its two blocks.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {P : Finset (Finset (Slot m))} {A B C D : Finset (Slot m)}

structure VertexBlocks (Γ : ChainDiagram m) (P : Finset (Finset (Slot m))) : Prop where
  ne : ∀ A ∈ P, A.Nonempty
  sub : ∀ A ∈ P, A ⊆ Γ.vertices
  unique : ∀ {A B}, A ∈ P → B ∈ P → ∀ {x}, x ∈ A → x ∈ B → A = B

lemma singleton_blocks (Γ : ChainDiagram m) : VertexBlocks Γ Γ.singletonPartition := by
  constructor
  · intro A h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact singleton_nonempty _
  · intro A h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact singleton_subset_iff.mpr hx
  · intro A B hA hB x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hB
    rw [← mem_singleton.mp hx, ← mem_singleton.mp hy]

lemma card_singleton_blocks (Γ : ChainDiagram m) :
    Γ.singletonPartition.card = Γ.vertices.card :=
  card_image_of_injective _ fun _ _ h => singleton_inj.mp h

lemma vertex_fixed {x : Slot m} (hx : x ∈ Γ.vertices) : Γ.vertex x = x :=
  ite_eq_left ((Γ.mem_etaReps x).mp (Γ.etaReps_eq_vertices.symm ▸ hx)).le

lemma partner_vertex {x : Slot m} (hx : x ∈ Γ.vertices) :
    Γ.vertex (Γ.partner x) = x ∧ Γ.partner x ∉ Γ.vertices := by
  rw [← Γ.etaReps_eq_vertices, Γ.mem_etaReps] at hx
  rw [vertex, Γ.partner_partner, ite_eq_right hx.not_ge, ← Γ.etaReps_eq_vertices,
    Γ.mem_etaReps, Γ.partner_partner]
  exact ⟨rfl, hx.not_gt⟩

lemma mem_mergeBlocks_iff :
    C ∈ mergeBlocks P A B ↔ C = A ∪ B ∨ (C ≠ B ∧ C ≠ A ∧ C ∈ P) := by
  simp only [mergeBlocks, mem_insert, mem_erase]

lemma VertexBlocks.merge (h : VertexBlocks Γ P) (ha : A ∈ P) (hb : B ∈ P) :
    VertexBlocks Γ (mergeBlocks P A B) := by
  have aux {C} (hc : C ≠ B ∧ C ≠ A ∧ C ∈ P) {x} (hx : x ∈ A ∪ B)
      (hy : x ∈ C) : False :=
    (mem_union.mp hx).elim (fun h' => hc.2.1 (h.unique hc.2.2 ha hy h'))
      fun h' => hc.1 (h.unique hc.2.2 hb hy h')
  constructor
  · intro C hc
    rcases mem_mergeBlocks_iff.mp hc with rfl | hc
    · exact (h.ne _ ha).mono subset_union_left
    · exact h.ne _ hc.2.2
  · intro C hc
    rcases mem_mergeBlocks_iff.mp hc with rfl | hc
    · exact union_subset (h.sub _ ha) (h.sub _ hb)
    · exact h.sub _ hc.2.2
  · intro C D hc hd x hx hy
    rcases mem_mergeBlocks_iff.mp hc with rfl | hc <;>
      rcases mem_mergeBlocks_iff.mp hd with rfl | hd
    · rfl
    · exact (aux hd hx hy).elim
    · exact (aux hc hy hx).elim
    · exact h.unique hc.2.2 hd.2.2 hx hy

lemma VertexBlocks.card_merge (h : VertexBlocks Γ P) (ha : A ∈ P) (hb : B ∈ P)
    (hne : A ≠ B) : (mergeBlocks P A B).card + 1 = P.card := by
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro hh
    obtain ⟨_, hh⟩ := mem_erase.mp hh
    obtain ⟨hneq, hu⟩ := mem_erase.mp hh
    obtain ⟨x, hx⟩ := h.ne _ ha
    exact hneq (h.unique hu ha (mem_union_left _ hx) hx)
  have hc := card_pos.mpr (show (P.erase A).Nonempty from ⟨B, mem_erase.mpr ⟨hne.symm, hb⟩⟩)
  rw [mergeBlocks, card_insert_of_notMem hnot, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hb⟩),
    Nat.sub_add_cancel hc, card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr ⟨_, ha⟩)]

lemma block_expands (hc : C ∈ P) (A B : Finset (Slot m)) :
    ∃ D ∈ mergeBlocks P A B, C ⊆ D := by
  by_cases h : C = A ∨ C = B
  · refine ⟨_, mem_insert_self _ _, ?_⟩
    rcases h with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  · exact ⟨C, mem_mergeBlocks_iff.mpr (.inr ⟨fun e => h (.inr e), fun e => h (.inl e), hc⟩),
      Subset.rfl⟩

lemma VertexBlocks.link_survives (h : VertexBlocks Γ P) (ha : A ∈ P) (hb : B ∈ P)
    {x y : Slot m} {t : BlockMerge m} (ht : Links Γ P t x y)
    (hne : t ≠ s(A, B)) : ∃ z, Links Γ (mergeBlocks P A B) z x y := by
  obtain ⟨C, hc, D, hd, hcd, hx, hy, rfl⟩ := ht
  obtain ⟨U, hu, hs⟩ := block_expands hc A B
  obtain ⟨V, hv, ht⟩ := block_expands hd A B
  refine ⟨_, U, hu, V, hv, ?_, hs hx, ht hy, rfl⟩
  rintro rfl
  rcases mem_mergeBlocks_iff.mp hu with rfl | hu
  · have hc' := (mem_union.mp (hs hx)).imp (h.unique hc ha hx) (h.unique hc hb hx)
    have hd' := (mem_union.mp (ht hy)).imp (h.unique hd ha hy) (h.unique hd hb hy)
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    · exact hcd rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact hcd rfl
  · exact hcd ((h.unique hc hu.2.2 hx (hs hx)).trans (h.unique hu.2.2 hd (ht hy) hy))

lemma VertexBlocks.link_before (h : VertexBlocks Γ P) (ha : A ∈ P) (hb : B ∈ P)
    {x y : Slot m} {z : BlockMerge m} (hz : Links Γ (mergeBlocks P A B) z x y) :
    ∃ t, Links Γ P t x y := by
  obtain ⟨U, hu, V, hv, hne, hx, hy, rfl⟩ := hz
  have aux {W} (hw : W ∈ mergeBlocks P A B) {u} (h : u ∈ W) : ∃ C ∈ P, u ∈ C ∧ C ⊆ W := by
    rcases mem_mergeBlocks_iff.mp hw with rfl | hw
    · rcases mem_union.mp h with h | h
      · exact ⟨A, ha, h, subset_union_left⟩
      · exact ⟨B, hb, h, subset_union_right⟩
    · exact ⟨_, hw.2.2, h, Subset.rfl⟩
  obtain ⟨C, hc, hc', hs⟩ := aux hu hx
  obtain ⟨D, hd, hd', ht⟩ := aux hv hy
  refine ⟨_, C, hc, D, hd, ?_, hc', hd', rfl⟩
  rintro rfl
  exact hne ((h.merge ha hb).unique hu hv (hs hc') (ht hc'))

end Anderson4D.Prop36
