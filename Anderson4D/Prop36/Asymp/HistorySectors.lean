module

public import Anderson4D.Prop36.Asymp.SlotHistories
public import Anderson4D.Prop36.Asymp.BadSectors

@[expose] public section

/-!
# Disjoint sectors indexed by ranked histories

At each partition require the chosen pair of blocks to have a strictly
shorter link than every other pair of blocks. Within the chosen pair of
blocks the minimizing slot endpoints can be nonunique. These sectors are
measurable and disjoint. A linkage chain with separated critical labels
determines one such sector, independent of tie breaking within a merge.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open MeasureTheory ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

/-- The endpoints `x,y` witness a possible merge `z` in the partition `P`. -/
def Links (P : Finset (Finset (Slot m))) (z : BlockMerge m) (x y : Slot m) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Γ.vertex x ∈ A ∧ Γ.vertex y ∈ B ∧ s(A, B) = z

def firstRegion (P : Finset (Finset (Slot m))) (z : BlockMerge m) : Set (Slot m → T4) :=
  {w | ∃ x y, Links Γ P z x y ∧ ∀ u v, (∃ t, t ≠ z ∧ Links Γ P t u v) →
    ‖w x - w y‖ < ‖w u - w v‖}

theorem measurableSet_firstRegion (P : Finset (Finset (Slot m))) (z : BlockMerge m) :
    MeasurableSet (firstRegion Γ P z) := by
  have hf (a b : Slot m) : Measurable fun w : Slot m → T4 => ‖w a - w b‖ := by fun_prop
  refine measurableSet_setOfPred.mpr (Measurable.exists fun x => Measurable.exists fun y =>
    Measurable.and measurable_const (Measurable.forall fun u => Measurable.forall fun v =>
      Measurable.imp measurable_const ?_))
  exact measurableSet_setOfPred.mp (measurableSet_lt (hf x y) (hf u v))

lemma firstRegion_unique {P : Finset (Finset (Slot m))} {z t : BlockMerge m}
    {w : Slot m → T4} (hz : w ∈ firstRegion Γ P z) (ht : w ∈ firstRegion Γ P t) : z = t := by
  obtain ⟨x, y, hxy, h⟩ := hz
  obtain ⟨u, v, huv, h'⟩ := ht
  by_contra hne
  exact (h u v ⟨t, Ne.symm hne, huv⟩).not_ge (h' x y ⟨z, hne, hxy⟩).le

def historyRegion : Finset (Finset (Slot m)) → List (BlockMerge m) → Set (Slot m → T4)
  | _, [] => Set.univ
  | P, z :: l => firstRegion Γ P z ∩ historyRegion (afterMerge P z) l

lemma measurableSet_historyRegion (P : Finset (Finset (Slot m))) (l : List (BlockMerge m)) :
    MeasurableSet (historyRegion Γ P l) := by
  induction l generalizing P with
  | nil => exact MeasurableSet.univ
  | cons z l ih => exact (measurableSet_firstRegion Γ P z).inter (ih _)

theorem historyRegion_unique {w : Slot m → T4} {P : Finset (Finset (Slot m))}
    {l t : List (BlockMerge m)} (he : l.length = t.length)
    (hl : w ∈ historyRegion Γ P l) (ht : w ∈ historyRegion Γ P t) : l = t := by
  induction l generalizing P t with
  | nil => exact (List.eq_nil_of_length_eq_zero he.symm).symm
  | cons z l ih =>
    cases t with
    | nil => simp at he
    | cons u t =>
      rw [historyRegion] at hl ht
      obtain rfl := firstRegion_unique Γ hl.1 ht.1
      rw [ih (Nat.succ.inj he) hl.2 ht.2]

/-- The regions associated to all full double-edge histories are disjoint. -/
theorem pairwiseDisjoint_historyRegion :
    (↑(rankedMerges Γ) : Set (List (BlockMerge m))).PairwiseDisjoint
      (historyRegion Γ Γ.singletonPartition) := by
  intro l hl t ht hne
  exact Set.disjoint_left.mpr fun _ hw hw' => hne (historyRegion_unique Γ
    ((mergeLists_length Γ hl).trans (mergeLists_length Γ ht).symm) hw hw')

private lemma links_of_closed {c : Slot m → Finset (Slot m)} (hc : IsBlockFn c)
    (hcl : ∀ s, PairClosed Γ (c s)) {x y : Slot m} {z : BlockMerge m}
    (h : Links Γ (vertexPartition Γ c) z x y) :
    c x ≠ c y ∧ s(c x ∩ Γ.vertices, c y ∩ Γ.vertices) = z := by
  obtain ⟨A, ha, B, hb, hne, hx, hy, he⟩ := h
  obtain ⟨_, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨_, hb', rfl⟩ := mem_image.mp hb
  obtain ⟨u, _, rfl⟩ := mem_image.mp ha'
  obtain ⟨v, _, rfl⟩ := mem_image.mp hb'
  rw [hc.eq_of_mem (((hcl u).mem_project x).mp hx), hc.eq_of_mem (((hcl v).mem_project y).mp hy)]
  exact ⟨fun hh => hne (by rw [hh]), he⟩

/-- A pair of slots in distinct blocks that is not part of this merge
remains separated at the next rank. -/
private lemma still_separate {c : Slot m → Finset (Slot m)} (hc : IsBlockFn c)
    (hcl : ∀ s, PairClosed Γ (c s)) {x y a b : Slot m}
    (h : ∃ t, t ≠ s(c a ∩ Γ.vertices, c b ∩ Γ.vertices) ∧
      Links Γ (vertexPartition Γ c) t x y) : y ∉ mergeCl c a b x := by
  obtain ⟨t, hne, ht⟩ := h
  obtain ⟨hne', rfl⟩ := links_of_closed Γ hc hcl ht
  rw [mergeCl]
  split
  · rename_i hx
    intro hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hne' ((hc.eq_of_mem hx).trans (hc.eq_of_mem hy).symm)
    · exact hne (by rw [hc.eq_of_mem hx, hc.eq_of_mem hy])
    · exact hne (by rw [hc.eq_of_mem hx, hc.eq_of_mem hy, Sym2.eq_swap])
    · exact hne' ((hc.eq_of_mem hx).trans (hc.eq_of_mem hy).symm)
  · exact fun hy => hne' (hc.eq_of_mem hy).symm

variable {d : ℕ} {p : Fin d → Slot m × Slot m} {n : Fin d → ℕ} {w : Slot m → T4}

lemma mem_firstRegion_of_exactSet (hp : ChainValid p)
    (hd : d + 1 = Fintype.card (Slot m)) (hw : w ∈ exactSet p n)
    (i : Fin d) (hi : slotPin Γ p < i.val)
    (hgap : ∀ j : Fin d, j.val = i.val + 1 → n j < n i) :
    w ∈ firstRegion Γ (vertexPartition Γ (chainCl p i))
      s(chainCl p i (p i).1 ∩ Γ.vertices, chainCl p i (p i).2 ∩ Γ.vertices) := by
  let c := chainCl p i
  have hc : IsBlockFn c := isBlockFn_chainCl p i
  have hcl : ∀ s, PairClosed Γ (c s) := closed_of_pin Γ hp hd hi
  have hm (a : Slot m) : c a ∩ Γ.vertices ∈ vertexPartition Γ c :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ a))
  have hv (a : Slot m) : Γ.vertex a ∈ c a ∩ Γ.vertices :=
    ((hcl a).mem_project a).mpr (hc.mem_self _)
  refine ⟨(p i).1, (p i).2, ⟨_, hm _, _, hm _,
    fun h => hp.ne i ((hcl _).project_inj (hcl _) h), hv _, hv _, rfl⟩, fun u v huv => ?_⟩
  have hsep : v ∉ chainCl p (i.val + 1) u := by
    rw [chainCl_succ]
    exact still_separate Γ hc hcl huv
  by_cases h : i.val + 1 < d
  · let j : Fin d := ⟨i.val + 1, h⟩
    exact ((hw i).1.trans (scale_anti (hgap j rfl))).trans_lt ((hw j).2 u v hsep)
  · exact (hsep (mem_chainCl_last hp hd (by omega) u v)).elim

theorem mem_historyRegion_of_exactSet (hp : ChainValid p)
    (hd : d + 1 = Fintype.card (Slot m)) (hw : w ∈ exactSet p n)
    (hgap : ∀ i j : Fin d, slotPin Γ p < i.val → j.val = i.val + 1 → n j < n i)
    (l k : ℕ) (hk : slotPin Γ p < k) (hl : k + l ≤ d) :
    w ∈ historyRegion Γ (vertexPartition Γ (chainCl p k)) (linkageMerges Γ p l k) := by
  induction l generalizing k with
  | zero => exact Set.mem_univ _
  | succ l ih =>
    let i : Fin d := ⟨k, by omega⟩
    have hc := isBlockFn_chainCl p k
    have hcl := closed_of_pin Γ hp hd hk
    rw [linkageMerges, dite_eq_left (by omega : k < d), historyRegion]
    refine ⟨mem_firstRegion_of_exactSet Γ hp hd hw i hk (fun j => hgap i j hk), ?_⟩
    change w ∈ historyRegion Γ (mergeBlocks (vertexPartition Γ (chainCl p k))
      (chainCl p k (p i).1 ∩ Γ.vertices) (chainCl p k (p i).2 ∩ Γ.vertices))
      (linkageMerges Γ p l (k + 1))
    rw [← vertexPartition_merge Γ hc hcl]
    have ht := ih (i.val + 1) (by change slotPin Γ p < k + 1; omega)
      (by change k + 1 + l ≤ d; omega)
    rw [chainCl_succ] at ht
    exact ht

/-- Every separated maximal chain lands in the region of a ranked history. -/
theorem exists_historyRegion_of_not_bad (hΓ : Γ.Admissible) (hv : 2 ≤ Γ.vertices.card)
    (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m)) (hw : w ∈ exactSet p n)
    {N Δ : ℕ} (hb : ¬ BadLabels Γ N Δ p n) :
    ∃ l ∈ rankedMerges Γ, w ∈ historyRegion Γ Γ.singletonPartition l := by
  have hz : Γ.vertices.card - 1 ≤ slotZeros Γ p :=
    le_of_not_gt fun h => hb (Or.inl h)
  have he := (slotZeros_maximal Γ hp hd hv hz).1
  have hg (i j : Fin d) (hi : slotPin Γ p < i.val) (hj : j.val = i.val + 1) : n j < n i := by
    by_contra! h
    refine hb (Or.inr ⟨i.val, mem_Ico.mpr ⟨hi.le, i.isLt⟩, ?_⟩)
    rw [ShortGap, gap, ← hj, lab_coe, lab_coe, Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _
  refine ⟨_, linkageMerges_mem_rankedMerges Γ hΓ hp hd hz, ?_⟩
  rw [← vertexPartition_at_pin Γ hp hd he]
  have := twice_card_vertices Γ
  have ht := mem_historyRegion_of_exactSet Γ hp hd hw hg
    (Γ.vertices.card - 1) (slotPin Γ p + 1) (Nat.lt_succ_self _) (by omega)
  rw [he] at ht ⊢
  exact ht

end Anderson4D.Prop36
