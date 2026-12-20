module

public import Anderson4D.Prop36.Asymp.SlotChains
public import Anderson4D.Prop36.Asymp.RankedMerges

@[expose] public section

/-!
# From maximal zero counts to ranked double-edge histories

Project every block after pinning to its representatives. Distinct blocks
stay distinct and each step carries to the corresponding unordered merge in
`ChainDiagram.histories`. A full logarithmic power requires a nonempty history.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)
  {n : ℕ} {p : Fin n → Slot m × Slot m}

theorem vertexPartition_merge {c : Slot m → Finset (Slot m)} (hc : IsBlockFn c)
    (h : ∀ s, PairClosed Γ (c s)) (a b : Slot m) :
    vertexPartition Γ (mergeCl c a b) =
      mergeBlocks (vertexPartition Γ c) (c a ∩ Γ.vertices) (c b ∩ Γ.vertices) := by
  let f := fun B : Finset (Slot m) => B ∩ Γ.vertices
  have hi (s : Slot m) (B : Finset (Slot m)) (hB : B ∈ univ.image c)
      (he : f B = f (c s)) : B = c s := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hB
    exact (h t).project_inj (h s) he
  rw [vertexPartition, hc.image_merge, image_insert, mergeBlocks, vertexPartition,
    image_erase_of_injOn f _ _ (hi a),
    image_erase_of_injOn f _ (c b) (fun B hB => hi b B (mem_of_mem_erase hB))]
  simp only [f, union_inter_distrib_right]

lemma tight_of_slotDeficit (hΓ : Γ.Admissible) {k : ℕ} (hz : slotDeficit Γ p k = 0)
    (x : Slot m) : deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) (chainCl p (k + 1) x) = 0 := by
  have hnon : ∀ B ∈ univ.image (chainCl p (k + 1)),
      0 ≤ deficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) B := by
    intro B hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact deficit₂_nonneg (slot_ne Γ) (slotGraph_ir Γ hΓ) ((isBlockFn_chainCl p _).nonempty y)
  exact (sum_eq_zero_iff_of_nonneg hnon).mp hz _ (mem_image_of_mem _ (mem_univ x))

/-- Two consecutive critical ranks give a double edge on the projected blocks. -/
lemma slot_double_edge (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hn : n + 1 = Fintype.card (Slot m)) (i : Fin n) (hi : slotPin Γ p < i.val)
    (hprev : slotDeficit Γ p (i.val - 1) = 0) (hnow : slotDeficit Γ p i.val = 0) :
    Γ.edgesBetween (chainCl p i (p i).1 ∩ Γ.vertices)
      (chainCl p i (p i).2 ∩ Γ.vertices) = 2 := by
  have hc := isBlockFn_chainCl p i
  have hd : Disjoint (chainCl p i (p i).1) (chainCl p i (p i).2) :=
    disjoint_left.mpr fun _ hx hy => hp.ne i ((hc.eq_of_mem hx).symm.trans (hc.eq_of_mem hy))
  have ht := tight_of_slotDeficit Γ hΓ hprev
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at ht
  have hu := tight_of_slotDeficit Γ hΓ hnow (p i).1
  rw [chainCl_succ, hc.merge_self] at hu
  exact (closed_of_pin Γ hp hn hi _).double_edge (closed_of_pin Γ hp hn hi _) hd
    (ht _) (ht _) hu

/-- Forget the endpoints of the next `l` linkage edges, keeping the
unordered pairs of projected blocks. The second argument is the start rank. -/
def linkageMerges (p : Fin n → Slot m × Slot m) : ℕ → ℕ → List (BlockMerge m)
  | 0, _ => []
  | l + 1, k =>
    if h : k < n then
      let e := p ⟨k, h⟩
      s(chainCl p k e.1 ∩ Γ.vertices, chainCl p k e.2 ∩ Γ.vertices) ::
        linkageMerges p l (k + 1)
    else []

theorem linkageMerges_mem_of_critical_tail (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hn : n + 1 = Fintype.card (Slot m))
    (hz : ∀ k, slotPin Γ p ≤ k → k < n → slotDeficit Γ p k = 0)
    (l k : ℕ) (hk : slotPin Γ p < k) (hl : k + l ≤ n) :
    linkageMerges Γ p l k ∈ mergeLists Γ l (vertexPartition Γ (chainCl p k)) := by
  induction l generalizing k with
  | zero => rw [linkageMerges, mergeLists, mem_singleton]
  | succ l ih =>
    let i : Fin n := ⟨k, by omega⟩
    let c := chainCl p k
    have hc : IsBlockFn c := isBlockFn_chainCl p k
    have hcl : ∀ s, PairClosed Γ (c s) := closed_of_pin Γ hp hn hk
    have hm (s : Slot m) : c s ∩ Γ.vertices ∈ vertexPartition Γ c :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ s))
    have he := slot_double_edge Γ hΓ hp hn i hk (hz _ (by change slotPin Γ p ≤ k - 1; omega)
      (by change k - 1 < n; omega)) (hz k hk.le i.isLt)
    rw [linkageMerges, dite_eq_left (by omega : k < n), mem_mergeLists_cons]
    refine ⟨(mem_doubleMerges Γ).mpr ⟨⟨⟨hm (p i).1, hm (p i).2⟩,
      fun h => hp.ne i ((hcl _).project_inj (hcl _) h)⟩, he⟩, ?_⟩
    change linkageMerges Γ p l (k + 1) ∈ mergeLists Γ l (mergeBlocks (vertexPartition Γ c)
      (c (p i).1 ∩ Γ.vertices) (c (p i).2 ∩ Γ.vertices))
    rw [← vertexPartition_merge Γ hc hcl]
    have ht := ih (i.val + 1) (by change slotPin Γ p < k + 1; omega)
      (by change k + 1 + l ≤ n; omega)
    rw [chainCl_succ] at ht
    exact ht

theorem linkageMerges_mem_rankedMerges (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hn : n + 1 = Fintype.card (Slot m)) (hz : Γ.vertices.card - 1 ≤ slotZeros Γ p) :
    linkageMerges Γ p (Γ.vertices.card - 1) Γ.vertices.card ∈ rankedMerges Γ := by
  rw [rankedMerges]
  by_cases hv : 2 ≤ Γ.vertices.card
  · obtain ⟨he, ht⟩ := slotZeros_maximal Γ hp hn hv hz
    rw [← vertexPartition_at_pin Γ hp hn he]
    have := twice_card_vertices Γ
    have h := linkageMerges_mem_of_critical_tail Γ hΓ hp hn ht
      (Γ.vertices.card - 1) (slotPin Γ p + 1) (Nat.lt_succ_self _) (by omega)
    rw [he] at h ⊢
    exact h
  · rw [show Γ.vertices.card - 1 = 0 by omega, linkageMerges, mergeLists, mem_singleton]

theorem bubbleHistories_pos_of_slotZeros (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hn : n + 1 = Fintype.card (Slot m)) (hz : Γ.vertices.card - 1 ≤ slotZeros Γ p) :
    0 < Γ.bubbleHistories := by
  rw [← card_rankedMerges]
  exact card_pos.mpr ⟨_, linkageMerges_mem_rankedMerges Γ hΓ hp hn hz⟩

/-- Diagrams with no double-edge history lose at least one logarithm. -/
theorem slotExponent_lt_of_no_histories [Nonempty (Slot m)] (hΓ : Γ.Admissible)
    (hz : Γ.bubbleHistories = 0) : slotExponent Γ < Γ.vertices.card - 1 := by
  have hv : 2 ≤ Γ.vertices.card := by
    by_contra h
    rw [bubbleHistories, show Γ.vertices.card - 1 = 0 by omega, histories] at hz
    contradiction
  have hle : slotExponent Γ ≤ Γ.vertices.card - 2 := by
    apply Finset.sup_le
    intro p hp
    have hlt : slotZeros Γ p < Γ.vertices.card - 1 := by
      by_contra! h
      exact (bubbleHistories_pos_of_slotZeros Γ hΓ (mem_filter.mp hp).2
        card_sub_one_add_one h).ne' hz
    change slotZeros Γ p ≤ _
    omega
  omega

end Anderson4D.Prop36
