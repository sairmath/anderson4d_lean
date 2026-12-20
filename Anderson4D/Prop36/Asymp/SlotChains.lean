module

public import Anderson4D.Prop36.Asymp.ClosedBlocks

@[expose] public section

/-!
# Critical chains for a slot graph

Pinning uses at least one step per pair. Consequently at most `v - 1`
free logarithms remain for `v` matched pairs. To attain that power with
`v ≥ 2`, pinning must end at the discrete partition of pairs and every
subsequent partition must have zero deficit.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) {n : ℕ}
  {p : Fin n → Slot m × Slot m}

abbrev slotPin (p : Fin n → Slot m × Slot m) :=
  pinStep (slotKind Γ) (slotSrc Γ) (slotTgt Γ) p

abbrev slotZeros (p : Fin n → Slot m × Slot m) :=
  zeroCount₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) p

abbrev slotDeficit (p : Fin n → Slot m × Slot m) :=
  chainDeficit₂ (slotKind Γ) (slotSrc Γ) (slotTgt Γ) p

lemma slot_has_eta (hn : n + 1 = Fintype.card (Slot m)) : ∃ e, slotKind Γ e = true := by
  have := twice_card_vertices Γ
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < Γ.vertices.card by omega)
  exact ⟨.inr ⟨v, hv⟩, rfl⟩

lemma closed_of_pin (hp : ChainValid p) (hn : n + 1 = Fintype.card (Slot m))
    {k : ℕ} (hk : slotPin Γ p < k) (x : Slot m) :
    PairClosed Γ (chainCl p k x) := by
  have hc := isBlockFn_chainCl p k
  have he (s : Slot m) (hs : s ∈ Γ.vertices) : Γ.partner s ∈ chainCl p k s := by
    let e : SlotEdge Γ := Sum.inr ⟨s, hs⟩
    exact chainCl_mono p hk s
      ((joinStep_le_iff (src := slotSrc Γ) (tgt := slotTgt Γ) hp hn e _).mp
        (joinStep_le_pinStep (kind := slotKind Γ) p (e := e) rfl))
  intro s hs
  rw [← hc.eq_of_mem hs]
  have hv : Γ.vertex s ∈ Γ.vertices := mem_image_of_mem _ (mem_univ s)
  rcases vertex_or_partner Γ s with h | h
  · exact he s (h ▸ hv)
  · have hmem := he (Γ.partner s) (h ▸ hv)
    rw [Γ.partner_partner] at hmem
    exact hc.mem_comm.mp hmem

lemma closed_image {c : Slot m → Finset (Slot m)} (hc : IsBlockFn c)
    (h : ∀ s, PairClosed Γ (c s)) : univ.image c = Γ.vertices.image c := by
  refine Subset.antisymm ?_ (image_mono c (subset_univ _))
  intro B hB
  obtain ⟨s, _, rfl⟩ := mem_image.mp hB
  exact mem_image.mpr ⟨Γ.vertex s, mem_image_of_mem _ (mem_univ s),
    hc.eq_of_mem (((h s).vertex_mem s).mpr (hc.mem_self s))⟩

theorem slotPin_bounds (hp : ChainValid p) (hn : n + 1 = Fintype.card (Slot m)) :
    Γ.vertices.card ≤ slotPin Γ p + 1 ∧ slotPin Γ p < n := by
  have hlt : slotPin Γ p < n := pinStep_lt (slot_ne Γ) hp hn (slot_has_eta Γ hn)
  have hcard := card_chainCl hp (slotPin Γ p + 1) hlt
  rw [closed_image Γ (isBlockFn_chainCl p _) (closed_of_pin Γ hp hn (Nat.lt_succ_self _))] at hcard
  have hle : (Γ.vertices.image (chainCl p (slotPin Γ p).succ)).card ≤ Γ.vertices.card :=
    card_image_le
  have := twice_card_vertices Γ
  exact ⟨by omega, hlt⟩

theorem slotZeros_le (hp : ChainValid p) (hn : n + 1 = Fintype.card (Slot m)) :
    slotZeros Γ p ≤ Γ.vertices.card - 1 := by
  rw [slotZeros, zeroCount₂, ite_eq_left (slot_has_eta Γ hn)]
  apply Nat.sub_le_sub_right
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  have := (slotPin_bounds Γ hp hn).1
  have := twice_card_vertices Γ
  unfold slotPin at *
  omega

theorem slotExponent_le [Nonempty (Slot m)] : slotExponent Γ ≤ Γ.vertices.card - 1 :=
  Finset.sup_le fun _ hp => slotZeros_le Γ (mem_filter.mp hp).2 card_sub_one_add_one

/-- When at least one logarithm is required, saturation forces the earliest
possible pin and zero deficit at every rank from the pin onward. -/
theorem slotZeros_maximal (hp : ChainValid p) (hn : n + 1 = Fintype.card (Slot m))
    (hv : 2 ≤ Γ.vertices.card) (hz : Γ.vertices.card - 1 ≤ slotZeros Γ p) :
    slotPin Γ p + 1 = Γ.vertices.card ∧
      ∀ k, slotPin Γ p ≤ k → k < n → slotDeficit Γ p k = 0 := by
  let Z := (Ico (slotPin Γ p) n).filter (fun k => slotDeficit Γ p k = 0)
  rw [slotZeros, zeroCount₂, ite_eq_left (slot_has_eta Γ hn)] at hz
  change Γ.vertices.card - 1 ≤ Z.card - 1 at hz
  have hsub : Z ⊆ Ico (slotPin Γ p) n := filter_subset _ _
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  obtain ⟨hlo, hhi⟩ := slotPin_bounds Γ hp hn
  have := twice_card_vertices Γ
  have he : Z = Ico (slotPin Γ p) n :=
    eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico]; omega)
  refine ⟨by omega, fun k hk hk' => ?_⟩
  have hm : k ∈ Z := he.symm ▸ mem_Ico.mpr ⟨hk, hk'⟩
  exact (mem_filter.mp hm).2

/-- Project a slot partition to its blocks of effective vertices. -/
def vertexPartition (c : Slot m → Finset (Slot m)) :=
  (univ.image c).image fun B => B ∩ Γ.vertices

theorem vertexPartition_at_pin (hp : ChainValid p) (hn : n + 1 = Fintype.card (Slot m))
    (he : slotPin Γ p + 1 = Γ.vertices.card) :
    vertexPartition Γ (chainCl p (slotPin Γ p + 1)) = Γ.singletonPartition := by
  let c := chainCl p (slotPin Γ p + 1)
  have hc : IsBlockFn c := isBlockFn_chainCl p _
  have him : univ.image c = Γ.vertices.image c :=
    closed_image Γ hc (closed_of_pin Γ hp hn (Nat.lt_succ_self _))
  have hinj : Set.InjOn c Γ.vertices := by
    rw [← card_image_iff, ← him]
    have hcard : (univ.image c).card + (slotPin Γ p + 1) = Fintype.card (Slot m) :=
      card_chainCl hp _ (slotPin_bounds Γ hp hn).2
    have := twice_card_vertices Γ
    omega
  change (univ.image c).image _ = _
  rw [him, image_image, singletonPartition]
  refine image_congr fun s hs => ?_
  change c s ∩ Γ.vertices = {s}
  ext t
  rw [mem_inter, mem_singleton]
  exact ⟨fun h => hinj h.2 hs (hc.eq_of_mem h.1), by rintro rfl; exact ⟨hc.mem_self _, hs⟩⟩

end

end Anderson4D.Prop36
