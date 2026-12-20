module

public import Anderson4D.Prop36.Asymp.SlotIntegral

@[expose] public section

/-!
# Power counting on arbitrary slot subsets

For a subset of the slots, the induced Green graph is a disjoint union
of paths. Equality in the forest bound means that the subset is a single
interval on one chain. Admissibility rules out a full matching on such
an interval, which supplies the infrared inequality for the two kinds of
edges together.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

/-- Sources of Green edges with both endpoints in the given subset. -/
def slotGreens (S : Finset (Slot m)) : Finset (Slot m) :=
  Γ.greenEdges.filter fun s => s ∈ S ∧ nextSlot s ∈ S

/-- Representatives of covariance edges with both endpoints in the subset. -/
def slotPairs (S : Finset (Slot m)) : Finset (Slot m) :=
  Γ.vertices.filter fun s => s ∈ S ∧ Γ.partner s ∈ S

lemma nextSlot_spec {S : Finset (Slot m)} {s : Slot m} (h : s ∈ slotGreens Γ S) :
    nextSlot s ∈ S ∧ (nextSlot s).1 = s.1 ∧ (nextSlot s).2.val = s.2.val + 1 := by
  obtain ⟨he, _, hn⟩ := mem_filter.mp h
  refine ⟨hn, ?_⟩
  rw [nextSlot, dite_eq_left (mem_filter.mp he).2]
  exact ⟨rfl, rfl⟩

private lemma slotGreens_subset (S : Finset (Slot m)) : slotGreens Γ S ⊆ S :=
  fun _ hs => (mem_filter.mp hs).2.1

/-- A nonempty selection contains a terminal slot, even when it meets
several chains. -/
theorem card_slotGreens_lt {S : Finset (Slot m)} (hS : S.Nonempty) :
    (slotGreens Γ S).card < S.card := by
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun t => t.2.val) hS
  apply card_lt_card
  refine ⟨slotGreens_subset Γ S, fun he => ?_⟩
  obtain ⟨hn, _, hval⟩ := nextSlot_spec Γ (he hs)
  have h : (nextSlot s).2.val ≤ s.2.val := hmax _ hn
  omega

theorem slot_uv {S : Finset (Slot m)} (hS : 2 ≤ S.card) :
    2 * (slotGreens Γ S).card < 4 * (S.card - 1) := by
  have := card_slotGreens_lt Γ (S := S) (card_pos.mp (by omega))
  omega

private lemma key_injective : Function.Injective (slotKey (m := m)) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  have he : (j.val, i.val) = (k.val, l.val) := congrArg ofLex h
  have hj : j = k := Fin.ext (congrArg Prod.fst he)
  subst k
  have hi : i = l := Fin.ext (congrArg Prod.snd he)
  rw [hi]

/-- The matching consumes exactly two distinct slots per internal pair.
Saturation implies that the selected slots are closed under the matching. -/
theorem slotPairs_count (S : Finset (Slot m)) :
    2 * (slotPairs Γ S).card ≤ S.card ∧
    (2 * (slotPairs Γ S).card = S.card → ∀ s ∈ S, Γ.partner s ∈ S) := by
  let P := slotPairs Γ S
  let U := P ∪ P.image Γ.partner
  have hinj : Function.Injective Γ.partner := Function.LeftInverse.injective
    (show Function.LeftInverse Γ.partner Γ.partner from Γ.partner_partner)
  have hd : Disjoint P (P.image Γ.partner) := by
    refine disjoint_left.mpr fun s hs hs' => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs'
    have ht' := (slot_mem_vertices_iff Γ t).mp (mem_filter.mp ht).1
    have hs' := (slot_mem_vertices_iff Γ _).mp (mem_filter.mp hs).1
    rw [Γ.partner_partner] at hs'
    exact Γ.partner_ne t (key_injective (le_antisymm hs' ht'))
  have hu : U.card = 2 * (slotPairs Γ S).card := by
    rw [show U = P ∪ P.image Γ.partner from rfl, card_union_of_disjoint hd,
      card_image_of_injective _ hinj, two_mul]
  have hsub : U ⊆ S := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · exact (mem_filter.mp h).2.1
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2.2
  refine ⟨hu ▸ card_le_card hsub, fun h s hs => ?_⟩
  have he : U = S := eq_of_subset_of_card_le hsub (by omega)
  rw [← he] at hs
  rcases mem_union.mp hs with ht | ht
  · exact (mem_filter.mp ht).2.2
  · obtain ⟨t, hp, rfl⟩ := mem_image.mp ht
    rw [Γ.partner_partner]
    exact (mem_filter.mp hp).2.1

private lemma single_run_closed {S : Finset (Slot m)} (hS : S.Nonempty)
    (hterm : (S \ slotGreens Γ S).card = 1)
    (hfull : ∀ s ∈ S, Γ.partner s ∈ S) : ¬Γ.Admissible := by
  obtain ⟨⟨j, b⟩, hb, hmax⟩ := S.exists_max_image (fun t => t.2.val) hS
  have hlast : (⟨j, b⟩ : Slot m) ∈ S \ slotGreens Γ S := by
    refine mem_sdiff.mpr ⟨hb, fun he => ?_⟩
    obtain ⟨hn, _, hval⟩ := nextSlot_spec Γ he
    have hh : (nextSlot (⟨j, b⟩ : Slot m)).2.val ≤ b.val := hmax _ hn
    change (nextSlot (⟨j, b⟩ : Slot m)).2.val = b.val + 1 at hval
    omega
  have hnext (s : Slot m) (hs : s ∈ S) (hne : s ≠ ⟨j, b⟩) : s ∈ slotGreens Γ S := by
    by_contra hn
    obtain ⟨t, ht⟩ := card_eq_one.mp hterm
    have hmem := mem_sdiff.mpr ⟨hs, hn⟩
    rw [ht, mem_singleton] at hlast hmem
    exact hne (hmem.trans hlast.symm)
  have hchain (s : Slot m) (hs : s ∈ S) : s.1 = j := by
    by_contra hn
    let T := S.filter (fun t => t.1 ≠ j)
    obtain ⟨t, ht, hmx⟩ := T.exists_max_image (fun x => x.2.val) ⟨s, mem_filter.mpr ⟨hs, hn⟩⟩
    obtain ⟨hts, hne⟩ := mem_filter.mp ht
    obtain ⟨ht', hj, hi⟩ := nextSlot_spec Γ
      (hnext t hts (fun h => hne (congrArg Sigma.fst h)))
    have hh : (nextSlot t).2.val ≤ t.2.val :=
      hmx _ (mem_filter.mpr ⟨ht', hj ▸ hne⟩)
    omega
  obtain ⟨⟨k, a⟩, ha, hmin⟩ := S.exists_min_image (fun t => t.2.val) hS
  have hk : k = j := hchain _ ha
  subst k
  have hrun (n : ℕ) (hn : a.val ≤ n) (hn' : n ≤ b.val) :
      (⟨j, ⟨n, by omega⟩⟩ : Slot m) ∈ S := by
    induction n, hn using Nat.le_induction with
    | base => exact ha
    | succ n _ ih =>
      let t : Slot m := ⟨j, ⟨n, by omega⟩⟩
      have ht : t ∈ S := ih (by omega)
      have hne : t ≠ ⟨j, b⟩ := by
        intro he
        have : n = b.val := congrArg (fun s : Slot m => s.2.val) he
        omega
      have hnxt := (nextSlot_spec Γ (hnext t ht hne)).1
      rw [nextSlot, dite_eq_left (show t.2.val + 1 < m t.1 from
        show n + 1 < m j by omega)] at hnxt
      exact hnxt
  intro hadm
  refine hadm j a b ⟨hmin _ hb, fun i hai hib => ?_⟩
  have hp := hfull ⟨j, i⟩ (hrun i.val hai hib)
  have hx := hchain _ hp
  have hlo := hmin _ hp
  have hhi := hmax _ hp
  generalize Γ.partner ⟨j, i⟩ = t at hx hlo hhi ⊢
  rcases t with ⟨l, p⟩
  change l = j at hx
  subst l
  exact ⟨p, rfl, hlo, hhi⟩

/-- Infrared power counting on slots for every admissible chain diagram. -/
theorem slot_ir (hadm : Γ.Admissible) {S : Finset (Slot m)} (hS : 2 ≤ S.card) :
    2 * (slotGreens Γ S).card + 4 * (slotPairs Γ S).card ≤ 4 * (S.card - 1) := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hG := card_slotGreens_lt Γ hne
  obtain ⟨hP, he⟩ := slotPairs_count Γ S
  by_contra h
  refine single_run_closed Γ hne ?_ (he (by omega)) hadm
  rw [card_sdiff_of_subset (slotGreens_subset Γ S)]
  omega

end Anderson4D.Prop36
