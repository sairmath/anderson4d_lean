module

public import Anderson4D.Prop36.MomentDiagram

@[expose] public section

/-!
# Counting the edges in a set of slots

The missing Green edges are the ends of the runs in the set. If there is
only one end, all selected slots form a single interval. A perfect internal
matching of that set would then contradict admissibility.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.ChainDiagram

noncomputable section

open Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

/-- All covariance edges, represented by the smaller slot. -/
def etaReps := univ.filter fun s => slotKey s < slotKey (Γ.partner s)

private theorem key_injective : Function.Injective (slotKey (m := m)) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  have h1 : j = k := Fin.ext (congrArg (fun p => (ofLex p).1) h)
  subst k
  have h2 : i = l := Fin.ext (congrArg (fun p => (ofLex p).2) h)
  rw [h2]

theorem mem_etaReps (s : Slot m) :
    s ∈ Γ.etaReps ↔ slotKey s < slotKey (Γ.partner s) := by simp [etaReps]

theorem etaReps_cases (s : Slot m) : s ∈ Γ.etaReps ∨ Γ.partner s ∈ Γ.etaReps := by
  rw [mem_etaReps, mem_etaReps, partner_partner]
  exact lt_or_gt_of_ne (key_injective.ne (Γ.partner_ne s).symm)

/-- Sources of Green edges wholly in the selected slots. -/
def greenIn (S : Finset (Slot m)) :=
  S.filter fun s => s.2.val + 1 < m s.1 ∧ nextSlot s ∈ S

/-- Representatives of covariance edges wholly in the selected slots. -/
def etaIn (S : Finset (Slot m)) :=
  Γ.etaReps.filter fun s => s ∈ S ∧ Γ.partner s ∈ S

private theorem eta_union (S : Finset (Slot m)) :
    Γ.etaIn S ∪ (Γ.etaIn S).image Γ.partner = S.filter fun s => Γ.partner s ∈ S := by
  ext s
  rw [mem_union, mem_image, mem_filter]
  constructor
  · rintro (hs | ⟨t, ht, rfl⟩)
    · exact (mem_filter.mp hs).2
    · rw [partner_partner]
      exact (mem_filter.mp ht).2.symm
  · rintro ⟨hs, hp⟩
    rcases Γ.etaReps_cases s with h|h
    · exact Or.inl (mem_filter.mpr ⟨h, hs, hp⟩)
    · exact Or.inr ⟨_, mem_filter.mpr ⟨h, hp, by rwa [partner_partner]⟩, Γ.partner_partner _⟩

theorem two_mul_card_etaIn (S : Finset (Slot m)) :
    2 * #(Γ.etaIn S) = #(S.filter fun s => Γ.partner s ∈ S) := by
  have hd : Disjoint (Γ.etaIn S) ((Γ.etaIn S).image Γ.partner) := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨t, hmem, rfl⟩ := mem_image.mp ht
    have hl := (Γ.mem_etaReps _).mp (mem_filter.mp hs).1
    rw [partner_partner] at hl
    exact hl.not_ge ((Γ.mem_etaReps _).mp (mem_filter.mp hmem).1).le
  rw [← eta_union, card_union_of_disjoint hd, card_image_of_injective _
    (Function.Involutive.injective Γ.partner_partner), two_mul]

theorem two_mul_card_etaReps : 2 * #Γ.etaReps = ∑ j, m j := by
  simpa [etaIn, Slot, Fintype.card_sigma] using Γ.two_mul_card_etaIn univ

/-- Every slot in a set lies in a run ending inside the same chain. -/
private theorem terminal (S : Finset (Slot m)) {j : Fin r} (i : Fin (m j))
    (hi : (⟨j, i⟩ : Slot m) ∈ S) :
    ∃ k : Fin (m j), (⟨j, k⟩ : Slot m) ∈ S \ greenIn S ∧ i ≤ k ∧
      ∀ l : Fin (m j), i ≤ l → l ≤ k → (⟨j, l⟩ : Slot m) ∈ S := by
  by_cases hg : (⟨j, i⟩ : Slot m) ∈ greenIn S
  · obtain ⟨_, hlt, hn⟩ := mem_filter.mp hg
    change i.val + 1 < m j at hlt
    let i' : Fin (m j) := ⟨i.val + 1, hlt⟩
    have hn' : (⟨j, i'⟩ : Slot m) ∈ S := by simpa [nextSlot, hlt, i'] using hn
    obtain ⟨k, hk, hik, hrun⟩ := terminal S i' hn'
    have hi' : i'.val = i.val + 1 := rfl
    refine ⟨k, hk, by omega, fun l hl hl' => ?_⟩
    by_cases he : i = l
    · exact he ▸ hi
    · exact hrun l (by omega) hl'
  · exact ⟨i, mem_sdiff.mpr ⟨hi, hg⟩, le_rfl, fun l hl hl' => le_antisymm hl hl' ▸ hi⟩
termination_by m j - i.val
decreasing_by omega

theorem card_greenIn_lt {S : Finset (Slot m)} (hS : S.Nonempty) : #(greenIn S) < #S := by
  obtain ⟨⟨j, i⟩, hi⟩ := hS
  obtain ⟨k, hk, _⟩ := terminal S i hi
  exact card_lt_card ⟨filter_subset _ _, fun h => (mem_sdiff.mp hk).2 (h (mem_sdiff.mp hk).1)⟩

private theorem not_one_end {S : Finset (Slot m)} (ha : Γ.Admissible)
    (hs : ∀ s ∈ S, Γ.partner s ∈ S) (he : #(S \ greenIn S) = 1) : False := by
  obtain ⟨t, ht⟩ := card_eq_one.mp he
  have hS : S.Nonempty := ⟨t, (mem_sdiff.mp (ht.symm ▸ mem_singleton_self t :
    t ∈ S \ greenIn S)).1⟩
  obtain ⟨⟨j, i⟩, hi, hmin⟩ := exists_min_image S (fun s => s.2.val) hS
  obtain ⟨k, hk, hik, hrun⟩ := terminal S i hi
  rw [ht, mem_singleton] at hk
  refine ha j i k ⟨hik, fun l hl hl' => ?_⟩
  have hp := hs _ (hrun l hl hl')
  generalize Γ.partner ⟨j, l⟩ = p at hp ⊢
  rcases p with ⟨j', i'⟩
  obtain ⟨k', hk', hik', _⟩ := terminal S i' hp
  rw [ht, mem_singleton] at hk'
  obtain ⟨hj, hh⟩ := Sigma.mk.inj (hk'.trans hk.symm)
  subst j'
  have : k' = k := eq_of_heq hh
  subst k'
  exact ⟨i', rfl, hmin _ hp, hik'⟩

theorem slot_deficit {S : Finset (Slot m)} (ha : Γ.Admissible) (hS : 2 ≤ #S) :
    2 * #(greenIn S) + 4 * #(Γ.etaIn S) ≤ 4 * (#S - 1) := by
  have h₁ := card_greenIn_lt (card_pos.mp (by omega : 0 < #S))
  have h₂ := card_filter_le S (fun s => Γ.partner s ∈ S)
  rw [← Γ.two_mul_card_etaIn] at h₂
  by_contra! h
  have he : #(S \ greenIn S) = 1 := by
    rw [card_sdiff_of_subset (show greenIn S ⊆ S from filter_subset _ _)]
    omega
  have ht : S.filter (fun s => Γ.partner s ∈ S) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [← Γ.two_mul_card_etaIn]; omega)
  exact Γ.not_one_end ha (filter_eq_self.mp ht) he

end

end Anderson4D.Prop36.ChainDiagram
