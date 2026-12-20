module

public import Anderson4D.Prop36.Extract.Reduction

@[expose] public section

/-!
# Restricting the matching to the final active slots

Every cross pair survives. The increasing enumerations on the chains
transport the internal pairings and turn the terminal no-candidate
condition into admissibility of the survivor.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset ChainDiagram

variable {r : ℕ} {m n : Fin r → ℕ} {Γ : ChainDiagram m}

theorem final_nonempty (hr : 2 ≤ r) (hc : Γ.Connected) (j : Fin r) :
    (finalActive (Γ.internal j)).Nonempty := by
  by_contra hn
  have hs (s : Slot m) (h : s.1 = j) : (Γ.partner s).1 = j := by
    subst j
    by_contra h'
    exact hn ⟨s.2, singles_subset_finalActive _ ((Γ.mem_singles_iff s).mpr h')⟩
  have he : ∀ s : Slot m, (Γ.partner s).1 = j ↔ s.1 = j := by
    intro s
    exact ⟨fun h => by simpa only [Γ.partner_partner] using hs (Γ.partner s) h, hs s⟩
  have ha (k : Fin r) := hc (fun i => decide (i = j)) (fun s => by simp [he]) k j
  have h (k : Fin r) : k = j := by simpa using ha k
  have hz := (h ⟨0, by omega⟩).trans (h ⟨1, hr⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val hz)

abbrev Enum (Γ : ChainDiagram m) (n : Fin r → ℕ) :=
  ∀ j, Fin (n j) ≃o ↥(finalActive (Γ.internal j))

variable (e : Enum Γ n)

def keep (s : Slot n) : Slot m := ⟨s.1, e s.1 s.2⟩

theorem keep_inj : Function.Injective (keep e) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  obtain rfl : j = k := (Sigma.mk.inj h).1
  have he : (e j i).val = (e j l).val := eq_of_heq (Sigma.mk.inj h).2
  rw [(e j).injective (Subtype.ext he)]

theorem kept (s : Slot m) (h : s.2 ∈ finalActive (Γ.internal s.1)) :
    ∃ t : Slot n, keep e t = s := by
  obtain ⟨i, hi⟩ := (e s.1).surjective ⟨s.2, h⟩
  exact ⟨⟨s.1, i⟩, congrArg (Sigma.mk s.1) (congrArg Subtype.val hi)⟩

theorem kept_partner (s : Slot n) : ∃ t, keep e t = Γ.partner (keep e s) := by
  apply kept
  by_cases h : (Γ.partner (keep e s)).1 = s.1
  · have hn : Γ.internal s.1 (e s.1 s.2) ≠ (e s.1 s.2).val := fun he =>
      (Γ.mem_singles_iff (keep e s)).mp (PartialPairing.mem_singles.mpr he) h
    rw [keep, Γ.partner_of_internal hn]
    exact finalActive_apply_mem _ (e _ _).property
  exact singles_subset_finalActive _ ((Γ.mem_singles_iff _).mpr (by
    rw [Γ.partner_partner]; exact Ne.symm h))

def keptDiagram : ChainDiagram n where
  partner s := (kept_partner e s).choose
  partner_partner s := keep_inj e (by
    rw [(kept_partner e _).choose_spec, (kept_partner e _).choose_spec, Γ.partner_partner])
  partner_ne s h := Γ.partner_ne (keep e s)
    ((kept_partner e s).choose_spec.symm.trans (congrArg (keep e) h))

theorem keep_partner (s : Slot n) :
    keep e ((keptDiagram e).partner s) = Γ.partner (keep e s) :=
  (kept_partner e s).choose_spec

theorem internal_keptDiagram (j : Fin r) (i : Fin (n j)) :
    (e j ((keptDiagram e).internal j i)).val = Γ.internal j (e j i) := by
  by_cases h : (keptDiagram e).internal j i = i
  · have hc := ((keptDiagram e).mem_singles_iff ⟨j, i⟩).mp (PartialPairing.mem_singles.mpr h)
    have hh : (keep e ⟨j, i⟩).2 ∈ (Γ.internal (keep e ⟨j, i⟩).1).singles :=
      (Γ.mem_singles_iff _).mpr (by rw [← keep_partner]; exact hc)
    rw [h]
    exact (PartialPairing.mem_singles.mp hh).symm
  have hp := keep_partner e ⟨j, i⟩
  rw [(keptDiagram e).partner_of_internal h] at hp
  exact (Γ.internal_of_partner hp.symm).symm

theorem keptDiagram_admissible : (keptDiagram e).Admissible := by
  intro j a b h
  have hh := ((keptDiagram e).isClosedInterval_iff j a b).mp h
  have he : (keptDiagram e).internal j = restrictPair (Γ.internal j) (e j)
      (fun _ h => finalActive_apply_mem _ h) := by
    apply PartialPairing.ext
    intro i
    apply (e j).injective
    exact Subtype.ext ((internal_keptDiagram e j i).trans (restrictPair_apply _ _ i).symm)
  have hi := hh.isFullyPairedOn
  rw [he, show relIcc univ a b = Icc a b by ext; simp] at hi
  exact extract_fuel_sufficient _ ⟨_, _, transport_interval (e j) _ h.1 hi⟩

private theorem cross_iff {D : ChainDiagram m} (s : Slot m) :
    s ∈ D.crossReps ↔ s.1 < (D.partner s).1 := by
  simp only [crossReps, mem_filter, mem_univ, true_and, slotKey, Prod.Lex.lt_iff,
    ofLex_toLex, ← Fin.lt_def, Fin.val_inj]
  exact ⟨fun h => h.2.resolve_right fun he => h.1 he.1, fun h => ⟨h.ne, Or.inl h⟩⟩

theorem survivor_cross : Γ.crossReps = (keptDiagram e).crossReps.image (keep e) := by
  ext s
  rw [mem_image]
  constructor
  · intro hs
    have hh := (Γ.mem_singles_iff s).mpr ((cross_iff _).mp hs).ne'
    obtain ⟨t, rfl⟩ := kept e s (singles_subset_finalActive _ hh)
    rw [cross_iff, ← keep_partner] at hs
    exact ⟨t, (cross_iff _).mpr hs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rw [cross_iff, ← keep_partner]
    exact (cross_iff _).mp ht

end

end Anderson4D.Prop36.Extract
