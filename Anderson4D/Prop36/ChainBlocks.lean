module

public import Anderson4D.Prop36.MomentDiagram

@[expose] public section

/-!
# Splitting a diagram along a partition of the chains

A partition enumerates each block in increasing order, so restricting a
diagram preserves both internal pairings and the orientation of cross
pairs. Diagrams respecting the partition are in bijection with independent
choices of one diagram in every block.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open ChainDiagram

/-- An indexed partition, with the original order retained inside each block. -/
structure ChainBlocks (r : ℕ) (B : Type) where
  size : B → ℕ
  enum : (Σ b, Fin (size b)) ≃ Fin r
  mono : ∀ b, StrictMono (fun j => enum ⟨b, j⟩)

namespace ChainBlocks

variable {r : ℕ} {B : Type} (P : ChainBlocks r B) {m : Fin r → ℕ}

/-- Original index of a chain in a block. -/
abbrev idx (b : B) (j : Fin (P.size b)) := P.enum ⟨b, j⟩

/-- Original index of a slot in a block. -/
abbrev embed (b : B) (s : Slot (m ∘ P.idx b)) : Slot m := ⟨P.idx b s.1, s.2⟩

def slots (m : Fin r → ℕ) : (Σ b, Slot (m ∘ P.idx b)) ≃ Slot m :=
  (Equiv.sigmaAssoc (fun b j => Fin (m (P.idx b j)))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun j => Fin (m j)) P.enum)

theorem embed_injective (b : B) : Function.Injective (P.embed (m := m) b) := by
  intro s t h
  have he : (⟨b, s⟩ : Σ b, Slot (m ∘ P.idx b)) = ⟨b, t⟩ := (P.slots m).injective h
  exact eq_of_heq (Sigma.mk.inj he).2

/-- The matching never leaves a block of chains. -/
def Closed (Γ : ChainDiagram m) : Prop :=
  ∀ b (s : Slot (m ∘ P.idx b)), ∃ j, (Γ.partner (P.embed b s)).1 = P.idx b j

variable (D : ∀ b, ChainDiagram (m ∘ P.idx b))

def blockPartner (s : Slot m) : Slot m :=
  P.slots m ((fun t : Σ b, Slot (m ∘ P.idx b) => ⟨t.1, (D t.1).partner t.2⟩)
    ((P.slots m).symm s))

private theorem blockPartner_apply (b : B) (s : Slot (m ∘ P.idx b)) :
    P.blockPartner D (P.embed b s) = P.embed b ((D b).partner s) := by
  change P.blockPartner D (P.slots m ⟨b, s⟩) = _
  unfold blockPartner
  rw [Equiv.symm_apply_apply]
  rfl

/-- Disjoint union of diagrams on the blocks. -/
def combine : ChainDiagram m where
  partner := P.blockPartner D
  partner_partner s := by
    obtain ⟨⟨b, t⟩, rfl⟩ := (P.slots m).surjective s
    change P.blockPartner D (P.blockPartner D (P.embed b t)) = P.embed b t
    rw [blockPartner_apply, blockPartner_apply, partner_partner]
  partner_ne s := by
    obtain ⟨⟨b, t⟩, rfl⟩ := (P.slots m).surjective s
    change P.blockPartner D (P.embed b t) ≠ P.embed b t
    rw [blockPartner_apply]
    exact (P.embed_injective b).ne ((D b).partner_ne t)

theorem partner_combine (b : B) (s : Slot (m ∘ P.idx b)) :
    (P.combine D).partner (P.embed b s) = P.embed b ((D b).partner s) :=
  P.blockPartner_apply D b s

theorem closed_combine : P.Closed (P.combine D) := by
  intro b s
  rw [partner_combine]
  exact ⟨_, rfl⟩

theorem combine_injective : Function.Injective (P.combine (m := m)) := by
  intro E F h
  funext b
  apply ChainDiagram.ext
  funext s
  apply P.embed_injective b
  rw [← P.partner_combine E, ← P.partner_combine F, h]

theorem exists_combine {Γ : ChainDiagram m} (h : P.Closed Γ) :
    ∃ E, P.combine E = Γ := by
  have hex (b : B) (s : Slot (m ∘ P.idx b)) :
      ∃ t : Slot (m ∘ P.idx b), Γ.partner (P.embed b s) = P.embed b t := by
    obtain ⟨j, hj⟩ := h b s
    generalize Γ.partner (P.embed b s) = u at hj ⊢
    rcases u with ⟨k, i⟩
    change k = _ at hj
    subst k
    exact ⟨⟨j, i⟩, rfl⟩
  choose p hp using hex
  let E : ∀ b, ChainDiagram (m ∘ P.idx b) := fun b =>
    { partner := p b
      partner_partner := fun s => P.embed_injective b (by rw [← hp, ← hp, Γ.partner_partner])
      partner_ne := fun s he => Γ.partner_ne (P.embed b s) (by rw [hp, he]) }
  refine ⟨E, ChainDiagram.ext ?_⟩
  funext s
  obtain ⟨⟨b, t⟩, rfl⟩ := (P.slots m).surjective s
  exact (P.partner_combine E b t).trans (hp b t).symm

theorem internal_combine (b : B) (j : Fin (P.size b)) :
    (P.combine D).internal (P.idx b j) = (D b).internal j := by
  apply PartialPairing.ext
  intro i
  by_cases h : (D b).internal j i = i
  · rw [h]
    apply PartialPairing.mem_singles.mp
    apply ((P.combine D).mem_singles_iff (P.embed b ⟨j, i⟩)).mpr
    rw [partner_combine]
    exact (P.mono b).injective.ne (((D b).mem_singles_iff ⟨j, i⟩).mp
      (PartialPairing.mem_singles.mpr h))
  · apply (P.combine D).internal_of_partner
    exact (P.partner_combine D b ⟨j, i⟩).trans
      (congrArg (P.embed b) ((D b).partner_of_internal h))

theorem admissible_combine :
    (P.combine D).Admissible ↔ ∀ b, (D b).Admissible := by
  simp only [admissible_iff_extract_eq_nil]
  constructor
  · intro h b j
    rw [← P.internal_combine D]
    exact h _
  · intro h j
    obtain ⟨⟨b, i⟩, rfl⟩ := P.enum.surjective j
    exact (congrArg extract (P.internal_combine D b i)).trans (h b i)

private theorem slotKey_lt_iff (b : B) (s t : Slot (m ∘ P.idx b)) :
    slotKey (P.embed b s) < slotKey (P.embed b t) ↔ slotKey s < slotKey t := by
  have h : StrictMono (P.idx b) := P.mono b
  simp only [slotKey, Prod.Lex.lt_iff, ofLex_toLex, embed, ← Fin.lt_def, Fin.val_inj,
    h.lt_iff_lt, h.injective.eq_iff]

theorem prod_crossReps_combine [Fintype B] {A : Type*} [CommMonoid A]
    (f : Slot m → Slot m → A) :
    (∏ s ∈ (P.combine D).crossReps, f s ((P.combine D).partner s)) =
      ∏ b, ∏ s ∈ (D b).crossReps, f (P.embed b s) (P.embed b ((D b).partner s)) := by
  simp only [crossReps, Finset.prod_filter]
  rw [← Equiv.prod_comp (P.slots m), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun s _ => ?_
  have h : StrictMono (P.idx b) := P.mono b
  have he : P.slots m ⟨b, s⟩ = P.embed b s := rfl
  rw [he, P.partner_combine D]
  simp only [P.slotKey_lt_iff]
  simp only [embed, ne_eq, h.injective.eq_iff]

end ChainBlocks

end

end Anderson4D.Prop36
