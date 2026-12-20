module

public import Anderson4D.Prop36.MomentDiagram

@[expose] public section

/-!
# Splitting chain diagrams at the singles

For fixed pairings on the chains, the remaining freedom is precisely a
matching on their singles with no within-chain edge. We work on the
subtype of the original slot space so that the same spatial coordinates
and lexicographic keys apply before and after splitting.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.ChainDiagram

noncomputable section

variable {r : ℕ} {m : Fin r → ℕ}

/-- The disjoint union of the singles of the internal pairings. -/
abbrev Single (κ : ∀ j, PartialPairing (Fin (m j))) :=
  {s : Slot m // s.2 ∈ (κ s.1).singles}

/-- An involution on the singles that always changes chain, hence is full. -/
abbrev CrossMatching (κ : ∀ j, PartialPairing (Fin (m j))) :=
  {π : PartialPairing (Single κ) // ∀ s, (π s).val.1 ≠ s.val.1}

variable {κ : ∀ j, PartialPairing (Fin (m j))}

theorem crossMatching_isFull (π : CrossMatching κ) : π.val.IsFull :=
  fun s h => π.property s (congrArg (fun t : Single κ => t.val.1) h)

def joinedPartner (π : CrossMatching κ) (s : Slot m) : Slot m :=
  if h : s.2 ∈ (κ s.1).singles then (π.val ⟨s, h⟩).val else ⟨s.1, κ s.1 s.2⟩

private theorem joinedPartner_single (π : CrossMatching κ) (s : Single κ) :
    joinedPartner π s.val = (π.val s).val := by
  rw [joinedPartner, dite_eq_left s.property]

private theorem joinedPartner_pair (π : CrossMatching κ) {j : Fin r} {i : Fin (m j)}
    (h : κ j i ≠ i) : joinedPartner π ⟨j, i⟩ = ⟨j, κ j i⟩ :=
  dite_eq_right (mt PartialPairing.mem_singles.mp h)

/-- Reassemble a diagram by following the cross matching at singles and
the original chain pairing everywhere else. -/
def join (π : CrossMatching κ) : ChainDiagram m where
  partner := joinedPartner π
  partner_partner := by
    rintro ⟨j, i⟩
    by_cases h : κ j i = i
    · let s : Single κ := ⟨⟨j, i⟩, PartialPairing.mem_singles.mpr h⟩
      change joinedPartner π (joinedPartner π s.val) = s.val
      rw [joinedPartner_single, joinedPartner_single, PartialPairing.apply_apply]
    · have h' : κ j (κ j i) ≠ κ j i := by rwa [PartialPairing.apply_apply, ne_comm]
      rw [joinedPartner_pair π h, joinedPartner_pair π h', PartialPairing.apply_apply]
  partner_ne := by
    rintro ⟨j, i⟩ he
    by_cases h : κ j i = i
    · let s : Single κ := ⟨⟨j, i⟩, PartialPairing.mem_singles.mpr h⟩
      change joinedPartner π s.val = s.val at he
      rw [joinedPartner_single] at he
      exact π.property s (congrArg Sigma.fst he)
    · rw [joinedPartner_pair π h] at he
      exact h (eq_of_heq (Sigma.mk.inj he).2)

theorem join_partner_single (π : CrossMatching κ) (s : Single κ) :
    (join π).partner s.val = (π.val s).val :=
  joinedPartner_single π s

theorem join_partner_pair (π : CrossMatching κ) {j : Fin r} {i : Fin (m j)}
    (h : κ j i ≠ i) : (join π).partner ⟨j, i⟩ = ⟨j, κ j i⟩ :=
  joinedPartner_pair π h

@[simp] theorem internal_join (π : CrossMatching κ) : (join π).internal = κ := by
  funext j
  apply PartialPairing.ext
  intro i
  by_cases h : κ j i = i
  · let s : Single κ := ⟨⟨j, i⟩, PartialPairing.mem_singles.mpr h⟩
    rw [h]
    apply PartialPairing.mem_singles.mp
    apply ((join π).mem_singles_iff s.val).mpr
    rw [join_partner_single]
    exact π.property s
  · exact (join π).internal_of_partner (join_partner_pair π h)

variable (Γ : ChainDiagram m)

theorem single_cross (h : Γ.internal = κ) (s : Single κ) :
    (Γ.partner s.val).1 ≠ s.val.1 := by
  rw [← Γ.mem_singles_iff, h]
  exact s.property

theorem partner_single (h : Γ.internal = κ) (s : Single κ) :
    (Γ.partner s.val).2 ∈ (κ (Γ.partner s.val).1).singles := by
  rw [← congrFun h (Γ.partner s.val).1, Γ.mem_singles_iff, Γ.partner_partner]
  exact (Γ.single_cross h s).symm

/-- Restrict a diagram to the singles of its prescribed internal pairings. -/
def splitCross (h : Γ.internal = κ) : CrossMatching κ :=
  ⟨⟨fun s => ⟨Γ.partner s.val, Γ.partner_single h s⟩,
    fun s => Subtype.ext (Γ.partner_partner s.val)⟩, Γ.single_cross h⟩

theorem splitCross_apply (h : Γ.internal = κ) (s : Single κ) :
    ((Γ.splitCross h).val s).val = Γ.partner s.val := rfl

theorem join_splitCross (h : Γ.internal = κ) : join (Γ.splitCross h) = Γ := by
  apply ChainDiagram.ext
  funext s
  rcases s with ⟨j, i⟩
  by_cases hi : κ j i = i
  · exact join_partner_single (Γ.splitCross h) ⟨⟨j, i⟩, PartialPairing.mem_singles.mpr hi⟩
  · rw [join_partner_pair _ hi]
    have hne : Γ.internal j i ≠ i := by rwa [h]
    exact ((Γ.partner_of_internal hne).trans (by rw [h])).symm

theorem splitCross_join (π : CrossMatching κ) :
    (join π).splitCross (internal_join π) = π := by
  apply Subtype.ext
  apply PartialPairing.ext
  intro s
  exact Subtype.ext (join_partner_single π s)

/-- The matching equivalence with internal pairings held fixed. -/
def fiberEquiv (κ : ∀ j, PartialPairing (Fin (m j))) :
    {Δ : ChainDiagram m // Δ.internal = κ} ≃ CrossMatching κ where
  toFun Δ := Δ.val.splitCross Δ.property
  invFun π := ⟨join π, internal_join π⟩
  left_inv Δ := Subtype.ext (Δ.val.join_splitCross Δ.property)
  right_inv π := splitCross_join π

/-- Reindex the sum over all diagrams by a family of chain pairings
and a cross matching of their singles. -/
def equivInternalCross (m : Fin r → ℕ) :
    ChainDiagram m ≃ Σ κ : ∀ j, PartialPairing (Fin (m j)), CrossMatching κ :=
  (Equiv.sigmaFiberEquiv internal).symm.trans (Equiv.sigmaCongrRight fiberEquiv)

@[simp] theorem equivInternalCross_symm_apply (π : CrossMatching κ) :
    (equivInternalCross m).symm ⟨κ, π⟩ = join π := rfl

/-- Sum over chain pairings first, then over cross matchings. -/
theorem sum_join {A : Type*} [AddCommMonoid A] (f : ChainDiagram m → A) :
    ∑ Δ, f Δ = ∑ κ : ∀ j, PartialPairing (Fin (m j)), ∑ π : CrossMatching κ, f (join π) := by
  rw [← Equiv.sum_comp (equivInternalCross m).symm f, Fintype.sum_sigma]
  rfl

/-- Reindex the product over cross pairs by their single endpoints. -/
theorem prod_crossReps_join {A : Type*} [CommMonoid A] (π : CrossMatching κ)
    (f : Slot m → Slot m → A) :
    ∏ s ∈ (join π).crossReps, f s ((join π).partner s) =
      ∏ s ∈ Finset.univ.filter (fun s : Single κ => slotKey s.val < slotKey (π.val s).val),
        f s.val (π.val s).val := by
  symm
  apply Finset.prod_bij (fun s _ => s.val)
  · intro s hs
    rw [crossReps, Finset.mem_filter, join_partner_single]
    exact ⟨Finset.mem_univ _, (π.property s).symm, (Finset.mem_filter.mp hs).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro t ht
    obtain ⟨_, hne, hlt⟩ := Finset.mem_filter.mp ht
    have ht' := ((join π).mem_singles_iff t).mpr hne.symm
    rw [internal_join] at ht'
    let s : Single κ := ⟨t, ht'⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← join_partner_single]
    exact hlt
  · intro s _
    rw [join_partner_single]

end

end Anderson4D.Prop36.ChainDiagram
