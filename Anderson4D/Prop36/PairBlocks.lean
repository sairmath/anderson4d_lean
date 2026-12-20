module

public import Anderson4D.Prop36.ChainBlocks

@[expose] public section

/-!
# Partitions into pairs of chains

A full pairing contributes a diagram exactly when every cross edge
respects it. Each positive-length chain of an admissible diagram has a
cross edge, so at most one full pairing can contribute such a diagram.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

variable {r : ℕ} {m : Fin r → ℕ}

namespace ChainDiagram

/-- Every cross edge connects chains paired by `κ`. -/
def Respects (Γ : ChainDiagram m) (κ : PartialPairing (Fin r)) : Prop :=
  ∀ s, (Γ.partner s).1 ≠ s.1 → κ s.1 = (Γ.partner s).1

instance (Γ : ChainDiagram m) (κ : PartialPairing (Fin r)) : Decidable (Γ.Respects κ) := by
  unfold Respects
  infer_instance

theorem exists_cross {Γ : ChainDiagram m} (h : Γ.Admissible) {j : Fin r} (hj : 1 ≤ m j) :
    ∃ i : Fin (m j), (Γ.partner ⟨j, i⟩).1 ≠ j := by
  by_contra! hn
  refine h j ⟨0, hj⟩ ⟨m j - 1, by omega⟩ ⟨Nat.zero_le _, ?_⟩
  intro i _ _
  have hi := hn i
  generalize Γ.partner ⟨j, i⟩ = s at hi ⊢
  rcases s with ⟨k, l⟩
  change k = j at hi
  subst k
  exact ⟨l, rfl, Nat.zero_le _, show l.val ≤ m j - 1 by omega⟩

theorem respects_unique {Γ : ChainDiagram m} (h : Γ.Admissible) (hm : ∀ i, 1 ≤ m i)
    {κ π : PartialPairing (Fin r)} (hk : Γ.Respects κ) (hp : Γ.Respects π) : κ = π := by
  apply PartialPairing.ext
  intro i
  obtain ⟨j, hj⟩ := exists_cross h (hm i)
  exact (hk ⟨i, j⟩ hj).trans (hp ⟨i, j⟩ hj).symm

end ChainDiagram

namespace ChainBlocks

variable {κ : PartialPairing (Fin r)}

/-- Smaller endpoints of the pairs, in the convention of `prop36WickSum`. -/
abbrev Reps (κ : PartialPairing (Fin r)) := ↥(κ.pairSupport.filter fun i => i < κ i)

theorem rep_lt (b : Reps κ) : b.val < κ b.val := (Finset.mem_filter.mp b.property).2

def endpoints (κ : PartialPairing (Fin r)) (p : Σ _ : Reps κ, Fin 2) : Fin r :=
  ![p.1.val, κ p.1.val] p.2

theorem endpoints_bijective (hk : κ.IsFull) : Function.Bijective (endpoints κ) := by
  constructor
  · rintro ⟨b, i⟩ ⟨c, j⟩
    have hb := rep_lt b
    have hc := rep_lt c
    fin_cases i <;> fin_cases j <;> simp only [endpoints, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
    · intro h
      rw [Subtype.ext h]
    · intro h
      rw [h, κ.apply_apply] at hb
      exact (hb.not_ge hc.le).elim
    · intro h
      rw [← h, κ.apply_apply] at hc
      exact (hc.not_ge hb.le).elim
    · intro h
      rw [Subtype.ext (κ.injective h)]
  · intro i
    rcases lt_or_gt_of_ne (hk i) with h|h
    · have hi : κ i < κ (κ i) := by simpa using h
      refine ⟨⟨⟨κ i, Finset.mem_filter.mpr
        ⟨PartialPairing.mem_pairSupport.mpr (hk _), hi⟩⟩, 1⟩, ?_⟩
      exact κ.apply_apply i
    · exact ⟨⟨⟨i, Finset.mem_filter.mpr
        ⟨PartialPairing.mem_pairSupport.mpr (hk _), h⟩⟩, 0⟩, rfl⟩

/-- The partition of chains induced by a full pairing. -/
def pairs (hk : κ.IsFull) : ChainBlocks r (Reps κ) where
  size _ := 2
  enum := Equiv.ofBijective _ (endpoints_bijective hk)
  mono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact rep_lt b | contradiction

theorem closed_pairs_iff (hk : κ.IsFull) (Γ : ChainDiagram m) :
    (pairs hk).Closed Γ ↔ Γ.Respects κ := by
  constructor
  · intro h s
    obtain ⟨⟨b, t⟩, rfl⟩ := ((pairs hk).slots m).surjective s
    obtain ⟨j, hj⟩ := h b t
    change (Γ.partner ((pairs hk).embed b t)).1 ≠ (pairs hk).idx b t.1 →
      κ ((pairs hk).idx b t.1) = (Γ.partner ((pairs hk).embed b t)).1
    rw [hj]
    change ![b.val, κ b.val] j ≠ ![b.val, κ b.val] t.1 →
      κ (![b.val, κ b.val] t.1) = ![b.val, κ b.val] j
    generalize (t.1 : Fin 2) = i
    fin_cases i <;> fin_cases j <;> simp
    · exact fun _ => rfl
    · exact fun _ => κ.apply_apply _
  · intro h b s
    by_cases he : (Γ.partner ((pairs hk).embed b s)).1 = (pairs hk).idx b s.1
    · exact ⟨_, he⟩
    rw [← h _ he]
    change ∃ j : Fin 2, κ (![b.val, κ b.val] s.1) = ![b.val, κ b.val] j
    generalize (s.1 : Fin 2) = i
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨0, κ.apply_apply _⟩

end ChainBlocks

end

end Anderson4D.Prop36
