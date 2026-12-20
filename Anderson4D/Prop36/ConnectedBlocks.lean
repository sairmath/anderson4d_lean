module

public import Anderson4D.Prop36.PairBlocks

@[expose] public section

/-!
# Connected components of chain diagrams

Connectivity is stated by the two-colour test on chains. A colouring
constant across matched slots partitions the diagram into two smaller
ones whenever both colours occur. A full pairing of chains on each side
then gives a full pairing on their union.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

variable {r : ℕ} {m : Fin r → ℕ}

namespace ChainDiagram

/-- No nontrivial cut of the chains separates the diagram. -/
def Connected (Γ : ChainDiagram m) : Prop :=
  ∀ f : Fin r → Bool, (∀ s, f (Γ.partner s).1 = f s.1) → ∀ i j, f i = f j

/-- Diagrams that survive in the limiting moment. -/
def Paired (Γ : ChainDiagram m) : Prop :=
  Γ.Admissible ∧ ∃ κ : PartialPairing (Fin r), κ.IsFull ∧ Γ.Respects κ

theorem paired_empty {n : Fin 0 → ℕ} (Γ : ChainDiagram n) : Γ.Paired :=
  ⟨fun i => Fin.elim0 i, PartialPairing.id, fun i => Fin.elim0 i, fun s => Fin.elim0 s.1⟩

theorem paired_two {n : Fin 2 → ℕ} {Γ : ChainDiagram n} (h : Γ.Admissible) : Γ.Paired := by
  let κ : PartialPairing (Fin 2) := ⟨Fin.rev, Fin.rev_rev⟩
  have hκ : ∀ i : Fin 2, Fin.rev i ≠ i := by decide
  have he : ∀ i j : Fin 2, j ≠ i → Fin.rev i = j := by decide
  exact ⟨h, κ, hκ, fun s => he s.1 (Γ.partner s).1⟩

end ChainDiagram

namespace ChainBlocks

variable {B : Type} (P : ChainBlocks r B)

private def sumPairing (κ : ∀ b, PartialPairing (Fin (P.size b))) : PartialPairing (Fin r) :=
  PartialPairing.congr P.enum
    ⟨fun a => ⟨a.1, κ a.1 a.2⟩, by rintro ⟨b, j⟩; simp⟩

private theorem sumPairing_idx (κ : ∀ b, PartialPairing (Fin (P.size b)))
    (b : B) (i : Fin (P.size b)) :
    P.sumPairing κ (P.idx b i) = P.idx b (κ b i) := by
  rw [sumPairing, PartialPairing.congr_apply_apply, idx, Equiv.symm_apply_apply]
  rfl

theorem paired_combine {D : ∀ b, ChainDiagram (m ∘ P.idx b)}
    (h : ∀ b, (D b).Paired) : (P.combine D).Paired := by
  choose κ hk hc using fun b => (h b).2
  refine ⟨(P.admissible_combine D).mpr (fun b => (h b).1), P.sumPairing κ, ?_, ?_⟩
  · intro i
    obtain ⟨⟨b, j⟩, rfl⟩ := P.enum.surjective i
    change P.sumPairing κ (P.idx b j) ≠ P.idx b j
    rw [sumPairing_idx]
    exact (P.mono b).injective.ne (hk b j)
  · intro s
    obtain ⟨⟨b, t⟩, rfl⟩ := (P.slots m).surjective s
    change ((P.combine D).partner (P.embed b t)).1 ≠ P.idx b t.1 →
      P.sumPairing κ (P.idx b t.1) = ((P.combine D).partner (P.embed b t)).1
    rw [P.partner_combine, P.sumPairing_idx]
    exact fun hne => congrArg (P.idx b) (hc b t (mt (congrArg (P.idx b)) hne))

def fiber (f : Fin r → Bool) (b : Bool) := Finset.univ.filter fun i => f i = b

def colorEnum (f : Fin r → Bool) (b : Bool) :
    Fin (fiber f b).card ≃ {i // f i = b} :=
  ((fiber f b).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by simp [fiber])

/-- Partition by a Boolean colouring, enumerating both fibres in chain order. -/
def cut (f : Fin r → Bool) : ChainBlocks r Bool where
  size b := (fiber f b).card
  enum := (Equiv.sigmaCongrRight (colorEnum f)).trans (Equiv.sigmaFiberEquiv f)
  mono b := ((fiber f b).orderEmbOfFin rfl).strictMono

theorem cut_color (f : Fin r → Bool) (b : Bool) (i : Fin ((cut f).size b)) :
    f ((cut f).idx b i) = b :=
  (colorEnum f b i).property

theorem cut_size_lt {f : Fin r → Bool} {i j : Fin r} (h : f i ≠ f j) (b : Bool) :
    (cut f).size b < r := by
  have he : fiber f b ≠ Finset.univ := by
    intro heq
    have hall (k : Fin r) : f k = b := (Finset.mem_filter.mp
      (show k ∈ fiber f b by rw [heq]; exact Finset.mem_univ _)).2
    exact h ((hall i).trans (hall j).symm)
  change (fiber f b).card < r
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ (fiber f b)) he)

theorem closed_cut {Γ : ChainDiagram m} {f : Fin r → Bool}
    (h : ∀ s, f (Γ.partner s).1 = f s.1) : (cut f).Closed Γ := by
  intro b s
  have hc : f (Γ.partner ((cut f).embed b s)).1 = b :=
    (h _).trans (cut_color f b s.1)
  obtain ⟨i, hi⟩ := (colorEnum f b).surjective ⟨_, hc⟩
  exact ⟨i, (congrArg Subtype.val hi).symm⟩

end ChainBlocks

end

end Anderson4D.Prop36
