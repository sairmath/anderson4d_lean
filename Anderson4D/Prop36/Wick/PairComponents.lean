module

public import Anderson4D.Prop36.Wick.Cuts

@[expose] public section

/-!
# Component partitions into pairs

A full pairing of the chains is a diagram with one slot per chain.
Use such a diagram as a witness for a component partition into pairs.
This criterion is independent of extractions inside the original chains.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ}

namespace ChainDiagram

/-- The components form a full pairing of the chains. -/
def PairComponents (Γ : ChainDiagram m) : Prop :=
  ∃ Δ : ChainDiagram (fun _ : Fin r => 1), Δ.Paired ∧ Δ.cuts = Γ.cuts

theorem PairComponents.wickCount_eq_one {Γ : ChainDiagram m} (h : Γ.PairComponents) :
    Γ.wickCount = 1 := by
  obtain ⟨Δ, ⟨ha, κ, hk, hκ⟩, he⟩ := h
  have hr : Γ.Respects = Δ.Respects := by
    funext π
    exact propext (by rw [respects_iff_cuts, respects_iff_cuts, he])
  rw [← ChainDiagram.wickCount_eq_one ha (fun _ => le_rfl) hk hκ]
  unfold wickCount
  congr 1
  ext π
  simp only [mem_filter, hr]

theorem pairComponents_empty {n : Fin 0 → ℕ} (Γ : ChainDiagram n) : Γ.PairComponents := by
  have he : n = fun _ => 1 := funext fun i => Fin.elim0 i
  subst n
  exact ⟨Γ, Γ.paired_empty, rfl⟩

theorem pairComponents_two {n : Fin 2 → ℕ} {Γ : ChainDiagram n} (h : Γ.Connected) :
    Γ.PairComponents := by
  let Δ : ChainDiagram (fun _ : Fin 2 => 1) :=
    { partner := fun s => ⟨Fin.rev s.1, s.2⟩
      partner_partner := by rintro ⟨j, i⟩; simp
      partner_ne := by
        rintro ⟨j, i⟩ he
        exact (by decide : ∀ j : Fin 2, Fin.rev j ≠ j) j (congrArg Sigma.fst he) }
  have ha : Δ.Admissible := by
    intro j a b hab
    obtain ⟨i, hi, _⟩ := hab.2 a le_rfl hab.1
    exact (by decide : ∀ j : Fin 2, Fin.rev j ≠ j) j (congrArg Sigma.fst hi)
  have hc : Δ.Connected := by
    intro f hf i j
    have he : f 1 = f 0 := hf ⟨0, 0⟩
    fin_cases i <;> fin_cases j <;> simp [he]
  refine ⟨Δ, paired_two ha, ?_⟩
  ext f
  simp only [mem_cuts]
  exact ⟨fun hf _ => hc f hf _ _, fun hf _ => h f hf _ _⟩

end ChainDiagram

theorem ChainBlocks.pairComponents_combine {B : Type} (P : ChainBlocks r B)
    (D : ∀ b, ChainDiagram (m ∘ P.idx b)) (h : ∀ b, (D b).PairComponents) :
    (P.combine D).PairComponents := by
  choose E hp he using h
  let n : Fin r → ℕ := fun _ => 1
  refine ⟨P.combine (m := n) E, P.paired_combine hp, ?_⟩
  ext f
  simp only [P.mem_cuts_combine, he]

end

end Anderson4D.Prop36
