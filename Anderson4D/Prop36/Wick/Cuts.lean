module

public import Anderson4D.Prop36.WickReduction

@[expose] public section

/-!
# Grouping chain diagrams by connected components

The set of closed Boolean cuts determines the component partition. It
also determines the multiplicity in the Wick sum, including the case
of isolated chains. On splitting along a closed cut, a fibre of the
partition map becomes the product of the two smaller fibres.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset

variable {r : ℕ} {m : Fin r → ℕ}

namespace ChainDiagram

instance (Γ : ChainDiagram m) : Decidable Γ.Connected := by
  unfold Connected
  infer_instance

/-- The two-colourings of chains that are constant on components. -/
def cuts (Γ : ChainDiagram m) : Finset (Fin r → Bool) :=
  univ.filter fun f => ∀ s, f (Γ.partner s).1 = f s.1

theorem mem_cuts {Γ : ChainDiagram m} {f : Fin r → Bool} :
    f ∈ Γ.cuts ↔ ∀ s, f (Γ.partner s).1 = f s.1 := by simp [cuts]

variable {Γ Δ : ChainDiagram m}

theorem cuts_eq_iff_connected (hc : Γ.Connected) :
    Δ.cuts = Γ.cuts ↔ Δ.Connected := by
  constructor
  · intro h f hf
    exact hc f (mem_cuts.mp (h ▸ (mem_cuts.mpr hf : f ∈ Δ.cuts)))
  · intro hd
    ext f
    simp only [mem_cuts]
    exact ⟨fun hf _ => hd f hf _ _, fun hf _ => hc f hf _ _⟩

theorem respects_iff_cuts {κ : PartialPairing (Fin r)} :
    Γ.Respects κ ↔ ∀ f : Fin r → Bool, (∀ i, f (κ i) = f i) → f ∈ Γ.cuts := by
  constructor
  · intro h f hf
    apply mem_cuts.mpr
    intro s
    by_cases he : (Γ.partner s).1 = s.1
    · rw [he]
    · rw [← h s he, hf]
  · intro h s hs
    let f := fun i => decide (i = s.1 ∨ i = κ s.1)
    have hf (i) : f (κ i) = f i := by
      have he : κ i = s.1 ↔ i = κ s.1 :=
        ⟨fun hi => by rw [← hi, κ.apply_apply], fun hi => by rw [hi, κ.apply_apply]⟩
      simp only [f, he, κ.injective.eq_iff, or_comm]
    have hm := mem_cuts.mp (h f hf) s
    simpa [f, hs, eq_comm] using hm

theorem wickCount_eq_of_cuts (h : Δ.cuts = Γ.cuts) : Δ.wickCount = Γ.wickCount := by
  have he : Δ.Respects = Γ.Respects := by
    funext κ
    exact propext (by rw [respects_iff_cuts, respects_iff_cuts, h])
  unfold wickCount
  congr 1
  ext κ
  simp only [mem_filter, he]

end ChainDiagram

namespace ChainBlocks

open ChainDiagram

variable {B : Type} (P : ChainBlocks r B) (D E : ∀ b, ChainDiagram (m ∘ P.idx b))

theorem mem_cuts_combine (f : Fin r → Bool) :
    f ∈ (P.combine D).cuts ↔ ∀ b, f ∘ P.idx b ∈ (D b).cuts := by
  simp only [mem_cuts]
  constructor
  · intro h b s
    have hs := h (P.embed b s)
    rw [partner_combine] at hs
    exact hs
  · intro h s
    obtain ⟨⟨b, t⟩, rfl⟩ := (P.slots m).surjective s
    change f ((P.combine D).partner (P.embed b t)).1 = _
    rw [partner_combine]
    exact h b t

private theorem cuts_subset_of_combine
    (h : (P.combine D).cuts ⊆ (P.combine E).cuts) (b : B) :
    (D b).cuts ⊆ (E b).cuts := by
  classical
  intro g hg
  let v : ∀ c, Fin (P.size c) → Bool := fun c =>
    if he : b = c then he ▸ g else fun _ => false
  let f := fun i => v (P.enum.symm i).1 (P.enum.symm i).2
  have hf (c) : f ∘ P.idx c = v c := by
    funext i
    exact congrArg (fun t : Σ c, Fin (P.size c) => v t.1 t.2)
      (P.enum.symm_apply_apply ⟨c, i⟩)
  have hb : f ∘ P.idx b = g := by simp [hf, v]
  rw [← hb]
  apply (P.mem_cuts_combine E f).mp _ b
  apply h
  rw [P.mem_cuts_combine]
  intro c
  by_cases he : b = c
  · subst c
    rwa [hb]
  · rw [hf, show v c = fun _ => false by simp [v, he]]
    exact mem_cuts.mpr fun _ => rfl

theorem cuts_combine_eq_iff :
    (P.combine E).cuts = (P.combine D).cuts ↔ ∀ b, (E b).cuts = (D b).cuts := by
  constructor
  · intro h b
    exact Subset.antisymm (P.cuts_subset_of_combine E D h.le b)
      (P.cuts_subset_of_combine D E h.ge b)
  · intro h
    ext f
    simp only [mem_cuts_combine, h]

theorem exists_combine_of_cuts {f : Fin r → Bool} {Γ Δ : ChainDiagram m}
    (hf : f ∈ Γ.cuts) (he : Δ.cuts = Γ.cuts) :
    ∃ E, (cut f).combine E = Δ :=
  (cut f).exists_combine (closed_cut (mem_cuts.mp (he.symm ▸ hf)))

end ChainBlocks

end

end Anderson4D.Prop36
