module

public import Anderson4D.Prop36.Extract.Full

@[expose] public section

/-!
# Adjacent internal pairs give serial extractions

The test is on the original partial pairing. The selector removes just
one pair at each step, even for arbitrarily long strings of adjacent
pairs separated by surviving slots.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset Filter Topology

variable {m : ℕ} {κ : PartialPairing (Fin m)} {A R : Finset (Fin m)}
  {l : List (Fin m × Fin m)}

def Adjacent (κ : PartialPairing (Fin m)) : Prop :=
  ∀ i, i < κ i → (κ i).val = i.val + 1

theorem Piece.adjacent {p : Fin m × Fin m} (hp : Piece κ A p) (ha : Adjacent κ) :
    κ p.1 = p.2 ∧ p.1 < p.2 := by
  have hv := hp.valid
  have h1 := hv.left_mem_relIcc
  have h2 := hv.isFullyPairedOn.apply_mem h1
  have hle := (mem_relIcc.mp h2).2
  have hlt := lt_of_le_of_ne hle.1 (hv.isFullyPairedOn.ne_of_mem h1).symm
  have had := ha p.1 hlt
  have hs : IsRelFullyPaired κ (trace A p) p.1 (κ p.1) := by
    refine ⟨h1, h2, hlt.le, ?_, ?_⟩
    · exact fun i hi => hv.isFullyPairedOn.ne_of_mem (mem_relIcc.mp hi).1
    intro i hi
    have hr := (mem_relIcc.mp hi).2
    rcases (show i = p.1 ∨ i = κ p.1 by omega) with rfl|rfl
    · exact mem_relIcc.mpr ⟨h2, hlt.le, le_rfl⟩
    · rw [κ.apply_apply]
      exact mem_relIcc.mpr ⟨h1, le_rfl, hlt.le⟩
  have he := hp.primitive _ _ hs
  have hm : p.2 ∈ relIcc (trace A p) p.1 (κ p.1) := by rw [he]; exact hv.right_mem_relIcc
  have h := le_antisymm hle.2 (mem_relIcc.mp hm).2.2
  exact ⟨h, h ▸ hlt⟩

theorem Plan.adjacent (ht : Plan κ A l R) (ha : Adjacent κ) :
    ∀ p ∈ l, κ p.1 = p.2 ∧ p.1 < p.2 := by
  induction ht with
  | nil => simp
  | step hp _ ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact hp.adjacent ha
    exact ih p h

theorem Adjacent.serial (ha : Adjacent κ) : Serial (extract κ) := by
  have ht : Plan κ univ (extract κ) (finalActive κ) := plan_aux κ m _
  intro p hp q hq hlt
  obtain ⟨he, hle⟩ := ht.adjacent ha p hp
  obtain ⟨hf, hlf⟩ := ht.adjacent ha q hq
  have had := ha q.1 (hf.symm ▸ hlf)
  rw [hf] at had
  have hne : p.2 ≠ q.1 := by
    intro h
    have hs := κ.apply_apply p.1
    rw [he, h, hf] at hs
    omega
  omega

def adjacentFour : PartialPairing (Fin 4) := ⟨![1, 0, 3, 2], by decide⟩

def aabbDiagram : Block 4 := asBlock adjacentFour (by unfold PartialPairing.IsFull; decide)

theorem aabb_limit (ρ : SmoothCutoff) (u : Fin 1 → Z4 × Z4) :
    Tendsto (scaledSpatial ρ u aabbDiagram) (𝓝[>] 0) (𝓝 0) := by
  apply serial_mean_limit ρ _ _ (by decide)
  apply Adjacent.serial
  have he : aabbDiagram.internal 0 = adjacentFour :=
    PartialPairing.ext (internal_asBlock _ _)
  rw [he]
  unfold Adjacent
  decide

end

end Anderson4D.Prop36.Extract
