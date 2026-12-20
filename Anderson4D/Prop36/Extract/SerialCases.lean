module

public import Anderson4D.Prop36.Extract.Adjacent
public import Anderson4D.Prop36.Extract.Limits
public import Anderson4D.Prop36.Extract.Three

@[expose] public section

/-!
# Unconditional applications of the serial limit

All connected families with at least two chains and at most four
slots per chain are covered. At higher orders the adjacency criterion
also covers the example with two serial pairs followed by a cross slot.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}

theorem serial_of_length {n : ℕ} {l : List (Fin n × Fin n)} (h : l.length ≤ 1) :
    Serial l := by
  cases l with
  | nil => simp [Serial]
  | cons p l =>
    cases l with
    | nil => simp [Serial]
    | cons => simp at h

theorem small_connected_limit (ρ : SmoothCutoff) (hr : 2 ≤ r)
    (hm : ∀ j, 1 ≤ m j) (h4 : ∀ j, m j ≤ 4)
    (u : Fin r → Z4 × Z4) (hc : Γ.Connected) (hn : ¬ Γ.Admissible) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  refine serial_limit ρ (by omega) hm u hc hn fun j => serial_of_length ?_
  have he := extract_reduction_budget (Γ.internal j)
  have hp := card_pos.mpr (final_nonempty hr hc j)
  have := h4 j
  omega

theorem adjacent_limit (ρ : SmoothCutoff) (hr : 1 ≤ r)
    (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4) (hc : Γ.Connected) (hn : ¬ Γ.Admissible)
    (ha : ∀ j, Adjacent (Γ.internal j)) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) :=
  serial_limit ρ hr hm u hc hn (fun j => (ha j).serial)

namespace SerialExample

abbrev S := Slot (twoChains 5 1)

def slot (i : Fin 5) : S := ⟨0, i⟩

def other : S := ⟨1, (0 : Fin 1)⟩

def diagram : ChainDiagram (twoChains 5 1) where
  partner s := if s = slot 0 then slot 1 else if s = slot 1 then slot 0 else
    if s = slot 2 then slot 3 else if s = slot 3 then slot 2 else
    if s = slot 4 then other else slot 4
  partner_partner := by decide
  partner_ne := by decide

def pairs : PartialPairing (Fin 5) := ⟨![1, 0, 3, 2, 4], by decide⟩

theorem connected : diagram.Connected := by
  intro f h i j
  have he : f 1 = f 0 := h (slot 4)
  fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | rfl

theorem adjacent : ∀ j, Adjacent (diagram.internal j) := by
  intro j
  fin_cases j
  · change Adjacent (diagram.internal 0)
    rw [internal_eq diagram 0 pairs (by decide)]
    change Adjacent pairs
    unfold Adjacent
    decide
  · change Adjacent (diagram.internal 1)
    have he : diagram.internal 1 = PartialPairing.id := internal_one _
    rw [he]
    intro i hi
    exact (lt_irrefl _ hi).elim

end SerialExample

theorem aabbc_limit (ρ : SmoothCutoff) (u : Fin 2 → Z4 × Z4) :
    Tendsto (scaledSpatial ρ u SerialExample.diagram) (𝓝[>] 0) (𝓝 0) :=
  adjacent_limit ρ (by decide) (by decide) u SerialExample.connected (by decide)
    SerialExample.adjacent

end

end Anderson4D.Prop36.Extract
