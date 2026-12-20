module

public import Anderson4D.Prop36.Diagram
public import Anderson4D.DetParametrix.Core.Kernels

@[expose] public section

/-!
# Internal and cross pairs in the moment expansion

Restricting a diagram to one chain turns its outgoing edges into singles.
The closed intervals of the diagram are precisely the candidates at the
first step of extraction on the internal pairing.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

namespace ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

def inside (j : Fin r) (i : Fin (m j)) : Fin (m j) :=
  if h : ∃ k : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, k⟩ then h.choose else i

private theorem inside_of_partner {j : Fin r} {i k : Fin (m j)}
    (h : Γ.partner ⟨j, i⟩ = ⟨j, k⟩) : Γ.inside j i = k := by
  have he : ∃ k : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, k⟩ := ⟨k, h⟩
  rw [inside, dite_eq_left he]
  exact eq_of_heq (Sigma.mk.inj (he.choose_spec.symm.trans h)).2

/-- Internal pairs of chain `j`. A slot paired outside the chain is a single. -/
def internal (j : Fin r) : PartialPairing (Fin (m j)) where
  toFun := Γ.inside j
  involutive i := by
    by_cases h : ∃ k : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, k⟩
    · obtain ⟨k, hk⟩ := h
      rw [Γ.inside_of_partner hk]
      exact Γ.inside_of_partner (hk ▸ Γ.partner_partner ⟨j, i⟩)
    · have hi : Γ.inside j i = i := dite_eq_right h
      rw [hi, hi]

theorem internal_of_partner {j : Fin r} {i k : Fin (m j)}
    (h : Γ.partner ⟨j, i⟩ = ⟨j, k⟩) : Γ.internal j i = k :=
  Γ.inside_of_partner h

theorem partner_of_internal {j : Fin r} {i : Fin (m j)} (h : Γ.internal j i ≠ i) :
    Γ.partner ⟨j, i⟩ = ⟨j, Γ.internal j i⟩ := by
  by_cases he : ∃ k : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, k⟩
  · obtain ⟨k, hk⟩ := he
    rw [Γ.internal_of_partner hk, hk]
  · exact (h (show Γ.inside j i = i from dite_eq_right he)).elim

theorem mem_singles_iff (s : Slot m) :
    s.2 ∈ (Γ.internal s.1).singles ↔ (Γ.partner s).1 ≠ s.1 := by
  rcases s with ⟨j, i⟩
  rw [PartialPairing.mem_singles]
  constructor
  · intro hi heq
    generalize hp : Γ.partner ⟨j, i⟩ = t at heq
    rcases t with ⟨k, l⟩
    change k = j at heq
    subst k
    have hl := (Γ.internal_of_partner hp).symm.trans hi
    exact Γ.partner_ne _ (hl ▸ hp)
  · exact fun h => by
      by_contra hi
      apply h
      rw [Γ.partner_of_internal hi]

/-- Cross pairs, represented by the lexicographically smaller slot. -/
def crossReps : Finset (Slot m) :=
  Finset.univ.filter fun s => s.1 ≠ (Γ.partner s).1 ∧ slotKey s < slotKey (Γ.partner s)

theorem isClosedInterval_iff (j : Fin r) (a b : Fin (m j)) :
    Γ.IsClosedInterval j a b ↔ IsRelFullyPaired (Γ.internal j) Finset.univ a b := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, hab, ?_, ?_⟩
    · intro i hi he
      obtain ⟨k, hk, _⟩ := h i (mem_relIcc.mp hi).2.1 (mem_relIcc.mp hi).2.2
      have hki := (Γ.internal_of_partner hk).symm.trans he
      exact Γ.partner_ne _ (hki ▸ hk)
    · intro i hi
      obtain ⟨k, hk, hlo, hhi⟩ := h i (mem_relIcc.mp hi).2.1 (mem_relIcc.mp hi).2.2
      rw [Γ.internal_of_partner hk]
      exact mem_relIcc.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
  · intro h
    refine ⟨h.le, fun i ha hb => ?_⟩
    have hi := mem_relIcc.mpr ⟨Finset.mem_univ i, ha, hb⟩
    exact ⟨_, Γ.partner_of_internal (h.isFullyPairedOn.ne_of_mem hi),
      (mem_relIcc.mp (h.isFullyPairedOn.apply_mem hi)).2⟩

private theorem extract_ne_nil {n : ℕ} (κ : PartialPairing (Fin n))
    (h : ∃ a b, IsRelFullyPaired κ Finset.univ a b) : extract κ ≠ [] := by
  cases n with
  | zero => exact Fin.elim0 h.choose
  | succ n => rw [extract, extractAux_succ_pos n h]; exact List.cons_ne_nil _ _

/-- Admissibility is exactly the absence of extracted blocks on all chains. -/
theorem admissible_iff_extract_eq_nil :
    Γ.Admissible ↔ ∀ j, extract (Γ.internal j) = [] := by
  constructor
  · intro h j
    apply extractAux_nil_of_no_candidate
    rintro ⟨a, b, hab⟩
    exact h j a b ((Γ.isClosedInterval_iff j a b).mpr hab)
  · intro h j a b hab
    exact extract_ne_nil _ ⟨a, b, (Γ.isClosedInterval_iff j a b).mp hab⟩ (h j)

end ChainDiagram

/-- Deterministic contribution of a diagram, including the internal
renormalization factors and one covariance per cross pair. -/
def diagramValue (ρ : SmoothCutoff) (ε : ℝ) {r : ℕ} (m : Fin r → ℕ)
    (modes : Fin r → Z4 × Z4) (Γ : ChainDiagram m) : ℂ :=
  ∫ x : Fin r → T4, ∫ y : Fin r → T4, ∫ v : Slot m → T4,
    ((∏ j, charT4 (modes j).1 (x j) * charT4 (modes j).2 (y j) *
        (detIntegrand ρ ε (m j) (Γ.internal j) (assemble (x j) (y j) (fun i => v ⟨j, i⟩)) : ℂ)) *
      ∏ s ∈ Γ.crossReps, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ))
    ∂(Measure.pi fun _ => paperMeasure) ∂(Measure.pi fun _ => paperMeasure)
    ∂(Measure.pi fun _ => paperMeasure)

end

end Anderson4D.Prop36
