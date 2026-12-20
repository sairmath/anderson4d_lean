module

public import Anderson4D.Prop36.AdmissibleIntegral
public import Anderson4D.Prop36.CovarianceReduction
public import Anderson4D.Prop36.Asymp.Bubble

@[expose] public section

/-!
# Admissible diagrams in the covariance reduction

The internal and cross pairs together give exactly the representatives in
`Γ.vertices`. We use this to transfer the parallel bubble limit to C4.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset ChainDiagram Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

lemma partner_internal_iff (j : Fin r) (i k : Fin (m j)) :
    Γ.partner ⟨j, i⟩ = ⟨j, k⟩ ↔ Γ.internal j i = k ∧ i ≠ k := by
  constructor
  · intro h
    exact ⟨Γ.internal_of_partner h, fun he => Γ.partner_ne _ (he ▸ h)⟩
  · rintro ⟨rfl, h⟩
    exact Γ.partner_of_internal h.symm

lemma crossReps_eq_filter :
    Γ.crossReps = Γ.vertices.filter (fun s => s.1 ≠ (Γ.partner s).1) := by
  ext s
  simp only [crossReps, mem_filter, mem_univ, true_and, slot_mem_vertices_iff]
  refine ⟨fun h => ⟨h.2.le, h.1⟩, fun h => ⟨h.2, h.1.lt_of_ne ?_⟩⟩
  intro he
  exact h.2 (Fin.ext (congrArg (fun x => (ofLex x).1) he))

theorem diagramValue_eq_slotIntegral (ρ : SmoothCutoff) (ε : ℝ) (modes : Fin r → Z4 × Z4)
    (hΓ : Γ.Admissible) :
    diagramValue ρ ε m modes Γ = slotIntegral ρ ε m modes Γ :=
  eq_slotIntegral_of_extract_nil ρ ε modes Γ Γ.internal Γ.crossReps
    (partner_internal_iff Γ) (crossReps_eq_filter Γ) (Γ.admissible_iff_extract_eq_nil.mp hΓ)

theorem etaProduct_eq_vertices (ρ : SmoothCutoff) (ε : ℝ) (w : Slot m → T4) :
    etaProduct ρ ε Γ w = ∏ s ∈ Γ.vertices, (ρ.etaEpsT4 ε (w s - w (Γ.partner s)) : ℂ) := by
  rw [etaProduct, crossReps_eq_filter,
    ← prod_filter_mul_prod_filter_not Γ.vertices (fun s => s.1 = (Γ.partner s).1),
    sameChain_vertices Γ Γ.internal (partner_internal_iff Γ), prod_sigma]
  congr 1
  refine prod_congr rfl fun j _ => prod_congr rfl fun i hi => ?_
  rw [Γ.partner_of_internal (mem_filter.mp hi).2.ne']

/-- The actual diagram of type `twoChains 2 2` used in the covariance sum. -/
def parallelDiagram : ChainDiagram (twoChains 2 2) := bubbleLengths_eq ▸ parallelBubble

private lemma transport_parallel (P : ∀ l : Fin 2 → ℕ, ChainDiagram l → Prop)
    (h : P _ parallelBubble) : P _ parallelDiagram := by
  have aux (l : Fin 2 → ℕ) (e : bubbleLengths = l) : P l (e ▸ parallelBubble) := by
    subst l
    exact h
  exact aux _ bubbleLengths_eq

theorem parallelDiagram_admissible : parallelDiagram.Admissible :=
  transport_parallel (fun _ D => D.Admissible) parallelBubble_admissible

theorem tendsto_scaledDiagram_parallel (ρ : SmoothCutoff) (u v : Z4 × Z4) :
    Tendsto (scaledDiagram ρ u v parallelDiagram) (𝓝[>] 0)
      (𝓝 (leadingTerm u v parallelDiagram)) := by
  have hh : parallelDiagram.bubbleHistories = 1 :=
    transport_parallel (fun _ D => D.bubbleHistories = 1) parallelBubble_histories
  have he (ε : ℝ) : diagramValue ρ ε _ ![u, v] parallelDiagram =
      slotIntegral ρ ε bubbleLengths ![u, v] parallelBubble :=
    transport_parallel (fun l D => diagramValue ρ ε l ![u, v] D =
      slotIntegral ρ ε bubbleLengths ![u, v] parallelBubble)
      (diagramValue_eq_slotIntegral parallelBubble ρ ε _ parallelBubble_admissible)
  unfold scaledDiagram
  simpa only [leadingTerm, he, hh, show (2 + 2) / 2 - 1 = (1 : ℕ) by decide,
    pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one, Complex.real_smul,
    Complex.ofReal_inv, Matrix.cons_val_zero, Matrix.cons_val_one] using
    tendsto_slotIntegral_parallelBubble ρ ![u, v]

end

end Anderson4D.Prop36
