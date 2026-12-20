module

public import Anderson4D.Prop36.Wick.Cuts
public import Anderson4D.Prop36.DiagramScaling

@[expose] public section

/-!
# Spatial sums at fixed component partition

The sum of all diagrams with a given component partition factors
exactly across each closed cut. The same identity holds when summing
only admissible diagrams. Their difference selects the extraction terms.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} (ρ : SmoothCutoff) (u : Fin r → Z4 × Z4)

/-- Sum with the same connected components as `Γ`. The flag selects
the admissible part when true and the full sum when false. -/
def partitionSum (Γ : ChainDiagram m) (goodOnly : Bool) (ε : ℝ) : ℂ :=
  ∑ Δ ∈ univ.filter (fun Δ : ChainDiagram m =>
    Δ.cuts = Γ.cuts ∧ (goodOnly = true → Δ.Admissible)), scaledSpatial ρ u Δ ε

/-- The part of a partition sum containing at least one extraction. -/
def partitionError (Γ : ChainDiagram m) (ε : ℝ) : ℂ :=
  ∑ Δ ∈ univ.filter (fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts ∧ ¬ Δ.Admissible),
    scaledSpatial ρ u Δ ε

theorem partitionError_eq_sub (Γ : ChainDiagram m) (ε : ℝ) :
    partitionError ρ u Γ ε = partitionSum ρ u Γ false ε - partitionSum ρ u Γ true ε := by
  have h := sum_filter_add_sum_filter_not
    (univ.filter fun Δ : ChainDiagram m => Δ.cuts = Γ.cuts)
    Admissible (fun Δ => scaledSpatial ρ u Δ ε)
  apply eq_sub_iff_add_eq'.mpr
  simpa only [partitionSum, partitionError, filter_filter, Bool.false_eq_true, false_implies,
    and_true, forall_true_left] using h

namespace ChainBlocks

variable {B : Type} [Fintype B] (P : ChainBlocks r B)

theorem scaledSpatial_combine (hm : ∀ i, 1 ≤ m i)
    (D : ∀ b, ChainDiagram (m ∘ P.idx b)) (ε : ℝ) :
    scaledSpatial ρ u (P.combine D) ε =
      ∏ b, scaledSpatial ρ (u ∘ P.idx b) (D b) ε := by
  have hr : ∑ b, P.size b = r := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.enum
  have h (b) (_ : b ∈ univ) : P.size b ≤ ∑ i, (m ∘ P.idx b) i := by
    simpa using sum_le_sum (s := univ) (fun i _ => hm (P.idx b i))
  unfold scaledSpatial
  rw [P.diagramValue_combine, prod_mul_distrib, prod_pow_eq_pow_sum, sum_tsub_distrib _ h,
    hr, ← Equiv.sum_comp P.enum m, Fintype.sum_sigma]
  rfl

omit [Fintype B] in
private theorem closed_of_cuts (D : ∀ b, ChainDiagram (m ∘ P.idx b))
    {Γ : ChainDiagram m} (he : Γ.cuts = (P.combine D).cuts) : P.Closed Γ := by
  classical
  intro b s
  let f := fun i => decide ((P.enum.symm i).1 = b)
  have hf (c i) : f (P.idx c i) = decide (c = b) := by simp [f, idx]
  have hc : f ∈ Γ.cuts := by
    rw [he, P.mem_cuts_combine]
    intro c
    apply mem_cuts.mpr
    intro t
    simp only [Function.comp_apply, hf]
  have h := mem_cuts.mp hc (P.embed b s)
  change f (Γ.partner (P.embed b s)).1 = f (P.idx b s.1) at h
  obtain ⟨⟨c, j⟩, hj⟩ := P.enum.surjective (Γ.partner (P.embed b s)).1
  rw [← hj] at h
  change f (P.idx c j) = _ at h
  have he' : c = b := by simpa only [hf, decide_eq_true_eq, decide_true] using h
  subst c
  exact ⟨j, hj.symm⟩

/-- Factorization at a prescribed component partition, for both the full
and the admissible sum. -/
theorem partitionSum_combine (hm : ∀ i, 1 ≤ m i)
    (D : ∀ b, ChainDiagram (m ∘ P.idx b)) (q : Bool) (ε : ℝ) :
    partitionSum ρ u (P.combine D) q ε =
      ∏ b, partitionSum ρ (u ∘ P.idx b) (D b) q ε := by
  classical
  let p := fun b (E : ChainDiagram (m ∘ P.idx b)) =>
    E.cuts = (D b).cuts ∧ (q = true → E.Admissible)
  have he (E : ∀ b, ChainDiagram (m ∘ P.idx b)) :
      (P.combine E).cuts = (P.combine D).cuts ∧ (q = true → (P.combine E).Admissible) ↔
      ∀ b, p b (E b) := by
    rw [P.cuts_combine_eq_iff, P.admissible_combine]
    unfold p
    exact ⟨fun h b => ⟨h.1 b, fun hq => h.2 hq b⟩,
      fun h => ⟨fun b => (h b).1, fun hq b => (h b).2 hq⟩⟩
  symm
  trans ∑ E ∈ univ.filter (fun E : ∀ b, ChainDiagram (m ∘ P.idx b) => ∀ b, p b (E b)),
    ∏ b, scaledSpatial ρ (u ∘ P.idx b) (E b) ε
  · simp only [partitionSum, sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, p]
  · apply sum_bij (fun E _ => P.combine E)
    · exact fun E h => mem_filter.mpr ⟨mem_univ _, (he E).mpr (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => P.combine_injective h
    · intro Γ h
      obtain ⟨E, rfl⟩ := P.exists_combine (P.closed_of_cuts D (mem_filter.mp h).2.1)
      exact ⟨E, mem_filter.mpr ⟨mem_univ _, (he E).mp (mem_filter.mp h).2⟩, rfl⟩
    · exact fun E _ => (P.scaledSpatial_combine ρ u hm E ε).symm

end ChainBlocks

end

end Anderson4D.Prop36
