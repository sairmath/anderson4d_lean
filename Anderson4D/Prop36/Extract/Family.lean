module

public import Anderson4D.Prop36.Extract.ProjectedProfile
public import Anderson4D.Prop36.Extract.Saving
public import Anderson4D.Prop36.Extract.SurvivorLimit

@[expose] public section

/-!
# Exact factorization of a family after extraction

Projected tests factor by chain. Restoring the cross covariances
therefore gives the actual diagram integral with the reduced boundary
symbols and the surviving covariance matching.
-/

set_option warningAsError true
set_option maxHeartbeats 1500000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset ChainDiagram

variable {r : ℕ} {m n : Fin r → ℕ} {Γ : ChainDiagram m} {ρ : SmoothCutoff} {ε : ℝ}

def combine (f : ∀ j, (Fin (m j) → T4) → ℂ) (v : Slot m → T4) :=
  ∏ j, f j (fun i => v ⟨j, i⟩)

theorem combine_int (f : ∀ j, (Fin (m j) → T4) → ℂ)
    (h : ∀ j, Integrable (f j) (pointsMeasure (Fin (m j)))) :
    Integrable (combine (m := m) f) (pointsMeasure (Slot m)) :=
  ((measurePreserving_slotEquiv m).integrable_comp_emb (slotEquiv _).measurableEmbedding).mp
    (Integrable.fintype_prod_dep (f := f) h)

theorem test_combine (f : ∀ j, (Fin (m j) → T4) → ℂ) (k : Slot m → Z4) :
    test (combine (m := m) f) k = ∏ j, test (f j) (fun i => k ⟨j, i⟩) := by
  simp only [test, combine, wave, Fintype.prod_sigma, ← prod_mul_distrib]
  exact integral_slot_prod m (fun j z => wave (fun i => k ⟨j, i⟩) z * f j z)

theorem lift_combine (e : Enum Γ n) (f : ∀ j, (Fin (m j) → T4) → ℂ) (k : Slot n → Z4) :
    test (combine (m := m) f) (liftFreq (keep e) k) =
      ∏ j, ∫ v : Fin (m j) → T4, wave (fun i => k ⟨j, i⟩) (fun i => v (e j i)) * f j v
        ∂pointsMeasure (Fin (m j)) := by
  rw [test]
  simp_rw [wave_lift]
  simp only [combine, wave, Fintype.prod_sigma, ← prod_mul_distrib]
  exact integral_slot_prod m (fun j z => wave (fun i => k ⟨j, i⟩) (fun i => z (e j i)) * f j z)

abbrev Family (ρ : SmoothCutoff) (Γ : ChainDiagram m) := ∀ j, Reduced ρ (Γ.internal j)

variable (a : Family ρ Γ) (e : Enum Γ (orders n)) (u : Fin r → Z4 × Z4)

def projectedProduct (ε : ℝ) :=
  combine (m := orders n) (fun j => (a j).projected (e j) ε (u j) ((keptDiagram e).internal j))

theorem project_diagram (he : 0 < ε) (he' : ε ≤ 1) :
    diagramValue ρ ε _ u Γ =
      ∫ v, projectedProduct a e u ε v * ∏ s ∈ (keptDiagram e).crossReps,
        (ρ.etaEpsT4 ε (v s - v ((keptDiagram e).partner s)) : ℂ)
          ∂pointsMeasure (Slot (orders n)) := by
  let f := fun j => profile ρ ε (Γ.internal j) (u j)
  let g := fun j => (a j).projected (e j) ε (u j) ((keptDiagram e).internal j)
  have hf := combine_int (m := m) f (fun j => Reduced.profile_int (u j) ρ _ he)
  have hg := combine_int (m := orders n) g
    (fun j => (a j).projected_int _ _ _ he he')
  have ht (k : Slot (orders n) → Z4) :
      test (combine f) (liftFreq (keep e) k) = test (combine g) k := by
    rw [lift_combine, test_combine]
    exact prod_congr rfl fun j _ => (a j).project_test (e j) (u j) _
      he he' (internal_keptDiagram e j) _
  rw [diagramValue_eq _ _ _ _ he]
  refine Eq.trans ?_ (projection_covariances ρ he he' (keep e) (keptDiagram e).partner
    (keptDiagram e).crossReps hf hg ht)
  apply integral_congr_ae
  filter_upwards with v
  rw [density, survivor_cross e, prod_image (keep_inj e).injOn]
  simp only [keep_partner, combine, f]

def outside (ε : ℝ) := ∏ j,
  scalar ((a j).H (Fin.last (m j))) (u j).2 ε *
    scalar (first (e j) (a j).H) (u j).1 ε

def remaining (j : Fin r) := middle (e j) (a j).H

theorem family_factor (he : 0 < ε) (he' : ε ≤ 1) :
    diagramValue ρ ε _ u Γ =
      outside a e u ε * survivorValue ρ u (keptDiagram e) (remaining a e) ε := by
  rw [project_diagram a e u he he', survivorValue, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [etaProduct, ← mul_assoc, ← mul_assoc]
  congr 1
  unfold projectedProduct combine outside boundaryModes paths remaining
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  dsimp only [Reduced.projected]
  rw [averaged_strand, scalar_mode, scalar_mode, spine, cov_prod]
  have hs : startSlot (m := orders n) (fun _ => Nat.succ_pos _) j = ⟨j, 0⟩ := rfl
  have ht : endSlot (m := orders n) (fun _ => Nat.succ_pos _) j = ⟨j, Fin.last (n j)⟩ := rfl
  rw [hs, ht]
  ring

end

end Anderson4D.Prop36.Extract
