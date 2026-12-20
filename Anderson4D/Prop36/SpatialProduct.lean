module

public import Anderson4D.Prop36.MomentExpansion
public import Anderson4D.Prop36.Measurability

@[expose] public section

/-!
# Spatial integrability of the internal factors

The spatial measure splits into independent chain measures after
regrouping by chain. The lengths of their internal tuples may differ,
so we use a dependent version of the product-coordinate equivalence.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory MeasureTheory.Measure MeasurableSpace Set

section

variable {ι : Type} [Fintype ι] {A B : ι → Type}
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]

private def unzip (A B : ι → Type) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    (∀ i, A i × B i) ≃ᵐ (∀ i, A i) × (∀ i, B i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

/-- Dependent form of `measurePreserving_arrowProdEquivProdArrow`. -/
private theorem measurePreserving_unzip (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (unzip A B) (.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) where
  measurable := (unzip A B).measurable
  map_eq := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
      have he : unzip A B ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
        ext z
        simp [unzip, Set.mem_pi, forall_and]
      rw [MeasurableEquiv.map_apply, he]
      simp_rw [pi_pi, prod_prod, pi_pi, Finset.prod_mul_distrib]

end

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff} {ε : ℝ}

/-- The single-chain input, in the coordinates of `integrable_detIntegrand_flat`. -/
def FlatIntegrable (ρ : SmoothCutoff) (ε : ℝ) (m : Fin r → ℕ) : Prop :=
  ∀ j (κ : PartialPairing (Fin (m j))),
    Integrable (fun p : T4 × T4 × (Fin (m j) → T4) =>
      (detIntegrand ρ ε (m j) κ (assemble p.1 p.2.1 p.2.2) : ℂ))
      (paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin (m j)))))

private theorem regroup (m : Fin r → ℕ) :
    MeasurePreserving
      (fun p : ∀ j, T4 × T4 × (Fin (m j) → T4) =>
        ((fun j => (p j).1), (fun j => (p j).2.1), (fun s : Slot m => (p s.1).2.2 s.2)))
      (Measure.pi fun j => paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin (m j)))))
      (spatialMeasure m) := by
  let μ := fun _ : Fin r => paperMeasure
  let ν := fun j => pointsMeasure (Fin (m j))
  have h₁ := measurePreserving_unzip μ (fun j => (μ j).prod (ν j))
  have h₂ := measurePreserving_unzip μ ν
  have h₃ := ((MeasurePreserving.id (Measure.pi μ)).prod (measurePreserving_slotEquiv m)).comp h₂
  exact ((MeasurePreserving.id (Measure.pi μ)).prod h₃).comp h₁

/-- Multiplying by the characters and taking products over chains preserves
integrability after the common spatial reindexing. -/
theorem integrable_internalTerm (hf : FlatIntegrable ρ ε m) (modes : Fin r → Z4 × Z4)
    (κ : ∀ j, PartialPairing (Fin (m j))) :
    Integrable (internalTerm ρ ε m modes κ) (spatialMeasure m) := by
  let f := fun (j : Fin r) (p : T4 × T4 × (Fin (m j) → T4)) =>
    charT4 (modes j).1 p.1 * charT4 (modes j).2 p.2.1 *
      (detIntegrand ρ ε (m j) (κ j) (assemble p.1 p.2.1 p.2.2) : ℂ)
  have hi (j : Fin r) : Integrable (f j)
      (paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin (m j))))) := by
    apply (hf j (κ j)).bdd_mul (c := 1)
    · exact (((continuous_charT4 _).measurable.comp measurable_fst).mul
        ((continuous_charT4 _).measurable.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards with p
      simp [norm_charT4]
  have hm : Measurable (internalTerm ρ ε m modes κ) := by
    unfold internalTerm
    apply Finset.measurable_prod
    intro j _
    have hx : Measurable fun p : Positions m => p.1 j := (measurable_pi_apply _).comp measurable_fst
    have hy : Measurable fun p : Positions m => p.2.1 j :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    have hv : Measurable fun p : Positions m => fun i => p.2.2 ⟨j, i⟩ :=
      Measurable.of_eval fun i => (measurable_pi_apply (⟨j, i⟩ : Slot m)).comp
        (measurable_snd.comp measurable_snd)
    exact (((continuous_charT4 _).measurable.comp hx).mul
      ((continuous_charT4 _).measurable.comp hy)).mul
        (((measurable_detIntegrand ρ ε (κ j)).comp
          ((measurable_assemble_prod _).comp (hx.prodMk (hy.prodMk hv)))).complex_ofReal)
  exact ((regroup m).integrable_comp hm.aestronglyMeasurable).mp
    (Integrable.fintype_prod_dep (f := f) hi)

end

end Anderson4D.Prop36
