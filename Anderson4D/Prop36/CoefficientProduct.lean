module

public import Anderson4D.Prop36.MomentDiagram
public import Anderson4D.Parametrix.Random
public import Anderson4D.Continuum.SingularConv

@[expose] public section

/-!
# Products of Fourier coefficients as spatial integrals

Combine the integrals over each chain's slots by the measure-preserving
uncurrying map. Finite products of separate integrals factor even for
totalized integrals. Keeping the pairing sum outside the innermost integral
avoids any assumption on pointwise Green function sections.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {r : ℕ}

/-- The product of the paper measures on a finite family of torus points. -/
abbrev pointsMeasure (ι : Type) [Fintype ι] : Measure (ι → T4) :=
  Measure.pi fun _ => paperMeasure

/-- Uncurry a family of internal positions into one tuple indexed by slots. -/
def slotEquiv (m : Fin r → ℕ) :
    (∀ j, Fin (m j) → T4) ≃ᵐ (Slot m → T4) where
  toFun z s := z s.1 s.2
  invFun v j i := v ⟨j, i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun s =>
    (measurable_pi_apply s.2).comp (measurable_pi_apply s.1)
  measurable_invFun := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (⟨j, i⟩ : Slot m)

theorem measurePreserving_slotEquiv (m : Fin r → ℕ) :
    MeasurePreserving (slotEquiv m) (Measure.pi fun j => pointsMeasure (Fin (m j)))
      (pointsMeasure (Slot m)) where
  measurable := (slotEquiv m).measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    have he : slotEquiv m ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun j => Set.pi Set.univ (fun i => s ⟨j, i⟩)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall]
      rfl
    rw [MeasurableEquiv.map_apply, he, Measure.pi_pi, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun j _ => Measure.pi_pi _ _

theorem integral_slot_prod (m : Fin r → ℕ) (f : ∀ j, (Fin (m j) → T4) → ℂ) :
    (∫ v : Slot m → T4, ∏ j, f j (fun i => v ⟨j, i⟩) ∂pointsMeasure (Slot m)) =
      ∏ j, ∫ z, f j z ∂pointsMeasure (Fin (m j)) := by
  rw [← (measurePreserving_slotEquiv m).integral_comp']
  exact integral_fintype_prod_eq_prod f (μ := fun j => pointsMeasure (Fin (m j)))

variable (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)

/-- A chain's contribution before spatial integration and coupling scaling. -/
def chainTerm {n : ℕ} (mode : Z4 × Z4) (κ : PartialPairing (Fin n))
    (ω : M.Ω) (x y : T4) (z : Fin n → T4) : ℂ :=
  charT4 mode.1 x * charT4 mode.2 y *
    (randIntegrand M ρ ε κ (assemble x y z) ω : ℂ)

private theorem parametrixP_eq_sum {n : ℕ} (mode : Z4 × Z4) (ω : M.Ω) (x y : T4) :
    charT4 mode.1 x * charT4 mode.2 y * (parametrixP M ρ lam ε n x y ω : ℂ) =
      (lamEps lam ε : ℂ) ^ n * ∑ κ : PartialPairing (Fin n),
        ∫ z, chainTerm M ρ ε mode κ ω x y z ∂pointsMeasure (Fin n) := by
  simp only [parametrixP, randRI, chainTerm, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, integral_const_mul, integral_complex_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [mul_left_comm]

variable (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)

/-- The product corresponding to one fixed family of chain pairings. -/
def jointTerm (κ : ∀ j, PartialPairing (Fin (m j))) (ω : M.Ω)
    (x y : Fin r → T4) (v : Slot m → T4) : ℂ :=
  ∏ j, chainTerm M ρ ε (modes j) (κ j) ω (x j) (y j) (fun i => v ⟨j, i⟩)

private theorem prod_parametrixP (ω : M.Ω) (x y : Fin r → T4) :
    (∏ j, charT4 (modes j).1 (x j) * charT4 (modes j).2 (y j) *
      (parametrixP M ρ lam ε (m j) (x j) (y j) ω : ℂ)) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) *
        ∑ κ : ∀ j, PartialPairing (Fin (m j)),
          ∫ v, jointTerm M ρ ε m modes κ ω x y v ∂pointsMeasure (Slot m) := by
  simp_rw [parametrixP_eq_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro κ _
  exact (integral_slot_prod m (fun j => chainTerm M ρ ε (modes j) (κ j) ω (x j) (y j))).symm

/-- Pointwise coefficient expansion. No exchanges with the noise integral
or with a sum of nonintegrable sections occur here. -/
theorem prod_pmCoeff (ω : M.Ω) :
    (∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) =
      (lamEps lam ε : ℂ) ^ (∑ j, m j) *
        ∫ x, ∫ y, ∑ κ : ∀ j, PartialPairing (Fin (m j)),
          ∫ v, jointTerm M ρ ε m modes κ ω x y v ∂pointsMeasure (Slot m)
          ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r) := by
  let f := fun (j : Fin r) (x y : T4) => charT4 (modes j).1 x * charT4 (modes j).2 y *
    (parametrixP M ρ lam ε (m j) x y ω : ℂ)
  rw [← integral_const_mul]
  conv_rhs =>
    enter [2, x]
    rw [← integral_const_mul]
  simp_rw [← prod_parametrixP]
  change (∏ j, ∫ x, ∫ y, f j x y ∂paperMeasure ∂paperMeasure) =
    ∫ x, ∫ y, ∏ j, f j (x j) (y j) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)
  have hy (x : Fin r → T4) :
      (∫ y, ∏ j, f j (x j) (y j) ∂pointsMeasure (Fin r)) =
        ∏ j, ∫ y, f j (x j) y ∂paperMeasure :=
    integral_fintype_prod_eq_prod (fun j y => f j (x j) y) (μ := fun _ => paperMeasure)
  simp_rw [hy]
  exact (integral_fintype_prod_eq_prod (fun j x => ∫ y, f j x y ∂paperMeasure)
    (μ := fun _ => paperMeasure)).symm

end

end Anderson4D.Prop36
