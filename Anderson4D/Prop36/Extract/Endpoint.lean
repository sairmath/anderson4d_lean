module

public import Anderson4D.Prop36.Extract.RealKernel

@[expose] public section

/-!
# Separating the endpoints of a primitive pairing

For the physical estimate one can work with the two-endpoint collapse
of the primitive kernel from Proposition 4.1. Only the summand for one
pairing is used. Integrability of the collapse follows from that of the
original integrand at the point under consideration.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset

variable {q : ℕ}

abbrev twoPoints := paperMeasure.prod paperMeasure

private theorem assembly (m : ℕ) :
    ∃ E : (T4 × T4) × (Fin m → T4) ≃ᵐ (Fin (m + 2) → T4),
      MeasurePreserving E (twoPoints.prod (pointsMeasure (Fin m)))
        (pointsMeasure (Fin (m + 2))) ∧
      ∀ p, E p = assemble p.1.1 p.1.2 p.2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => T4) 0
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => T4) (Fin.last m)
  have he : MeasurePreserving e (pointsMeasure (Fin (m + 2)))
      (paperMeasure.prod (pointsMeasure (Fin (m + 1)))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => paperMeasure) 0
  have hd : MeasurePreserving d (pointsMeasure (Fin (m + 1)))
      (paperMeasure.prod (pointsMeasure (Fin m))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => paperMeasure) (Fin.last m)
  refine ⟨MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr d.symm).trans e.symm),
    (he.symm.comp ((MeasurePreserving.id paperMeasure).prod hd.symm)).comp
      (measurePreserving_prodAssoc _ _ _), ?_⟩
  intro p
  change e.symm (p.1.1, d.symm (p.1.2, p.2)) = _
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [e]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [e, d, assemble]
  · simp [e, d, assemble, show k.val ≠ m by omega]

theorem primitive_assembly (hq : 1 ≤ q) :
    ∃ E : (T4 × T4) × (Fin (2 * q - 2) → T4) ≃ᵐ (Fin (2 * q) → T4),
      MeasurePreserving E (twoPoints.prod (pointsMeasure (Fin (2 * q - 2))))
        (pointsMeasure (Fin (2 * q))) ∧
      ∀ p, E p = primitiveAssemble q hq p.1.1 p.1.2 p.2 := by
  obtain ⟨E, he, h⟩ := assembly (2 * q - 2)
  have hs : 2 * q - 2 + 2 = 2 * q := by omega
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * q) => T4) (finCongr hs)
  refine ⟨E.trans f, (measurePreserving_piCongrLeft
    (fun _ : Fin (2 * q) => paperMeasure) (finCongr hs)).comp he, ?_⟩
  intro p
  funext i
  simp [f, h, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    finCongr, primitiveAssemble]

variable (ρ : SmoothCutoff) (ε : ℝ) (hq : 1 ≤ q)
  (G : Fin (2 * q - 1) → T4 → ℝ) (κ : PartialPairing (Fin (2 * q)))

def summand (z : T4) : ℝ :=
  ∫ v, primitiveIntegrand ρ ε q hq G κ (primitiveAssemble q hq z 0 v)
    ∂pointsMeasure (Fin (2 * q - 2))

theorem summand_diff (z w : T4) :
    (∫ v, primitiveIntegrand ρ ε q hq G κ (primitiveAssemble q hq z w v)
      ∂pointsMeasure (Fin (2 * q - 2))) = summand ρ ε hq G κ (z - w) := by
  have ha (v : Fin (2 * q - 2) → T4) (i : Fin (2 * q)) :
      primitiveAssemble q hq z w (v + fun _ => w) i =
        primitiveAssemble q hq (z - w) 0 v i + w := by
    simp only [primitiveAssemble, assemble]
    split
    · simp
    split <;> simp
  rw [summand, pointsMeasure, paperMeasure_eq_volume, ← volume_pi,
    ← integral_add_right_eq_self (fun v =>
      primitiveIntegrand ρ ε q hq G κ (primitiveAssemble q hq z w v)) (fun _ => w)]
  simp only [primitiveIntegrand, primitiveChainProduct, primitiveCovarianceProduct, ha,
    add_sub_add_right_eq_sub]

def collapsed (h J : T4 → ℝ) (x : T4) (p : T4 × T4) :=
  h (x - p.1) * J (p.1 - p.2) * (greenFn p.2 - greenFn p.1)

def flatStep (h : T4 → ℝ) (x : T4) (v : Fin (2 * q) → T4) :=
  h (x - v ⟨0, by omega⟩) *
    ((greenFn (v (primitiveLast q hq)) - greenFn (v ⟨0, by omega⟩)) *
      primitiveIntegrand ρ ε q hq G κ v)

theorem integrate_flatStep (h : T4 → ℝ) (x : T4)
    (hi : Integrable (flatStep ρ ε hq G κ h x) (pointsMeasure (Fin (2 * q)))) :
    Integrable (collapsed h (summand ρ ε hq G κ) x) twoPoints ∧
    (∫ v, flatStep ρ ε hq G κ h x v ∂pointsMeasure (Fin (2 * q))) =
      ∫ p, collapsed h (summand ρ ε hq G κ) x p ∂twoPoints := by
  obtain ⟨E, he, heq⟩ := primitive_assembly hq
  have hj := he.integrable_comp_of_integrable hi
  have hf : (fun p => ∫ v, flatStep ρ ε hq G κ h x (E (p, v))
      ∂pointsMeasure (Fin (2 * q - 2))) = collapsed h (summand ρ ε hq G κ) x := by
    funext p
    simp only [heq, flatStep, primitiveAssemble_zero, primitiveAssemble_last,
      integral_const_mul, summand_diff, collapsed]
    ring
  rw [← hf]
  exact ⟨hj.integral_prod_left, (he.integral_comp' _).symm.trans (integral_prod _ hj)⟩

end

end Anderson4D.Prop36.Extract
