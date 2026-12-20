module

public import Anderson4D.Prop36.Asymp.MeanGrowth
public import Anderson4D.Prop36.Asymp.MeanCollapse

@[expose] public section

/-!
# Reduction of spatial means by integrating one block at a time

The section identity carries the complex scalar from the two exterior
characters. Integrability of each new section follows from Fubini on
the previous one. The final estimate uses the Fourier part of Live.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open SingleChain MeasureTheory Filter Topology Finset

abbrev SectionFn (I : Type) := ℝ → T4 → T4 → (I → T4) → ℝ

variable {I S : Type} [Fintype I] [Fintype S]

/-- Exact section identity on all integrable sections. -/
def Contracts (P : SectionFn I) (F : ℝ → T4 → ℝ) : Prop :=
  ∀ ε x y (K : ℂ), Integrable (fun v => K * (P ε x y v : ℂ)) (pointsMeasure I) →
    (∫ v, K * (P ε x y v : ℂ) ∂pointsMeasure I) = K * (F ε (x - y) : ℂ)

variable {n : ℕ} (ρ : SmoothCutoff) (hn : 1 ≤ n) (κ : PartialPairing (Fin (2 * n)))
    (G : Fin (2 * n - 1) → ℝ → T4 → ℝ) (F : ℝ → T4 → ℝ)

/-- One block including its incoming edge and outgoing difference. -/
def segment : SectionFn (Fin (2 * n)) := fun ε x y w =>
  F ε (x - w ⟨0, by omega⟩) * (primitiveIntegrand ρ ε n hn (fun i => G i ε) κ w *
    (greenFn (w (primitiveLast n hn) - y) - greenFn (w ⟨0, by omega⟩ - y)))

def contracted (ε : ℝ) :=
  edgeConv (renormEdge (pinned ρ hn κ ε (fun i => G i ε))) (F ε)

theorem contracts_segment : Contracts (segment ρ hn κ G F) (contracted ρ hn κ G F) :=
  fun ε x y K hi => integral_pinned hn ρ κ ε _ _ x y K hi (fun _ => rfl)

theorem Contracts.congr {P Q : SectionFn I} {H : ℝ → T4 → ℝ}
    (hq : Contracts Q H) (he : ∀ ε x y v, P ε x y v = Q ε x y v) : Contracts P H := by
  have h : P = Q := funext fun ε => funext fun x => funext fun y => funext (he ε x y)
  rw [h]
  exact hq

/-- Remove a consecutive block from a larger expression. The residual
coefficient and the two neighbors may depend on every surviving slot. -/
theorem Contracts.step {P : SectionFn I} {Q : SectionFn S} {H : ℝ → T4 → ℝ}
    {B : SectionFn (Fin (2 * n))} {U : ℝ → T4 → ℝ}
    (hq : Contracts Q H) (hb : Contracts B U) (e : Fin (2 * n) ⊕ S ≃ I)
    (R : SectionFn S) (a b : T4 → T4 → (S → T4) → T4)
    (h₁ : ∀ ε x y w, let v := fun s => w (e (.inr s))
      P ε x y w = R ε x y v * B ε (a x y v) (b x y v) (fun i => w (e (.inl i))))
    (h₂ : ∀ ε x y v, Q ε x y v = R ε x y v * U ε (a x y v - b x y v)) :
    Contracts P H := by
  intro ε x y K hi
  let f := fun w v => (K * (R ε x y v : ℂ)) * (B ε (a x y v) (b x y v) w : ℂ)
  let splitPoints := (MeasurableEquiv.piCongrLeft (fun _ : I => T4) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 * n) ⊕ S => T4))
  have he : (fun w => K * (P ε x y w : ℂ)) = Function.uncurry f ∘ splitPoints := by
    funext w
    rw [h₁, Complex.ofReal_mul, ← mul_assoc]
    rfl
  rw [he] at hi ⊢
  have hp : MeasurePreserving splitPoints (pointsMeasure I)
      ((pointsMeasure (Fin (2 * n))).prod (pointsMeasure S)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin (2 * n) ⊕ S => paperMeasure)).comp
      (measurePreserving_piCongrLeft (fun _ : I => paperMeasure) e).symm
  have hf := (hp.integrable_comp_emb splitPoints.measurableEmbedding).mp hi
  have hm : (fun v => ∫ w, f w v ∂pointsMeasure _) =ᵐ[pointsMeasure S]
      fun v => K * (Q ε x y v : ℂ) := by
    filter_upwards [hf.prod_left_ae] with v hv
    rw [h₂, Complex.ofReal_mul, ← mul_assoc]
    exact hb _ _ _ _ hv
  refine (hp.integral_comp' (Function.uncurry f)).trans ((integral_prod_symm _ hf).trans ?_)
  exact (integral_congr_ae hm).trans (hq ε x y K (hf.integral_prod_right.congr hm))

def original (Γ : Block n) : SectionFn (Fin n) :=
  fun ε x y v => detIntegrand ρ ε n (Γ.internal 0) (assemble x y v)

variable {ρ F}

/-- The single-chain instance of the diagram integral, with its original
external order and no coupling powers. -/
theorem Contracts.diagramValue {Γ : Block n} (hc : Contracts (original ρ Γ) F)
    {ε : ℝ} (he : 0 < ε) (u : Fin 1 → Z4 × Z4) :
    diagramValue ρ ε _ u Γ = fullEdgeIntegral (u 0).1 (u 0).2 (F ε) := by
  have hl := fieldMomentLaw canonicalNoiseModel ρ he
  have hi := integrable_diagramTerm u hl (flatIntegrable_of_fieldMomentLaw _ hl) Γ
  have hcross : Γ.crossReps = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun _ hs =>
      (mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
  let e : Fin n ≃ Slot (singleOrder n) :=
    Equiv.ofBijective pos ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, pos_surjective⟩
  have hp := measurePreserving_piCongrLeft (fun _ : Slot (singleOrder n) => paperMeasure) e
  have h₁ := measurePreserving_funUnique paperMeasure (Fin 1)
  change (∫ x, ∫ y, ∫ v, diagramTerm ρ ε _ u Γ (x, y, v) ∂pointsMeasure _
    ∂pointsMeasure _ ∂pointsMeasure _) = _
  unfold fullEdgeIntegral
  rw [← h₁.integral_comp']
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [← h₁.integral_comp']
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  rw [← hp.integral_comp']
  have hv := hp.integrable_comp_of_integrable hy
  have ht (v : Fin n → T4) :
      diagramTerm ρ ε _ u Γ (x, y, MeasurableEquiv.piCongrLeft (fun _ => T4) e v) =
        charT4 (u 0).1 (x 0) * charT4 (u 0).2 (y 0) * (original ρ Γ ε (x 0) (y 0) v : ℂ) := by
    rw [diagramTerm, hcross, prod_empty, mul_one, internalTerm, Fin.prod_univ_one]
    have h (i : Fin n) : MeasurableEquiv.piCongrLeft (fun _ => T4) e v (pos i) = v i := by
      change MeasurableEquiv.piCongrLeft (fun _ => T4) e v (e i) = v i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    exact congrArg (fun w => charT4 (u 0).1 (x 0) * charT4 (u 0).2 (y 0) *
      (original ρ Γ ε (x 0) (y 0) w : ℂ)) (funext h)
  simp_rw [ht]
  exact hc ε (x 0) (y 0) _ (hv.congr (Eventually.of_forall ht))

theorem mean_bound_of_contracts {Γ : Block n} (hc : Contracts (original ρ Γ) F)
    (hf : Live F (n / 2)) (u : Fin 1 → Z4 × Z4) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (n / 2 - 1) := by
  obtain ⟨C, h⟩ := hf.full (u 0).1 (u 0).2
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hb he
  rw [hc.diagramValue he]
  exact hb

end

end Anderson4D.Prop36.Extract
