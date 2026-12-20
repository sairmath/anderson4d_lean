module

public import Anderson4D.Prop36.Extract.Profile
public import Anderson4D.Prop36.Extract.Collapse
public import Anderson4D.Prop36.Wick.FiberBounds

@[expose] public section

/-!
# Removing a boundary pair

The reindexing can place the two slots anywhere in the family. Once the
density has been factored, integrating the pair acts diagonally on the
incoming or outgoing Fourier mode, leaving all other factors intact.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

variable {I K S : Type} [Fintype I] [Fintype K] [Fintype S]

def splitPoints (e : I ⊕ S ≃ K) :
    (K → T4) ≃ᵐ (I → T4) × (S → T4) :=
  (MeasurableEquiv.piCongrLeft (fun _ : K => T4) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ S => T4))

theorem measurePreserving_splitPoints (e : I ⊕ S ≃ K) :
    MeasurePreserving (splitPoints e) (pointsMeasure K)
      ((pointsMeasure I).prod (pointsMeasure S)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ S => paperMeasure)).comp
    (measurePreserving_piCongrLeft (fun _ : K => paperMeasure) e).symm

/-- Integrate just the removed slots, with the original integrability
certificate. The surviving variables need no separate estimates here. -/
theorem integral_split (e : I ⊕ S ≃ K) (f : (K → T4) → ℂ)
    (hf : Integrable f (pointsMeasure K)) (g : (I → T4) → (S → T4) → ℂ)
    (h : ∀ w, f w = g (fun i => w (e (.inl i))) (fun s => w (e (.inr s)))) :
    (∫ w, f w ∂pointsMeasure K) =
      ∫ v, ∫ p, g p v ∂pointsMeasure I ∂pointsMeasure S := by
  have hp := measurePreserving_splitPoints e
  have he : f = Function.uncurry g ∘ splitPoints e := funext h
  rw [he] at hf ⊢
  exact (hp.integral_comp' (Function.uncurry g)).trans
    (integral_prod_symm _ ((hp.integrable_comp_emb (splitPoints e).measurableEmbedding).mp hf))

/-- A block against the left (true) or right (false) external mode. -/
def leg (left : Bool) (J : T4 → ℝ) (k : Z4) (x a b : T4) : ℂ :=
  if left then translatedGreenMode k a * (J (a - b) : ℂ) *
      ((greenFn (b - x) : ℂ) - greenFn (a - x))
  else (greenFn (x - a) : ℂ) * (J (a - b) : ℂ) *
      (translatedGreenMode k b - translatedGreenMode k a)

theorem integrate_leg {J : T4 → ℝ} (hJ : Integrable J paperMeasure)
    (he : ∀ z, J (-z) = J z) (left : Bool) (k : Z4) (x : T4) :
    (∫ p : Fin 2 → T4, leg left J k x (p 0) (p 1) ∂pointsMeasure (Fin 2)) =
      translatedGreenMode k x * multiplier J k := by
  rw [← (measurePreserving_finTwoArrow paperMeasure).symm.integral_comp']
  cases left
  · exact integrate_suffix he k x
  · exact integrate_prefix hJ he k x

variable {r : ℕ} {m n : Fin r → ℕ} {ρ : SmoothCutoff} {ε : ℝ}
  {u : Fin r → Z4 × Z4} {Γ : ChainDiagram m} {Δ : ChainDiagram n}

theorem boundary_pair_eq (hε : 0 < ε) (h₁ : ε ≤ 1)
    (e : Fin 2 ⊕ Slot n ≃ Slot m) (left : Bool) (k : Z4) (s : Slot n)
    (F : (Slot n → T4) → ℂ)
    (h : ∀ w, density ρ ε u Γ w =
      leg left (pairKernel ρ ε) k (w (e (.inr s))) (w (e (.inl 0))) (w (e (.inl 1))) *
        F (fun t => w (e (.inr t))))
    (h' : ∀ v, density ρ ε u Δ v = translatedGreenMode k (v s) * F v) :
    diagramValue ρ ε _ u Γ = diagramValue ρ ε _ u Δ * multiplier (pairKernel ρ ε) k := by
  rw [diagramValue_eq _ _ _ _ hε, diagramValue_eq _ _ _ _ hε,
    integral_split e _ (density_integrable _ _ _ _ hε)
      (fun p v => leg left (pairKernel ρ ε) k (v s) (p 0) (p 1) * F v) h,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  rw [integral_mul_const, integrate_leg (pairKernel_integrable ρ hε h₁)
    (pairKernel_even ρ ε), h', mul_right_comm]

theorem boundary_pair_limit (hr : 1 ≤ r) (hn : ∀ i, 1 ≤ n i)
    (ha : Δ.Admissible) (hc : ∑ i, m i = (∑ i, n i) + 2) (k : Z4)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      diagramValue ρ ε _ u Γ = diagramValue ρ ε _ u Δ * multiplier (pairKernel ρ ε) k) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := pair_multiplier_bound ρ
  apply SubcriticalLogBound.tendsto_zero (f := fun ε => diagramValue ρ ε _ u Γ)
  refine SubcriticalLogBound.of_survivor (ρ := ρ) hr hn u Δ ha (p := 1) le_rfl
    (by rw [hc]) hB ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε he he'
  rw [h ε he he', norm_mul, Nat.sub_self, pow_zero, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ he he' k) (norm_nonneg _)

end

end Anderson4D.Prop36.Extract
