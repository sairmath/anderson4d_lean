module

public import Anderson4D.Prop36.ChainBlocks
public import Anderson4D.Prop36.MomentExpansion

@[expose] public section

/-!
# Factorization of diagram values

The three successive product measures split over any partition respected
by the matching. This argument also covers blocks with no slots and the
empty partition.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {B : Type} [Fintype B]

private def blockPoints {I : B → Type} {J : Type} (e : (Σ b, I b) ≃ J) :
    (∀ b, I b → T4) ≃ᵐ (J → T4) where
  toFun x j := x (e.symm j).1 (e.symm j).2
  invFun y b i := y (e ⟨b, i⟩)
  left_inv x := by
    funext b i
    exact congrArg (fun t : Σ b, I b => x t.1 t.2) (e.symm_apply_apply ⟨b, i⟩)
  right_inv y := by funext j; simp
  measurable_toFun := Measurable.of_eval fun j =>
    (measurable_pi_apply (e.symm j).2).comp (measurable_pi_apply (e.symm j).1)
  measurable_invFun := Measurable.of_eval fun b =>
    Measurable.of_eval fun i => measurable_pi_apply (e ⟨b, i⟩)

theorem integral_blocks {I : B → Type} [∀ b, Fintype (I b)] {J : Type} [Fintype J]
    (e : (Σ b, I b) ≃ J) (f : ∀ b, (I b → T4) → ℂ) :
    (∫ x, ∏ b, f b (fun i => x (e ⟨b, i⟩)) ∂pointsMeasure J) =
      ∏ b, ∫ y, f b y ∂pointsMeasure (I b) := by
  have hp : MeasurePreserving (blockPoints e) (Measure.pi fun b => pointsMeasure (I b))
      (pointsMeasure J) := by
    have hpt (z : ∀ b, I b → T4) (b : B) (i : I b) :
        blockPoints e z (e ⟨b, i⟩) = z b i :=
      congrArg (fun t : Σ b, I b => z t.1 t.2) (e.symm_apply_apply ⟨b, i⟩)
    refine ⟨(blockPoints e).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    have he : blockPoints e ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun b => Set.pi Set.univ (fun i => s (e ⟨b, i⟩))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h b i
        simpa only [hpt] using h (e ⟨b, i⟩)
      · intro h j
        obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective j
        simpa only [hpt] using h b i
    rw [MeasurableEquiv.map_apply, he, Measure.pi_pi, ← Equiv.prod_comp e, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun b _ => Measure.pi_pi _ _
  rw [← hp.integral_comp']
  have he (z : ∀ b, I b → T4) (b : B) :
      (fun i => blockPoints e z (e ⟨b, i⟩)) = z b := by
    funext i
    exact congrArg (fun t : Σ b, I b => z t.1 t.2) (e.symm_apply_apply ⟨b, i⟩)
  simp_rw [he]
  exact integral_fintype_prod_eq_prod f (μ := fun b => pointsMeasure (I b))

namespace ChainBlocks

variable {r : ℕ} (P : ChainBlocks r B) (ρ : SmoothCutoff) (ε : ℝ)
  {m : Fin r → ℕ} (modes : Fin r → Z4 × Z4) (D : ∀ b, ChainDiagram (m ∘ P.idx b))

theorem diagramTerm_combine (x y : Fin r → T4) (v : Slot m → T4) :
    diagramTerm ρ ε m modes (P.combine D) (x, y, v) =
      ∏ b, diagramTerm ρ ε (m ∘ P.idx b) (modes ∘ P.idx b) (D b)
        (x ∘ P.idx b, y ∘ P.idx b, v ∘ P.embed b) := by
  simp only [diagramTerm, internalTerm]
  rw [Finset.prod_mul_distrib (s := Finset.univ (α := B))]
  rw [P.prod_crossReps_combine D (fun s t => (ρ.etaEpsT4 ε (v s - v t) : ℂ)),
    ← Equiv.prod_comp P.enum, Fintype.prod_sigma]
  congr 1
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun j _ => ?_
  rw [show P.enum ⟨b, j⟩ = P.idx b j from rfl, P.internal_combine D]
  rfl

/-- Exact factorization including the internal extraction factors. -/
theorem diagramValue_combine :
    diagramValue ρ ε m modes (P.combine D) =
      ∏ b, diagramValue ρ ε (m ∘ P.idx b) (modes ∘ P.idx b) (D b) := by
  let f := fun b (x y : Fin (P.size b) → T4) (v : Slot (m ∘ P.idx b) → T4) =>
    diagramTerm ρ ε (m ∘ P.idx b) (modes ∘ P.idx b) (D b) (x, y, v)
  change (∫ x, ∫ y, ∫ v, diagramTerm ρ ε m modes (P.combine D) (x, y, v)
    ∂pointsMeasure (Slot m) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)) = _
  simp_rw [P.diagramTerm_combine ρ ε modes D]
  have hv (x y : Fin r → T4) :
      (∫ v, ∏ b, f b (x ∘ P.idx b) (y ∘ P.idx b) (v ∘ P.embed b)
        ∂pointsMeasure (Slot m)) =
      ∏ b, ∫ v, f b (x ∘ P.idx b) (y ∘ P.idx b) v ∂pointsMeasure (Slot (m ∘ P.idx b)) :=
    integral_blocks (P.slots m) (fun b => f b (x ∘ P.idx b) (y ∘ P.idx b))
  have hy (x : Fin r → T4) :
      (∫ y, ∏ b, ∫ v, f b (x ∘ P.idx b) (y ∘ P.idx b) v
          ∂pointsMeasure (Slot (m ∘ P.idx b)) ∂pointsMeasure (Fin r)) =
      ∏ b, ∫ y, ∫ v, f b (x ∘ P.idx b) y v ∂pointsMeasure (Slot (m ∘ P.idx b))
        ∂pointsMeasure (Fin (P.size b)) :=
    integral_blocks P.enum (fun b y => ∫ v, f b (x ∘ P.idx b) y v
      ∂pointsMeasure (Slot (m ∘ P.idx b)))
  change (∫ x, ∫ y, ∫ v, ∏ b, f b (x ∘ P.idx b) (y ∘ P.idx b) (v ∘ P.embed b)
    ∂pointsMeasure (Slot m) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)) = _
  simp_rw [hv, hy]
  exact integral_blocks P.enum (fun b x => ∫ y, ∫ v, f b x y v
    ∂pointsMeasure (Slot (m ∘ P.idx b)) ∂pointsMeasure (Fin (P.size b)))

open scoped Classical in
theorem prod_sum_diagramValue (m : Fin r → ℕ) :
    (∏ b, ∑ Δ : ChainDiagram (m ∘ P.idx b),
      diagramValue ρ ε (m ∘ P.idx b) (modes ∘ P.idx b) Δ) =
    ∑ Γ : ChainDiagram m, if P.Closed Γ then diagramValue ρ ε m modes Γ else 0 := by
  rw [Fintype.prod_sum, ← Finset.sum_filter]
  apply Finset.sum_bij (fun E _ => P.combine E)
  · exact fun E _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.closed_combine E⟩
  · exact fun _ _ _ _ h => P.combine_injective h
  · intro Γ h
    obtain ⟨E, rfl⟩ := P.exists_combine (Finset.mem_filter.mp h).2
    exact ⟨E, Finset.mem_univ _, rfl⟩
  · exact fun E _ => (P.diagramValue_combine ρ ε modes E).symm

end ChainBlocks

end

end Anderson4D.Prop36
