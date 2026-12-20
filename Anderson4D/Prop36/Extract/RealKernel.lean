module

public import Anderson4D.Prop36.Extract.Generated
public import Anderson4D.Continuum.PrimitiveSymmetry

@[expose] public section

/-!
# Real kernels and invariance under signed permutations

All generated edges have measurable real representatives in the paper's
symmetry class. The representatives agree everywhere, including when a
totalized integral vanishes. This lets the spatial estimate be proved
using only real-valued inputs.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory ChainDiagram Finset

abbrev RealInput (h : T4 → ℝ) := Measurable h ∧ MemEClassT4 h

variable {n : ℕ} (ρ : SmoothCutoff) (ε : ℝ) (Γ : Block (n + 1))
  (h : T4 → ℝ) (g : ↥Γ.greenEdges → T4 → ℝ)

def realIntegrand (x : T4) (w : Slot (singleOrder (n + 1)) → T4) : ℝ :=
  h (x - w (pos 0)) *
    ((greenFn (w (pos (Fin.last n))) - greenFn (w (pos 0))) *
      ((∏ s : ↥Γ.greenEdges, g s (w s - w (nextSlot s.val))) *
        ∏ s ∈ Γ.etaReps, ρ.etaEpsT4 ε (w s - w (Γ.partner s))))

def realContract (x : T4) : ℝ :=
  ∫ w, realIntegrand ρ ε Γ h g x w ∂pointsMeasure (Slot (singleOrder (n + 1)))

theorem realContract_cast {H : Kernel} {G : ↥Γ.greenEdges → Kernel}
    (hh : ∀ z, H ε z = (h z : ℂ)) (hg : ∀ s z, G s ε z = (g s z : ℂ)) (x : T4) :
    contract ρ Γ H G ε x = (realContract ρ ε Γ h g x : ℂ) := by
  rw [contract, insertBlock, realContract, pointsMeasure, paperMeasure_eq_volume, ← volume_pi,
    ← integral_complex_ofReal]
  simp only [defect, zero_sub, greenFn_memE.neg_invariant, blockWeight,
    etaProduct_eq_prod, hh, hg, realIntegrand, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub]

theorem measurable_realContract (hh : Measurable h) (hg : ∀ s, Measurable (g s)) :
    Measurable (realContract ρ ε Γ h g) := by
  let I := Slot (singleOrder (n + 1))
  have hw (s : I) : Measurable (fun p : T4 × (I → T4) => p.2 s) :=
    (measurable_pi_apply s).comp measurable_snd
  have hm : Measurable (fun p : T4 × (I → T4) => realIntegrand ρ ε Γ h g p.1 p.2) := by
    unfold realIntegrand
    refine (hh.comp (measurable_fst.sub (hw _))).mul
      (((measurable_greenFn.comp (hw _)).sub (measurable_greenFn.comp (hw _))).mul
        (Measurable.mul ?_ ?_))
    · exact Finset.measurable_prod _ (fun s _ => (hg s).comp ((hw _).sub (hw _)))
    · exact Finset.measurable_prod _ (fun _ _ => (ρ.measurable_etaEpsT4 ε).comp
        ((hw _).sub (hw _)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := pointsMeasure I)).measurable

theorem realContract_symm (hh : MemEClassT4 h) (hg : ∀ s, MemEClassT4 (g s)) :
    MemEClassT4 (realContract ρ ε Γ h g) := by
  constructor
  · intro σ x
    change realContract ρ ε Γ h g (permuteT4 σ x) = _
    unfold realContract
    rw [← integral_comp_permuteT4Tuple σ (realIntegrand ρ ε Γ h g (permuteT4 σ x))]
    have hinv (f : T4 → ℝ) (hf : MemEClassT4 f) (z : T4) : f (permuteT4 σ z) = f z :=
      hf.perm_invariant σ z
    simp only [realIntegrand, permuteT4Tuple, ← permuteT4_sub, hinv _ hh,
      hinv _ greenFn_memE, hinv _ (hg _), hinv _ (ρ.etaEpsT4_memE ε)]
  · intro i x
    change realContract ρ ε Γ h g (coordinateFlipT4 i x) = _
    unfold realContract
    rw [← integral_comp_coordinateFlipT4Tuple i (realIntegrand ρ ε Γ h g (coordinateFlipT4 i x))]
    have hinv (f : T4 → ℝ) (hf : MemEClassT4 f) (z : T4) :
        f (coordinateFlipT4 i z) = f z := hf.even_coord i z
    simp only [realIntegrand, coordinateFlipT4Tuple, ← coordinateFlipT4_sub, hinv _ hh,
      hinv _ greenFn_memE, hinv _ (hg _), hinv _ (ρ.etaEpsT4_memE ε)]

theorem realContract_scale (a : ℝ) (b : ↥Γ.greenEdges → ℝ) (x : T4) :
    realContract ρ ε Γ (fun z => a * h z) (fun s z => b s * g s z) x =
      (a * ∏ s, b s) * realContract ρ ε Γ h g x := by
  rw [realContract, realContract, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [realIntegrand, prod_mul_distrib]
  ring

variable {ρ}

theorem Generated.real {d : ℕ} {H : Kernel} (hr : Generated ρ d H) :
    ∃ h : T4 → ℝ, RealInput h ∧ ∀ z, H ε z = (h z : ℂ) := by
  induction hr with
  | green => exact ⟨greenFn, ⟨measurable_greenFn, greenFn_memE⟩, fun _ => rfl⟩
  | insert Γ _ _ _ _ ih ig =>
    obtain ⟨h, hh, he⟩ := ih
    choose g hg ge using ig
    exact ⟨realContract ρ ε Γ h g,
      ⟨measurable_realContract ρ ε Γ h g hh.1 (fun i => (hg i).1),
        realContract_symm ρ ε Γ h g hh.2 (fun i => (hg i).2)⟩,
      realContract_cast ρ ε Γ h g he ge⟩

end

end Anderson4D.Prop36.Extract
