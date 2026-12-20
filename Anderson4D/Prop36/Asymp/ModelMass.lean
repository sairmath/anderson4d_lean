module

public import Anderson4D.Prop36.Asymp.HistoryCoords

@[expose] public section

/-!
# The separated pole model in slot variables

The history coordinates push the slot measure to a product measure. All
covariance offsets integrate to one and the root contributes one factor of
the paper volume. The remaining integral is the independent shell model.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (ρ : SmoothCutoff)

def etaWeight (ε : ℝ) (w : Slot m → T4) : ℝ :=
  ∏ x ∈ Γ.vertices, ρ.etaEpsT4 ε (w x - w (Γ.partner x))

lemma etaWeight_nonneg (ε : ℝ) (w : Slot m → T4) : 0 ≤ etaWeight Γ ρ ε w :=
  prod_nonneg fun _ _ => ρ.etaEpsT4_nonneg _ _

lemma etaProduct_eq_etaWeight (ε : ℝ) (w : Slot m → T4) :
    etaProduct ρ ε Γ w = (etaWeight Γ ρ ε w : ℂ) := by
  rw [etaProduct_eq_prod, Γ.etaReps_eq_vertices, etaWeight, Complex.ofReal_prod]

lemma measurableSet_shellModel (s N Δ : ℕ) : MeasurableSet (shellModel s N Δ) :=
  MeasurableSet.iUnion fun _ => measurableSet_shellBox _

lemma integrableOn_shellModel (s N Δ : ℕ) :
    IntegrableOn squaredPoles (shellModel s N Δ) (displacementMeasure s) :=
  integrableOn_finite_iUnion.mpr fun _ => integrableOn_shellBox _

variable [Nonempty (Slot m)]

def mergeShell (l : List (BlockMerge m)) (N Δ : ℕ) :=
  mergeVec (Γ.vertices.card - 1) l ⁻¹' shellModel (Γ.vertices.card - 1) N Δ

lemma measurableSet_mergeShell (l : List (BlockMerge m)) (N Δ : ℕ) :
    MeasurableSet (mergeShell Γ l N Δ) :=
  (continuous_mergeVec _ _).measurable (measurableSet_shellModel _ _ _)

def modelWeight (l : List (BlockMerge m)) (ε : ℝ) (w : Slot m → T4) :=
  squaredPoles (mergeVec (Γ.vertices.card - 1) l w) * etaWeight Γ ρ ε w

variable {Γ} {l : List (BlockMerge m)} {ε : ℝ}

theorem mergeShell_mass (hl : l ∈ rankedMerges Γ) (hε : 0 < ε) (N Δ : ℕ) :
    IntegrableOn (modelWeight Γ ρ l ε) (mergeShell Γ l N Δ) ∧
    (∫ w in mergeShell Γ l N Δ, modelWeight Γ ρ l ε w) =
      (∫ z in shellModel (Γ.vertices.card - 1) N Δ,
        squaredPoles z ∂displacementMeasure (Γ.vertices.card - 1)) * paperMeasure.real Set.univ := by
  let s := Γ.vertices.card - 1
  let a := Classical.arbitrary (Slot m)
  let f := (shellModel s N Δ).indicator squaredPoles
  let g := fun u : ↥Γ.vertices → T4 => ∏ x, ρ.etaEpsT4 ε (u x)
  let h := fun p : (↥Γ.vertices → T4) × T4 => g p.1 * (1 : ℝ)
  let F := fun p : HistorySpace Γ s => f p.1 * h p.2
  have hf : Integrable f (displacementMeasure s) :=
    (integrableOn_shellModel s N Δ).integrable_indicator (measurableSet_shellModel _ _ _)
  have hg : Integrable g (offsetMeasure Γ) :=
    Integrable.fintype_prod (μ := fun _ => paperMeasure) (f := fun _ => ρ.etaEpsT4 ε)
      fun _ => integrable_eta ρ hε
  have hF : Integrable F (historyMeasure Γ s) :=
    hf.mul_prod (hg.mul_prod (integrable_const (1 : ℝ)))
  have he : (mergeShell Γ l N Δ).indicator (modelWeight Γ ρ l ε) =
      F ∘ historyCoords Γ s l a := by
    funext w
    change _ = f (mergeVec s l w) * (g (fun x => w x - w (Γ.partner x)) * 1)
    by_cases hw : w ∈ mergeShell Γ l N Δ
    · rw [Set.indicator_of_mem hw, show f (mergeVec s l w) = _ from
        Set.indicator_of_mem (show mergeVec s l w ∈ shellModel s N Δ from hw) squaredPoles, mul_one]
      unfold modelWeight etaWeight
      rw [prod_subtype _ (fun _ => Iff.rfl)]
    · rw [Set.indicator_of_notMem hw, show f (mergeVec s l w) = 0 from
        Set.indicator_of_notMem (show mergeVec s l w ∉ shellModel s N Δ from hw) squaredPoles, zero_mul]
  have hp := measurePreserving_historyCoords hl a
  rw [← integrable_indicator_iff (measurableSet_mergeShell Γ l N Δ),
    ← integral_indicator (measurableSet_mergeShell Γ l N Δ), he]
  refine ⟨(hp.integrable_comp hF.aestronglyMeasurable).mpr hF, ?_⟩
  have hm : AEStronglyMeasurable F (Measure.map (historyCoords Γ s l a) volume) := by
    rw [hp.map_eq]
    exact hF.aestronglyMeasurable
  change (∫ w, F (historyCoords Γ s l a w)) = _
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq,
    integral_prod_mul f h, integral_prod_mul g (fun _ : T4 => (1 : ℝ))]
  have hi : (∫ u, g u ∂offsetMeasure Γ) = 1 := by
    unfold g offsetMeasure
    rw [integral_fintype_prod_eq_prod (fun _ => ρ.etaEpsT4 ε)]
    simp [integral_eta_eq_one ρ hε]
  rw [hi, one_mul, integral_const, smul_eq_mul, mul_one]
  unfold f
  rw [integral_indicator (measurableSet_shellModel _ _ _)]

end

end Anderson4D.Prop36
