module

public import Anderson4D.Prop36.Asymp.GreenMerge
public import Anderson4D.Prop36.Asymp.HistoryReduction
public import Anderson4D.Prop36.Asymp.ShellSpacing

@[expose] public section

/-!
# Two-sided bounds on an individual shell integral

The actual kernel is real. With a sufficiently large gap, all its Green
factors on the covariance support are trapped between fixed multiples
of the corresponding poles. The root volume cancels in the normalized mass.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (ρ : SmoothCutoff)

def realWeight (ε : ℝ) (w : Slot m → T4) :=
  (∏ x ∈ Γ.greenEdges, edgeGreen w x) * etaWeight Γ ρ ε w

lemma slotWeightFn_eq_real (ε : ℝ) (w : Slot m → T4) :
    slotWeightFn Γ ρ ε w = (realWeight Γ ρ ε w : ℂ) := by
  simp only [slotWeightFn, realWeight, etaProduct_eq_etaWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, edgeGreen, greenProduct]

lemma integrable_realWeight (hΓ : Γ.Admissible) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (realWeight Γ ρ ε) := by
  have hi := (integrable_slotWeightFn Γ ρ hΓ hε hε1).re
  simp only [slotWeightFn_eq_real] at hi
  exact hi

variable {a b : ℕ} {D : ChainDiagram (twoChains a b)} [Nonempty (Slot (twoChains a b))]
  {l : List (BlockMerge (twoChains a b))} {τ δ ε A : ℝ} {Δ : ℕ}

def shellMass (D : ChainDiagram (twoChains a b)) (l : List (BlockMerge (twoChains a b)))
    (A : ℝ) (Δ : ℕ) (ε : ℝ) :=
  ((∫ w in mergeShell D l (etaCut A ε) Δ, realWeight D ρ ε w) / paperMeasure.real Set.univ) /
    |Real.log ε| ^ (D.vertices.card - 1)

def independentMass (s : ℕ) (A : ℝ) (Δ : ℕ) (ε : ℝ) :=
  (∫ z in shellModel s (etaCut A ε) Δ, squaredPoles z ∂displacementMeasure s) /
    |Real.log ε| ^ s

theorem realWeight_bounds (hm : ∀ j, 1 ≤ twoChains a b j)
    (hl : l ∈ rankedMerges D) (hε : 0 < ε) (hδ : δ ≤ 1 / 8) (ht : τ ≤ 1)
    (hG : PoleControl δ τ) {w : Slot (twoChains a b) → T4}
    (hs : Spaced δ (4 * ρ.radius * ε) (mergeVec (D.vertices.card - 1) l w)) :
    (1 - τ) ^ (2 * (D.vertices.card - 1)) * modelWeight D ρ l ε w ≤ realWeight D ρ ε w ∧
    realWeight D ρ ε w ≤ (1 + τ) ^ (2 * (D.vertices.card - 1)) * modelWeight D ρ l ε w := by
  by_cases hw : etaWeight D ρ ε w = 0
  · simp [realWeight, modelWeight, hw]
  have hc : D.greenEdges.card = 2 * (D.vertices.card - 1) := by
    have hh := D.card_greenEdges hm
    rw [← D.two_mul_card_vertices] at hh
    omega
  obtain ⟨h1, h2⟩ := green_merge_bounds (singleton_blocks D) hl hδ ht hG
    (smallBlocks_singletons hε hw) (E := D.greenEdges) hs (fun _ hx _ _ => hx) hc
  rw [modelWeight, realWeight, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h1 (etaWeight_nonneg _ _ _ _),
    mul_le_mul_of_nonneg_right h2 (etaWeight_nonneg _ _ _ _)⟩

theorem shellMass_bounds (hm : ∀ j, 1 ≤ twoChains a b j) (hd : D.Admissible)
    (hl : l ∈ rankedMerges D) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ ≤ 1 / 8)
    (ht : τ ≤ 1) (hG : PoleControl δ τ)
    (hs : ∀ {s : ℕ} {z : Fin s → T4}, z ∈ shellModel s (etaCut A ε) Δ →
      Spaced δ (4 * ρ.radius * ε) z) :
    (1 - τ) ^ (2 * (D.vertices.card - 1)) * independentMass (D.vertices.card - 1) A Δ ε ≤
        shellMass ρ D l A Δ ε ∧
    shellMass ρ D l A Δ ε ≤
      (1 + τ) ^ (2 * (D.vertices.card - 1)) * independentMass (D.vertices.card - 1) A Δ ε := by
  let S := mergeShell D l (etaCut A ε) Δ
  have hb (w) (hw : w ∈ S) := realWeight_bounds ρ hm hl hε hδ ht hG (w := w) (hs hw)
  have hi : IntegrableOn (realWeight D ρ ε) S := (integrable_realWeight D ρ hd hε hε1).integrableOn
  obtain ⟨hj, he⟩ := mergeShell_mass ρ hl hε (etaCut A ε) Δ
  have hlo := setIntegral_mono_on (hj.const_mul _) hi (measurableSet_mergeShell _ _ _ _)
    (fun w hw => (hb w hw).1)
  have hhi := setIntegral_mono_on hi (hj.const_mul _) (measurableSet_mergeShell _ _ _ _)
    (fun w hw => (hb w hw).2)
  rw [integral_const_mul, he, ← mul_assoc] at hlo hhi
  have hp : 0 < paperMeasure.real Set.univ :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (Complex.ofReal_ne_zero.mp paperMass_ne_zero))
  unfold shellMass independentMass
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right ((le_div_iff₀ hp).mpr hlo) (by positivity),
    div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr hhi) (by positivity)⟩

end

end Anderson4D.Prop36
