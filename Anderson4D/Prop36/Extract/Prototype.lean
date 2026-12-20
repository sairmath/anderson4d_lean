module

public import Anderson4D.Prop36.Extract.Three
public import Anderson4D.Prop36.Extract.Boundary

@[expose] public section

/-!
# The boundary extractions at orders (3,1)

For either position of the extracted pair, its multiplier factors out
exactly at every scale in (0,1]. The remaining (1,1) diagram is admissible.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

variable (ρ : SmoothCutoff) {ε : ℝ} (u : Fin 2 → Z4 × Z4)

private def rest (ε : ℝ) (left : Bool) (v : S11 → T4) : ℂ :=
  translatedGreenMode (if left then (u 0).2 else (u 0).1) (v l) *
    (translatedGreenMode (u 1).1 (v t) * translatedGreenMode (u 1).2 (v t)) *
      ρ.etaEpsT4 ε (v l - v t)

private theorem density_survivor (ε : ℝ) (v : S11 → T4) :
    density ρ ε u survivor v =
      translatedGreenMode (u 0).1 (v l) * translatedGreenMode (u 0).2 (v l) *
        (translatedGreenMode (u 1).1 (v t) * translatedGreenMode (u 1).2 (v t)) *
          ρ.etaEpsT4 ε (v l - v t) := by
  erw [density, Fin.prod_univ_two, show survivor.crossReps = {l} by decide,
    Finset.prod_singleton, profile_one, profile_one]
  rfl

theorem aab_eq (hε : 0 < ε) (h₁ : ε ≤ 1) :
    diagramValue ρ ε _ u aab =
      diagramValue ρ ε _ u survivor * multiplier (pairKernel ρ ε) (u 0).1 := by
  refine boundary_pair_eq hε h₁ cutLeft true (u 0).1 l (rest ρ u ε true) ?_ ?_
  · intro w
    erw [density, Fin.prod_univ_two, show aab.crossReps = {c} by decide,
      Finset.prod_singleton, internal_eq aab 0 front (by decide),
      profile_front, profile_one]
    change translatedGreenMode (u 0).1 (w a) * translatedGreenMode (u 0).2 (w c) *
        ((pairKernel ρ ε (w a - w b) * (greenFn (w b - w c) - greenFn (w a - w c)) : ℝ) : ℂ) *
        (translatedGreenMode (u 1).1 (w d) * translatedGreenMode (u 1).2 (w d)) *
          ρ.etaEpsT4 ε (w c - w d) =
        leg true (pairKernel ρ ε) (u 0).1 (w c) (w a) (w b) *
          (translatedGreenMode (u 0).2 (w c) *
            (translatedGreenMode (u 1).1 (w d) * translatedGreenMode (u 1).2 (w d)) *
              ρ.etaEpsT4 ε (w c - w d))
    simp only [leg, ite_true, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · intro v
    rw [density_survivor]
    simp [rest, mul_assoc]

theorem baa_eq (hε : 0 < ε) (h₁ : ε ≤ 1) :
    diagramValue ρ ε _ u baa =
      diagramValue ρ ε _ u survivor * multiplier (pairKernel ρ ε) (u 0).2 := by
  refine boundary_pair_eq hε h₁ cutRight false (u 0).2 l (rest ρ u ε false) ?_ ?_
  · intro w
    erw [density, Fin.prod_univ_two, show baa.crossReps = {a} by decide,
      Finset.prod_singleton, internal_eq baa 0 back (by decide),
      profile_back, profile_one]
    change translatedGreenMode (u 0).1 (w a) *
        (translatedGreenMode (u 0).2 (w c) - translatedGreenMode (u 0).2 (w b)) *
        ((greenFn (w a - w b) * pairKernel ρ ε (w b - w c) : ℝ) : ℂ) *
        (translatedGreenMode (u 1).1 (w d) * translatedGreenMode (u 1).2 (w d)) *
          ρ.etaEpsT4 ε (w a - w d) =
        leg false (pairKernel ρ ε) (u 0).2 (w a) (w b) (w c) *
          (translatedGreenMode (u 0).1 (w a) *
            (translatedGreenMode (u 1).1 (w d) * translatedGreenMode (u 1).2 (w d)) *
              ρ.etaEpsT4 ε (w a - w d))
    simp only [leg, Bool.false_eq_true, ite_false, Complex.ofReal_mul]
    ring
  · intro v
    rw [density_survivor]
    simp only [rest, Bool.false_eq_true, ite_false]
    ring

/-- The extraction part of the (3,1) problem for all external modes. -/
theorem three_one_limit (Γ : ChainDiagram (twoChains 3 1)) (hn : ¬ Γ.Admissible) :
    Tendsto (scaledSpatial ρ u Γ) (𝓝[>] 0) (𝓝 0) := by
  have hs : ∑ i, twoChains 3 1 i = (∑ i, twoChains 1 1 i) + 2 := by
    simp [Fin.sum_univ_two, twoChains]
  rcases classify_three_one Γ hn with rfl|rfl
  · exact boundary_pair_limit (by decide) (by decide) survivor_admissible hs (u 0).1
      (fun _ => aab_eq ρ u)
  · exact boundary_pair_limit (by decide) (by decide) survivor_admissible hs (u 0).2
      (fun _ => baa_eq ρ u)

end

end Anderson4D.Prop36.Extract
