module

public import Anderson4D.Prop36.Extract.Averaging
public import Anderson4D.Prop36.Extract.Matching

@[expose] public section

/-!
# The projected profile of a reduced chain

A reduced chain has the same Fourier tests on its surviving slots
as the original renormalized profile. The result is uniform in the
external and internal frequencies.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset Filter

variable {m n : ℕ} {ρ : SmoothCutoff} {κ : PartialPairing (Fin m)}

structure Reduced (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) where
  d : Fin (m + 1) → ℕ
  H : Fin (m + 1) → Kernel
  budget : Budget ρ (finalActive κ) [] d H
  identity : ∀ (ε : ℝ) (x y : T4) (D : (Fin m → T4) → ℂ), OnSlots (finalActive κ) D →
    Transfer (fun v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ) * D v)
      (tested ρ ε κ (finalActive κ) H [] x y D)

theorem reduced_nonempty (ha : Available ρ κ) : Nonempty (Reduced ρ κ) := by
  obtain ⟨d, H, hb, h⟩ := reduce_chain ha
  exact ⟨d, H, hb, h⟩

namespace Reduced

variable (a : Reduced ρ κ) (e : Fin (n + 1) ≃o ↥(finalActive κ))
  {ε : ℝ} (u : Z4 × Z4) (σ : PartialPairing (Fin (n + 1)))

def projected (ε : ℝ) (u : Z4 × Z4) (σ : PartialPairing (Fin (n + 1))) :=
  averaged u (strand ρ ε σ (first e a.H) (a.H (Fin.last m)) (middle e a.H))

theorem strand_int (he : 0 < ε) (he' : ε ≤ 1) :
    Integrable (fun p => strand ρ ε σ (first e a.H) (a.H (Fin.last m)) (middle e a.H)
      p.1 p.2.1 p.2.2) (triple (n + 1)) :=
  strand_integrable σ he he' ((a.budget.gen _).integrable he he')
    ((a.budget.gen _).integrable he he') (fun _ => (a.budget.gen _).integrable he he')

theorem projected_int (he : 0 < ε) (he' : ε ≤ 1) :
    Integrable (a.projected e ε u σ) (pointsMeasure (Fin (n + 1))) :=
  averaged_integrable u _ (a.strand_int e σ he he')

theorem profile_int (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) (he : 0 < ε) :
    Integrable (profile ρ ε κ u) (pointsMeasure (Fin m)) :=
  averaged_integrable u (fun x y v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ))
    (flatIntegrable_of_fieldMomentLaw (singleOrder m)
      (fieldMomentLaw canonicalNoiseModel ρ he) 0 κ)

theorem project_test (he : 0 < ε) (he' : ε ≤ 1) (hs : ∀ i, (e (σ i)).val = κ (e i))
    (k : Fin (n + 1) → Z4) :
    (∫ v, wave k (fun i => v (e i).val) * profile ρ ε κ u v ∂pointsMeasure (Fin m)) =
      test (a.projected e ε u σ) k := by
  let D := fun v : Fin m → T4 => wave k (fun i => v (e i))
  let f := fun x y v => (detIntegrand ρ ε m κ (assemble x y v) : ℂ)
  have hf : Integrable (fun p => f p.1 p.2.1 p.2.2) (triple m) :=
    flatIntegrable_of_fieldMomentLaw (singleOrder m)
      (fieldMomentLaw canonicalNoiseModel ρ he) 0 κ
  have hd : Continuous D := (continuous_wave _).comp (continuous_pi fun _ => continuous_apply _)
  have hD : OnSlots (finalActive κ) D := by
    intro v w hv
    exact congrArg (wave k) (funext fun i => hv _ (e i).property)
  refine (average_test u f hf hd (fun _ => norm_wave _ _)).2.trans ?_
  refine Eq.trans ?_ (average_test u _ (a.strand_int e σ he he')
    (continuous_wave k) (norm_wave k)).2.symm
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  have hi : Integrable (fun v => f x y v * D v) (pointsMeasure (Fin m)) :=
    Integrable.mul_bdd (c := 1) hy hd.aestronglyMeasurable
      (Eventually.of_forall fun _ => (norm_wave _ _).le)
  exact congrArg (_ * ·) (((a.identity ε x y D hD hi).2).trans
    (terminal_integral ε x y a.budget e hs (wave k)))

end Reduced

end

end Anderson4D.Prop36.Extract
