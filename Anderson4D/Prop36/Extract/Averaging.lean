module

public import Anderson4D.Prop36.Extract.Terminal
public import Anderson4D.Prop36.Extract.Projection

@[expose] public section

/-!
# Fourier tests before and after exterior integration

The exterior variables are independent translates. Their two symbols
are the only boundary factors left on a surviving chain.
-/

set_option warningAsError true
set_option maxHeartbeats 1100000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Finset

variable {n : ℕ} {ρ : SmoothCutoff} {ε : ℝ}

abbrev triple (n : ℕ) :=
  paperMeasure.prod (paperMeasure.prod (pointsMeasure (Fin n)))

def averaged (u : Z4 × Z4) (f : T4 → T4 → (Fin n → T4) → ℂ) (v : Fin n → T4) :=
  ∫ y, ∫ x, charT4 u.1 x * charT4 u.2 y * f x y v ∂paperMeasure ∂paperMeasure

theorem average_test (u : Z4 × Z4) (f : T4 → T4 → (Fin n → T4) → ℂ)
    (hf : Integrable (fun p => f p.1 p.2.1 p.2.2) (triple n))
    {D : (Fin n → T4) → ℂ} (hd : Continuous D) (hn : ∀ v, ‖D v‖ = 1) :
    Integrable (fun v => D v * averaged u f v) (pointsMeasure (Fin n)) ∧
    (∫ v, D v * averaged u f v ∂pointsMeasure (Fin n)) =
      ∫ x, ∫ y, charT4 u.1 x * charT4 u.2 y *
        (∫ v, f x y v * D v ∂pointsMeasure (Fin n)) ∂paperMeasure ∂paperMeasure := by
  let g := fun p : T4 × T4 × (Fin n → T4) =>
    (D p.2.2 * (charT4 u.1 p.1 * charT4 u.2 p.2.1)) * f p.1 p.2.1 p.2.2
  have hi : Integrable g (triple n) := by
    refine hf.bdd_mul (c := 1) ?_ ?_
    · exact ((hd.comp (continuous_snd.comp continuous_snd)).mul
        (((continuous_charT4 _).comp continuous_fst).mul
          ((continuous_charT4 _).comp (continuous_fst.comp continuous_snd)))).aestronglyMeasurable
    filter_upwards with p
    simp [hn, norm_charT4]
  have he : (fun v => D v * averaged u f v) = fun v =>
      ∫ y, ∫ x, g (x, y, v) ∂paperMeasure ∂paperMeasure := by
    funext v
    simp only [averaged, g, mul_assoc, integral_const_mul]
  rw [he]
  refine ⟨hi.integral_prod_right.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi.integral_prod_right, ← integral_prod_symm _ hi,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [g]
  ring

theorem averaged_integrable (u : Z4 × Z4) (f : T4 → T4 → (Fin n → T4) → ℂ)
    (hf : Integrable (fun p => f p.1 p.2.1 p.2.2) (triple n)) :
    Integrable (averaged u f) (pointsMeasure (Fin n)) := by
  simpa using (average_test u f hf (D := fun _ => 1) continuous_const (by simp)).1

private theorem translate_lift {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X → ℂ} (hf : Integrable F μ) {L : T4 → ℂ} (hl : Integrable L paperMeasure)
    {a : X → T4} (ha : Measurable a) :
    Integrable (fun p : T4 × X => L (p.1 - a p.2) * F p.2) (paperMeasure.prod μ) := by
  have ht : MeasurePreserving (fun p : X × T4 => (p.1, p.2 - a p.1))
      (μ.prod paperMeasure) (μ.prod paperMeasure) :=
    MeasurePreserving.skew_product (g := fun p x => x - a p)
      (MeasurePreserving.id μ) (measurable_snd.sub (ha.comp measurable_fst))
      (Eventually.of_forall fun w => (measurePreserving_sub_paper (a w)).map_eq)
  have hi := hf.mul_prod hl
  apply (ht.integrable_comp_of_integrable hi).swap.congr
  filter_upwards with p
  exact mul_comm _ _

theorem strand_integrable (σ : PartialPairing (Fin (n + 1))) (he : 0 < ε) (he' : ε ≤ 1)
    {L R : Kernel} {G : Fin n → Kernel} (hl : Integrable (L ε) paperMeasure)
    (hr : Integrable (R ε) paperMeasure) (hg : ∀ i, Integrable (G i ε) paperMeasure) :
    Integrable (fun p => strand ρ ε σ L R G p.1 p.2.1 p.2.2) (triple (n + 1)) := by
  have hp := integrable_path (fun i => G i ε) hg
  have h (S : Finset (Fin (n + 1))) : Integrable (fun v =>
      (∏ i, G i ε (v i.castSucc - v i.succ)) * ∏ j ∈ S, cov ρ ε σ v j)
      (pointsMeasure (Fin (n + 1))) := by
    induction S using Finset.induction_on with
    | empty => simpa using hp
    | @insert i S hi ih =>
      simp only [prod_insert hi]
      by_cases hlt : i < σ i
      · have heq (v) : cov ρ ε σ v i = ρ.etaEpsT4 ε (v i - v (σ i)) := ite_eq_left hlt
        have ha := integrable_addCov ρ i (σ i) he he' ih
        unfold addCov at ha
        simpa only [heq, mul_assoc, mul_left_comm, mul_comm] using ha
      have heq (v) : cov ρ ε σ v i = 1 := ite_eq_right hlt
      simpa only [heq, one_mul] using ih
  exact translate_lift (translate_lift (h univ) hr (measurable_pi_apply (Fin.last n))) hl
    ((measurable_pi_apply 0).comp measurable_snd)

theorem averaged_strand (u : Z4 × Z4) (σ : PartialPairing (Fin (n + 1)))
    (L R : Kernel) (G : Fin n → Kernel) (z : Fin (n + 1) → T4) :
    averaged u (strand ρ ε σ L R G) z =
      (symbol (L ε) u.1 * charT4 u.1 (z 0)) *
      (symbol (R ε) u.2 * charT4 u.2 (z (Fin.last n))) * spine ρ ε σ G z := by
  have h (x y : T4) : charT4 u.1 x * charT4 u.2 y * strand ρ ε σ L R G x y z =
      (charT4 u.1 x * L ε (x - z 0)) * (charT4 u.2 y * R ε (y - z (Fin.last n))) *
      spine ρ ε σ G z := by unfold strand; ring
  simp only [averaged, h, integral_mul_const, integral_const_mul, symbol_shift]

end

end Anderson4D.Prop36.Extract
