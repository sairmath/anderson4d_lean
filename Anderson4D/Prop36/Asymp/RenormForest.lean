module

public import Anderson4D.Prop36.Asymp.RenormModes
public import Anderson4D.Prop36.Asymp.RenormFourier

@[expose] public section

/-!
# Fourier comparison for a forest of integrable kernels

Use one coordinate for each root position and one for each displacement
toward a parent. These independent Haar coordinates turn the integral
against any product character into the product of single-edge coefficients.
The forest can contain isolated points and chains of different lengths.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset

/-- The vertices in `links` carry an edge to their parent. -/
structure EdgeForest (V : Type) where
  links : Finset V
  parent : V → V
  rank : V → ℕ
  decreases : ∀ i ∈ links, rank (parent i) < rank i

namespace EdgeForest

variable {V : Type} [DecidableEq V] (T : EdgeForest V)

/-- Displacements along the forest, together with all root positions. -/
def coords : (V → T4) →+ (V → T4) where
  toFun v i := if i ∈ T.links then v i - v (T.parent i) else v i
  map_zero' := by ext i; simp
  map_add' := by
    intro v w
    funext i
    by_cases h : i ∈ T.links <;> simp only [Pi.add_apply, h, ite_true, ite_false]
    abel

lemma coords_apply (v : V → T4) (i : V) :
    T.coords v i = if i ∈ T.links then v i - v (T.parent i) else v i := rfl

private def recover (w : V → T4) (i : V) : T4 :=
  if _h : i ∈ T.links then w i + recover w (T.parent i) else w i
termination_by T.rank i
decreasing_by exact T.decreases i _h

lemma surjective_coords : Function.Surjective T.coords := by
  intro w
  refine ⟨T.recover w, funext fun i => ?_⟩
  rw [coords_apply, recover]
  split <;> simp_all

variable [Fintype V]

lemma measurePreserving_coords :
    MeasurePreserving T.coords (pointsMeasure V) (pointsMeasure V) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (pointsMeasure V).IsAddHaarMeasure := by unfold pointsMeasure; infer_instance
  apply AddMonoidHom.measurePreserving _ T.surjective_coords rfl
  apply continuous_pi
  intro i
  simp only [coords_apply]
  split <;> fun_prop

private lemma route_single (q : Z4) (i : V) :
    ∃ l : V → Z4, ∀ v, charT4 q (v i) = pointMode l (T.coords v) := by
  obtain ⟨k, hk⟩ := exists_pointMode i q
  by_cases hi : i ∈ T.links
  · obtain ⟨l, hl⟩ := route_single q (T.parent i)
    refine ⟨k + l, fun v => ?_⟩
    rw [pointMode_add, hk, ← hl, ← charT4_point_add, coords_apply, ite_eq_left hi, sub_add_cancel]
  · exact ⟨k, fun v => by rw [hk, coords_apply, ite_eq_right hi]⟩
termination_by T.rank i
decreasing_by exact T.decreases i hi

/-- Routing uses no restriction on the frequencies at the roots. -/
theorem route (k : V → Z4) :
    ∃ l : V → Z4, ∀ v, pointMode k v = pointMode l (T.coords v) := by
  change ∃ l : V → Z4, ∀ v, (∏ i ∈ (univ : Finset V), charT4 (k i) (v i)) =
    pointMode l (T.coords v)
  suffices ∀ s : Finset V, ∃ l : V → Z4, ∀ v, (∏ i ∈ s, charT4 (k i) (v i)) =
      pointMode l (T.coords v) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun v => by simp [pointMode_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨t, ht⟩ := T.route_single (k i) i
    refine ⟨t + l, fun v => ?_⟩
    rw [prod_insert hi, ht, hl, pointMode_add]

/-- Insert the constant one at each root. -/
def kernel (F : V → T4 → ℝ) (i : V) : T4 → ℝ :=
  if i ∈ T.links then F i else fun _ => 1

/-- Product of translation invariant kernels, one per edge. -/
def density (F : V → T4 → ℝ) (v : V → T4) : ℂ :=
  ∏ i ∈ T.links, (F i (v i - v (T.parent i)) : ℂ)

lemma density_eq (F : V → T4 → ℝ) (v : V → T4) :
    T.density F v = ∏ i, (T.kernel F i (T.coords v i) : ℂ) := by
  rw [density, ← Fintype.prod_ite_mem T.links]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ T.links <;> simp [kernel, coords_apply, h]

variable {F : V → T4 → ℝ}

omit [Fintype V] in
private lemma integrable_kernel (hf : ∀ i ∈ T.links, Integrable (F i) paperMeasure)
    (i : V) : Integrable (T.kernel F i) paperMeasure := by
  unfold kernel
  split
  · exact hf _ ‹_›
  · exact integrable_const _

lemma integrable_density (hf : ∀ i ∈ T.links, Integrable (F i) paperMeasure) :
    Integrable (T.density F) (pointsMeasure V) := by
  have hi := Integrable.fintype_prod (μ := fun _ : V => paperMeasure)
    (f := fun i x => (T.kernel F i x : ℂ)) (fun i => (T.integrable_kernel hf i).ofReal)
  rw [show T.density F = _ from funext (T.density_eq F)]
  exact (T.measurePreserving_coords.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem integral_density (hf : ∀ i ∈ T.links, Integrable (F i) paperMeasure)
    {k l : V → Z4} (hr : ∀ v, pointMode k v = pointMode l (T.coords v)) :
    (∫ v, pointMode k v * T.density F v ∂pointsMeasure V) =
      ∏ i, edgeCoeff (T.kernel F i) (l i) := by
  let H := fun i x => charT4 (l i) x * (T.kernel F i x : ℂ)
  have hi := Integrable.fintype_prod (μ := fun _ : V => paperMeasure)
    (f := H) (fun i => integrable_edgeMode (T.integrable_kernel hf i) _)
  have hm := T.measurePreserving_coords
  have he := integral_map hm.measurable.aemeasurable
    (f := fun w => ∏ i, H i (w i)) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq, pointsMeasure, integral_fintype_prod_eq_prod H] at he
  simp_rw [hr, density_eq, pointMode, ← Finset.prod_mul_distrib]
  exact he.symm


/-- Componentwise multiplier bounds suffice. Each root contributes its
paper volume at frequency zero and vanishes at all other frequencies. -/
theorem modeBound {D : V → ℝ}
    (hf : ∀ i ∈ T.links, Integrable (F i) paperMeasure)
    (hD : ∀ i ∈ T.links, 0 ≤ D i)
    (hb : ∀ i ∈ T.links, ∀ q, ‖edgeCoeff (F i) q‖ ≤ D i * greenModeWeight q) :
    ModeBound (T.density F) (T.density fun _ => greenFn) (∏ i ∈ T.links, D i) := by
  have hg : ∀ _i ∈ T.links, Integrable greenFn paperMeasure :=
    fun _ _ => integrable_greenFn_paper
  refine ⟨prod_nonneg hD, T.integrable_density hf, T.integrable_density hg, fun k => ?_⟩
  obtain ⟨l, hl⟩ := T.route k
  rw [T.integral_density hf hl, T.integral_density (F := fun _ => greenFn) hg hl]
  let d := fun i => if i ∈ T.links then D i else 1
  have hw (i : V) : ∃ w : ℝ,
      edgeCoeff (T.kernel (fun _ => greenFn) i) (l i) = (w : ℂ) ∧
      ‖edgeCoeff (T.kernel F i) (l i)‖ ≤ d i * w := by
    by_cases h : i ∈ T.links
    · exact ⟨greenModeWeight (l i), by simp only [kernel, ite_eq_left h, edgeCoeff_green],
        by simpa only [d, kernel, ite_eq_left h] using hb i h (l i)⟩
    · refine ⟨if l i = 0 then (2 * Real.pi) ^ dim else 0, ?_, ?_⟩
      · simp only [kernel, ite_eq_right h, edgeCoeff, paperFourierCoeff, Complex.ofReal_one,
          mul_one, integral_charT4_paper, apply_ite Complex.ofReal, Complex.ofReal_zero]
      · simp only [kernel, ite_eq_right h, edgeCoeff, paperFourierCoeff, Complex.ofReal_one,
          mul_one, integral_charT4_paper, d, one_mul]
        split
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · rw [norm_zero]
  choose w he hw using hw
  simp_rw [he]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, norm_prod, ← Fintype.prod_ite_mem T.links D,
    ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hw i)

end EdgeForest

end

end Anderson4D.Prop36
