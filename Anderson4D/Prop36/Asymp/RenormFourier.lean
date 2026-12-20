module

public import Anderson4D.Prop36.Asymp.RenormMass

@[expose] public section

/-!
# Fourier transform of a signed extraction

All convolutions use paperMeasure, with its unnormalized positive-exponential
coefficient. The difference is split only almost everywhere after proving joint
integrability. Thus the Fourier identities also hold for the totalized kernels
at exceptional separations.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory
open scoped Convolution

local instance : paperMeasure.IsAddRightInvariant := by
  rw [paperMeasure_eq_volume]
  infer_instance

/-- Paper coefficient of a real kernel. -/
abbrev edgeCoeff (F : T4 → ℝ) (k : Z4) : ℂ :=
  paperFourierCoeff (fun q => (F q : ℂ)) k

/-- Composition of two translation invariant edges. -/
def edgeConv (F H : T4 → ℝ) (q : T4) : ℝ :=
  ∫ u, F u * H (q - u) ∂paperMeasure

variable {F H J : T4 → ℝ}

lemma integrable_edgeConv (hF : Integrable F paperMeasure) (hH : Integrable H paperMeasure) :
    Integrable (edgeConv F H) paperMeasure :=
  hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hH

lemma integrable_edgeMode (hF : Integrable F paperMeasure) (k : Z4) :
    Integrable (fun q => charT4 k q * (F q : ℂ)) paperMeasure :=
  hF.ofReal.bdd_mul (continuous_charT4 k).aestronglyMeasurable
    (.of_forall fun q => (norm_charT4 k q).le)

private lemma charT4_compose (k : Z4) (x y : T4) :
    charT4 k x = charT4 k y * charT4 k (x - y) := by
  have h (a b : T4) : charT4 k (a + b) = charT4 k a * charT4 k b := by
    unfold charT4
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply,
      Pi.add_apply, smul_add, AddCircle.toCircle_add]
    rfl
  rw [← h, add_sub_cancel]

theorem edgeCoeff_conv (hF : Integrable F paperMeasure) (hH : Integrable H paperMeasure)
    (k : Z4) : edgeCoeff (edgeConv F H) k = edgeCoeff F k * edgeCoeff H k := by
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_edgeMode hF k) (integrable_edgeMode hH k))
  refine integral_congr_ae (.of_forall fun q => ?_)
  change charT4 k q * (edgeConv F H q : ℂ) =
    ∫ u, (charT4 k u * (F u : ℂ)) * (charT4 k (q - u) * (H (q - u) : ℂ)) ∂paperMeasure
  rw [edgeConv, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change charT4 k q * ((F u * H (q - u) : ℝ) : ℂ) =
    (charT4 k u * (F u : ℂ)) * (charT4 k (q - u) * (H (q - u) : ℂ))
  rw [charT4_compose k q u, Complex.ofReal_mul]
  ring

lemma edgeCoeff_zero (F : T4 → ℝ) :
    edgeCoeff F 0 = ((∫ u, F u ∂paperMeasure : ℝ) : ℂ) := by
  simp only [edgeCoeff, paperFourierCoeff, charT4_zero, one_mul, integral_complex_ofReal]

lemma edgeCoeff_green (k : Z4) :
    edgeCoeff greenFn k = (greenModeWeight k : ℂ) := paperFourierCoeff_greenFn k

/-- Joint integrability in the endpoint displacement and the outgoing displacement. -/
theorem integrable_renormEdge_joint (hJ : Integrable J paperMeasure) :
    Integrable (fun p : T4 × T4 => J p.2 * (greenFn (p.1 - p.2) - greenFn p.1))
      (paperMeasure.prod paperMeasure) := by
  have hi : Integrable (fun p : T4 × T4 => J p.2 * greenFn (p.1 - p.2))
      (paperMeasure.prod paperMeasure) :=
    hJ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_greenFn_paper
  refine (hi.sub (integrable_greenFn_paper.mul_prod hJ)).congr (.of_forall fun p => ?_)
  simp only [Pi.sub_apply, mul_sub, mul_comm (greenFn p.1)]

lemma integrable_renormEdge (hJ : Integrable J paperMeasure) :
    Integrable (renormEdge J) paperMeasure :=
  (integrable_renormEdge_joint hJ).integral_prod_left

lemma renormEdge_ae (hJ : Integrable J paperMeasure) :
    renormEdge J =ᵐ[paperMeasure] fun q =>
      edgeConv J greenFn q - (∫ u, J u ∂paperMeasure) * greenFn q := by
  have hi : Integrable (fun p : T4 × T4 => J p.2 * greenFn (p.1 - p.2))
      (paperMeasure.prod paperMeasure) :=
    hJ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_greenFn_paper
  filter_upwards [hi.prod_right_ae] with q hq
  change Integrable (fun u => J u * greenFn (q - u)) paperMeasure at hq
  unfold renormEdge edgeConv
  simp_rw [mul_sub]
  rw [integral_sub hq (hJ.mul_const _), integral_mul_const]

/-- Exact gain factor carried by a single extraction, before the incoming edge. -/
theorem edgeCoeff_renormEdge (hJ : Integrable J paperMeasure) (k : Z4) :
    edgeCoeff (renormEdge J) k =
      (edgeCoeff J k - edgeCoeff J 0) * (greenModeWeight k : ℂ) := by
  have hi := integrable_edgeMode (integrable_edgeConv hJ integrable_greenFn_paper) k
  have hc := (integrable_edgeMode integrable_greenFn_paper k).const_mul
    ((∫ u, J u ∂paperMeasure : ℝ) : ℂ)
  calc
    _ = ∫ q, charT4 k q * (edgeConv J greenFn q : ℂ) -
        ((∫ u, J u ∂paperMeasure : ℝ) : ℂ) * (charT4 k q * (greenFn q : ℂ)) ∂paperMeasure := by
      apply integral_congr_ae
      filter_upwards [renormEdge_ae hJ] with q hq
      rw [hq, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    _ = edgeCoeff (edgeConv J greenFn) k - edgeCoeff J 0 * edgeCoeff greenFn k := by
      rw [integral_sub hi hc, integral_const_mul, edgeCoeff_zero]
      rfl
    _ = _ := by rw [edgeCoeff_conv hJ integrable_greenFn_paper, edgeCoeff_green, sub_mul]

theorem integral_renormEdge_zero (hJ : Integrable J paperMeasure) :
    ∫ q, renormEdge J q ∂paperMeasure = 0 := by
  have h := edgeCoeff_renormEdge hJ 0
  rw [sub_self, zero_mul, edgeCoeff_zero] at h
  exact Complex.ofReal_eq_zero.mp h

theorem edgeCoeff_collapsedGreen (hJ : Integrable J paperMeasure) (k : Z4) :
    edgeCoeff (collapsedGreen J) k =
      (edgeCoeff J k - edgeCoeff J 0) * (greenModeWeight k : ℂ) ^ 2 := by
  change edgeCoeff (edgeConv (renormEdge J) greenFn) k = _
  rw [edgeCoeff_conv (integrable_renormEdge hJ) integrable_greenFn_paper,
    edgeCoeff_renormEdge hJ, edgeCoeff_green, sq, mul_assoc]

end

end Anderson4D.Prop36
