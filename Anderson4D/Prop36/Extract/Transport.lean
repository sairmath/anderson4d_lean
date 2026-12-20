module

public import Anderson4D.Prop36.Extract.Collapse
public import Anderson4D.Prop36.Extract.Fourier

@[expose] public section

/-!
# Transport of a mode through an extracted block

The profile is kept on all slots until after the outgoing Green
difference has been integrated. Averaging over the outgoing point
computes its value at zero by simultaneous translation of the slots.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter

variable {I : Type} [Fintype I] {P : (I → T4) → ℂ}

attribute [local instance] volume_neg

def defect (P : (I → T4) → ℂ) (i j : I) (y : T4) (w : I → T4) : ℂ :=
  ((greenFn (y - w j) : ℂ) - greenFn (y - w i)) * P w

theorem defect_joint (hP : Integrable P) (i j : I) :
    Integrable (Function.uncurry (defect P i j)) (paperMeasure.prod volume) := by
  have h (k : I) := integrable_greenFn_sub_mul_lift P (fun w => w k) hP (measurable_pi_apply k)
  apply ((h j).sub (h i)).congr
  filter_upwards with p
  simp only [Function.uncurry, defect, sub_mul, Pi.sub_apply]

omit [Fintype I] in
theorem defect_translate (ht : ∀ w z, P (w + fun _ => z) = P w)
    (i j : I) (y : T4) (w : I → T4) :
    defect P i j y (w + fun _ => y) = defect P i j 0 w := by
  simp only [defect, Pi.add_apply, ht, zero_sub, show ∀ z : T4, y - (z + y) = -z by
    intro z; abel]

theorem defect_integrable (hP : Integrable P) (ht : ∀ w z, P (w + fun _ => z) = P w)
    (i j : I) : Integrable (defect P i j 0) := by
  have : NeZero paperMeasure := by rw [paperMeasure_eq_volume]; infer_instance
  obtain ⟨y, hy⟩ := (defect_joint hP i j).prod_right_ae.exists
  have hi : Integrable (defect P i j y) := hy
  exact (hi.comp_add_right (fun _ => y)).congr
    (Eventually.of_forall (defect_translate ht i j y))

omit [Fintype I] in
private theorem defect_endpoint (i j : I) (k : Z4) (w : I → T4) :
    (∫ y, charT4 k (w i - y) * defect P i j y w ∂paperMeasure) =
      (resolvent k : ℂ) * (P w * (charT4 k (w i - w j) - 1)) := by
  rw [paperMeasure_eq_volume, ← integral_sub_left_eq_self
    (fun y => charT4 k (w i - y) * defect P i j y w) volume (w i), ← paperMeasure_eq_volume]
  have h (y : T4) :
      charT4 k (w i - (w i - y)) * defect P i j (w i - y) w =
        (charT4 k y * (greenFn (y - (w i - w j)) : ℂ) -
          charT4 k y * (greenFn (y - 0) : ℂ)) * P w := by
    rw [sub_sub_cancel, defect, show w i - y - w j = -(y - (w i - w j)) by abel,
      show w i - y - w i = -(y - 0) by abel, greenFn_memE.neg_invariant,
      greenFn_memE.neg_invariant]
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_sub (mode_green_integrable k _) (mode_green_integrable k _)]
  change (translatedGreenMode k _ - translatedGreenMode k 0) * P w = _
  rw [mode_eq, mode_eq, show charT4 k 0 = 1 by simp [charT4]]
  ring

/-- The Haar volume accounts for the free common translation of the
unrestricted block integral in `blockMultiplier`. -/
theorem transport (hP : Integrable P) (ht : ∀ w z, P (w + fun _ => z) = P w)
    (i j : I) (k : Z4) :
    (paperMeasure.real Set.univ : ℂ) * (∫ w, charT4 k (w i) * defect P i j 0 w) =
      blockMultiplier P j i k := by
  let F := fun y w => charT4 k (w i - y) * defect P i j y w
  have hF : Integrable (Function.uncurry F) (paperMeasure.prod volume) := by
    apply (defect_joint hP i j).bdd_mul (f := fun p => charT4 k (p.2 i - p.1)) (c := 1)
    · have hm : Measurable (fun p : T4 × (I → T4) => p.2 i - p.1) := by fun_prop
      exact ((continuous_charT4 k).measurable.comp hm).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => (norm_charT4 _ _).le
  have hc (y : T4) : (∫ w, F y w) = ∫ w, charT4 k (w i) * defect P i j 0 w := by
    rw [← integral_add_right_eq_self (F y) (fun _ => y)]
    simp only [F, Pi.add_apply, add_sub_cancel_right, defect_translate ht]
  have hs := integral_integral_swap hF
  simp_rw [hc] at hs
  rw [integral_const, Complex.real_smul] at hs
  refine hs.trans ?_
  rw [blockMultiplier, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (defect_endpoint i j k))

/-- Positive-exponential Fourier coefficient in the paper measure. -/
def symbol (H : T4 → ℂ) (k : Z4) : ℂ :=
  ∫ x, charT4 k x * H x ∂paperMeasure

/-- Inserting a block into a live edge with incoming kernel H, with the
outgoing point translated to zero. -/
def insertBlock (H : T4 → ℂ) (P : (I → T4) → ℂ) (i j : I) (x : T4) : ℂ :=
  ∫ w, H (x - w i) * defect P i j 0 w

variable {H : T4 → ℂ}

theorem lift_edge (hH : Integrable H paperMeasure) {F : (I → T4) → ℂ}
    (hf : Integrable F) (i : I) :
    Integrable (fun p : T4 × (I → T4) => H (p.1 - p.2 i) * F p.2)
      (paperMeasure.prod volume) := by
  have ht : MeasurePreserving (fun p : (I → T4) × T4 => (p.1, p.2 - p.1 i))
      (volume.prod paperMeasure) (volume.prod paperMeasure) :=
    MeasurePreserving.skew_product (g := fun (w : I → T4) (x : T4) => x - w i)
      (MeasurePreserving.id (volume : Measure (I → T4)))
      (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)) (Eventually.of_forall fun w => (measurePreserving_sub_paper (w i)).map_eq)
  have hi := hf.mul_prod hH
  apply ((ht.integrable_comp hi.aestronglyMeasurable).mpr hi).swap.congr
  filter_upwards with p
  exact mul_comm _ _

theorem insertBlock_integrable (hH : Integrable H paperMeasure)
    (hP : Integrable P) (ht : ∀ w z, P (w + fun _ => z) = P w) (i j : I) :
    Integrable (insertBlock H P i j) paperMeasure :=
  (lift_edge hH (defect_integrable hP ht i j) i).integral_prod_left

theorem symbol_shift (H : T4 → ℂ) (k : Z4) (z : T4) :
    (∫ x, charT4 k x * H (x - z) ∂paperMeasure) = symbol H k * charT4 k z := by
  rw [symbol, paperMeasure_eq_volume, ← integral_add_right_eq_self
    (fun x => charT4 k x * H (x - z)) z, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_add, add_sub_cancel_right, mul_right_comm]

theorem symbol_insertBlock (hH : Integrable H paperMeasure)
    (hP : Integrable P) (ht : ∀ w z, P (w + fun _ => z) = P w) (i j : I) (k : Z4) :
    (paperMeasure.real Set.univ : ℂ) * symbol (insertBlock H P i j) k =
      symbol H k * blockMultiplier P j i k := by
  let F := fun (x : T4) (w : I → T4) => charT4 k x * (H (x - w i) * defect P i j 0 w)
  have hF : Integrable (Function.uncurry F) (paperMeasure.prod volume) := by
    have hm : Measurable (fun p : T4 × (I → T4) => charT4 k p.1) :=
      (continuous_charT4 k).measurable.comp measurable_fst
    exact (lift_edge hH (defect_integrable hP ht i j) i).bdd_mul
      (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun _ => (norm_charT4 _ _).le)
  have he (w : I → T4) : (∫ x, F x w ∂paperMeasure) =
      symbol H k * (charT4 k (w i) * defect P i j 0 w) := by
    simp only [F, ← mul_assoc, integral_mul_const, symbol_shift]
  have hs : symbol (insertBlock H P i j) k = ∫ x, ∫ w, F x w ∂volume ∂paperMeasure := by
    simp only [symbol, insertBlock, F, integral_const_mul]
  rw [hs, integral_integral_swap hF]
  simp_rw [he]
  rw [integral_const_mul, mul_left_comm, transport hP ht]

end

end Anderson4D.Prop36.Extract
