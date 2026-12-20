module

public import Anderson4D.Prop36.Extract.Path

@[expose] public section

/-!
# Routing arbitrary frequencies through a chain

Each character on the slots shifts the frequency of the next edge by its
own frequency. With Green kernels every routed integral is nonnegative,
including the zero values when the total frequency fails to vanish.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter

variable {n : ℕ}

def wave {I : Type} [Fintype I] (k : I → Z4) (v : I → T4) : ℂ :=
  ∏ i, charT4 (k i) (v i)

theorem norm_wave {I : Type} [Fintype I] (k : I → Z4) (v : I → T4) : ‖wave k v‖ = 1 := by
  simp [wave, norm_prod, norm_charT4]

theorem continuous_wave {I : Type} [Fintype I] (k : I → Z4) : Continuous (wave k) :=
  continuous_finsetProd _ fun _ _ => (continuous_charT4 _).comp (continuous_apply _)

def pathTest (G : Fin n → T4 → ℂ) (a : Z4) (k : Fin (n + 1) → Z4) : ℂ :=
  ∫ v, charT4 a (v 0) * wave k v *
    (∏ i, G i (v i.castSucc - v i.succ)) ∂pointsMeasure (Fin (n + 1))

theorem pathTest_zero (G : Fin 0 → T4 → ℂ) (a : Z4) (k : Fin 1 → Z4) :
    pathTest G a k = ∫ x, charT4 (a + k 0) x ∂paperMeasure := by
  let f := fun (i : Fin 1) => charT4 (a + k i)
  have h := integral_fintype_prod_eq_prod f (μ := fun _ => paperMeasure)
  simp [pathTest, wave, f] at h ⊢
  exact h

theorem pathTest_step (G : Fin (n + 1) → T4 → ℂ)
    (hi : ∀ i, Integrable (G i) paperMeasure) (a : Z4) (k : Fin (n + 2) → Z4) :
    pathTest G a k = symbol (G 0) (a + k 0) *
      pathTest (fun i : Fin n => G i.succ) (a + k 0) (fun i => k i.succ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => T4) 0
  have he : MeasurePreserving e (pointsMeasure (Fin (n + 2)))
      (paperMeasure.prod (pointsMeasure (Fin (n + 1)))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => paperMeasure) 0
  let f := fun v : Fin (n + 2) → T4 =>
    charT4 a (v 0) * wave k v * ∏ i, G i (v i.castSucc - v i.succ)
  have hf : Integrable f (pointsMeasure (Fin (n + 2))) := by
    refine (integrable_path G hi).bdd_mul (c := 1)
      ((((continuous_charT4 a).comp (continuous_apply 0)).mul (continuous_wave k)).aestronglyMeasurable) ?_
    filter_upwards with w
    simp [norm_charT4, norm_wave]
  have hh (x : T4) (v : Fin (n + 1) → T4) :
      f (e.symm (x, v)) = charT4 (a + k 0) x * G 0 (x - v 0) *
        (wave (fun i => k i.succ) v *
          ∏ i : Fin n, G i.succ (v i.castSucc - v i.succ)) := by
    have ht (i : Fin (n + 1)) : e.symm (x, v) i.succ = v i := by simp [e]
    have h₀ : e.symm (x, v) 0 = x := by simp [e]
    unfold f wave
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i : Fin (n + 1) => G i
      (e.symm (x, v) i.castSucc - e.symm (x, v) i.succ)), charT4_add]
    simp only [Fin.castSucc_zero, h₀, ht, Fin.castSucc_succ]
    ring
  have hi' := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  change (∫ w, f w ∂pointsMeasure _) = _
  refine (he.symm.integral_comp' f).symm.trans ((integral_prod_symm _ hi').trans ?_)
  rw [pathTest, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Function.comp_apply, hh, integral_mul_const, symbol_shift]
  ring

/-- Pointwise comparison in frequency space with the unchanged chain. -/
theorem pathTest_domination (G : Fin n → T4 → ℂ) (B : Fin n → ℝ)
    (hi : ∀ i, Integrable (G i) paperMeasure)
    (hb : ∀ i k, ‖symbol (G i) k‖ ≤ B i * resolvent k)
    (a : Z4) (k : Fin (n + 1) → Z4) :
    ∃ t : ℝ, 0 ≤ t ∧ pathTest (fun _ z => greenFn z) a k = t ∧
      ‖pathTest G a k‖ ≤ (∏ i, B i) * t := by
  induction n generalizing a with
  | zero =>
    simp only [pathTest_zero, integral_charT4_paper, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    split
    · refine ⟨(2 * Real.pi) ^ dim, by positivity, rfl, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact ⟨0, le_rfl, Complex.ofReal_zero.symm, norm_zero.le⟩
  | succ n ih =>
    obtain ⟨t, ht, he, hle⟩ := ih (fun i => G i.succ) (fun i => B i.succ)
      (fun i => hi i.succ) (fun i => hb i.succ) (a + k 0) (fun i => k i.succ)
    have hg (q : Z4) : symbol (fun z => greenFn z) q = (resolvent q : ℂ) := by
      have h : symbol (fun z => greenFn z) q = translatedGreenMode q 0 := by
        simp [symbol, translatedGreenMode]
      rw [h, mode_eq, show charT4 q 0 = 1 by simp [charT4], one_mul]
    refine ⟨resolvent (a + k 0) * t, mul_nonneg (resolvent_nonneg _) ht, ?_, ?_⟩
    · rw [pathTest_step (fun _ z => greenFn z) (fun _ => integrable_greenFn_paper.ofReal),
        hg, he, Complex.ofReal_mul]
    rw [pathTest_step G hi, norm_mul, Fin.prod_univ_succ]
    exact (mul_le_mul (hb _ _) hle (norm_nonneg _)
      ((norm_nonneg _).trans (hb _ _))).trans_eq (by ring)

end

end Anderson4D.Prop36.Extract
