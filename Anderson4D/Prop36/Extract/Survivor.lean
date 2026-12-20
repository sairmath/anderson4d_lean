module

public import Anderson4D.Prop36.Extract.Covariance

@[expose] public section

/-!
# Domination by the admissible survivor

On every chain take the product of L¹ kernels on the successive
differences. Fourier domination of each edge by a multiple of the
Green resolvent implies domination of the complete integral, with all
boundary modes and covariance edges present.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Finset ChainDiagram

variable {I : Type} [Fintype I] [DecidableEq I] {F G : (I → T4) → ℂ} {B : ℝ}

theorem Dominated.mode (h : Dominated F G B) (k : Z4) (i : I) :
    Dominated (fun v => translatedGreenMode k (v i) * F v)
      (fun v => translatedGreenMode k (v i) * G v) B := by
  have hi {f : (I → T4) → ℂ} (hf : Integrable f (pointsMeasure I)) :
      Integrable (fun v => translatedGreenMode k (v i) * f v) (pointsMeasure I) := by
    apply hf.bdd_mul (c := 1)
    · simp_rw [mode_eq]
      exact (((continuous_charT4 _).measurable.comp
        (measurable_pi_apply i)).mul measurable_const).aestronglyMeasurable
    exact Eventually.of_forall fun _ => norm_mode_le _ _
  refine ⟨hi h.left, hi h.right, fun q => ?_⟩
  have he (f : (I → T4) → ℂ) :
      test (fun v => translatedGreenMode k (v i) * f v) q =
        (resolvent k : ℂ) * test f (q + Pi.single i k) := by
    rw [test, test, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [mode_eq, wave_add, wave_single]
    ring
  rw [he, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (resolvent_nonneg _),
    Complex.re_ofReal_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h.bound _) (resolvent_nonneg k)

theorem Dominated.modes {J : Type} (h : Dominated F G B) (S : Finset J)
    (k : J → Z4) (i : J → I) :
    Dominated (fun v => (∏ j ∈ S, translatedGreenMode (k j) (v (i j))) * F v)
      (fun v => (∏ j ∈ S, translatedGreenMode (k j) (v (i j))) * G v) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert j S hj ih =>
    simpa only [prod_insert hj, mul_assoc] using ih.mode (k j) (i j)

variable {r : ℕ} {n : Fin r → ℕ}

abbrev orders (n : Fin r → ℕ) (j : Fin r) := n j + 1

def paths (H : ∀ j, Fin (n j) → T4 → ℂ) (v : Slot (orders n) → T4) : ℂ :=
  ∏ j, ∏ i, H j i (v ⟨j, i.castSucc⟩ - v ⟨j, i.succ⟩)

theorem paths_integrable (H : ∀ j, Fin (n j) → T4 → ℂ)
    (hi : ∀ j i, Integrable (H j i) paperMeasure) :
    Integrable (paths H) (pointsMeasure (Slot (orders n))) := by
  apply ((measurePreserving_slotEquiv (orders n)).integrable_comp_emb
    (slotEquiv _).measurableEmbedding).mp
  exact Integrable.fintype_prod_dep
    (f := fun j (v : Fin (n j + 1) → T4) => ∏ i, H j i (v i.castSucc - v i.succ))
    (fun j => integrable_path (H j) (hi j))

theorem test_paths (H : ∀ j, Fin (n j) → T4 → ℂ) (k : Slot (orders n) → Z4) :
    test (paths H) k = ∏ j, pathTest (H j) 0 (fun i => k ⟨j, i⟩) := by
  have hz (x : T4) : charT4 0 x = 1 := by simp [charT4]
  simp only [test, wave, paths, Fintype.prod_sigma, ← prod_mul_distrib, pathTest, hz, one_mul]
  exact integral_slot_prod (orders n) (fun j v => wave (fun i => k ⟨j, i⟩) v *
    ∏ i, H j i (v i.castSucc - v i.succ))

theorem paths_green (Γ : ChainDiagram (orders n)) :
    paths (n := n) (fun _ _ z => greenFn z) = greenProduct Γ := by
  funext v
  rw [paths, greenProduct, greenEdges, prod_filter, Fintype.prod_sigma]
  apply prod_congr rfl
  intro j _
  symm
  change (∏ i : Fin (n j + 1), if i.val + 1 < n j + 1 then
    (greenFn (v ⟨j, i⟩ - v (nextSlot ⟨j, i⟩)) : ℂ) else 1) = _
  rw [Fin.prod_univ_castSucc]
  have h (i : Fin (n j)) : i.castSucc.val + 1 < n j + 1 := Nat.succ_lt_succ i.isLt
  simp only [h, ite_true, Fin.val_last, lt_self_iff_false, ite_false, mul_one]
  apply prod_congr rfl
  intro i _
  have ht : nextSlot (m := orders n) ⟨j, i.castSucc⟩ = ⟨j, i.succ⟩ := by
    simp [nextSlot, orders]
    rfl
  rw [ht]

theorem paths_dominated (H : ∀ j, Fin (n j) → T4 → ℂ) (C : ∀ j, Fin (n j) → ℝ)
    (hi : ∀ j i, Integrable (H j i) paperMeasure)
    (hb : ∀ j i k, ‖symbol (H j i) k‖ ≤ C j i * resolvent k)
    (Γ : ChainDiagram (orders n)) :
    Dominated (paths H) (greenProduct Γ) (∏ j, ∏ i, C j i) := by
  rw [← paths_green Γ]
  refine ⟨paths_integrable H hi, paths_integrable _ (fun _ _ => integrable_greenFn_paper.ofReal),
    fun k => ?_⟩
  choose t ht he hle using fun j => pathTest_domination (H j) (C j) (hi j) (hb j)
    0 (fun i => k ⟨j, i⟩)
  rw [test_paths, test_paths, norm_prod]
  simp_rw [he]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hle j)

theorem survivor_domination (ρ : SmoothCutoff) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hm : ∀ j, 1 ≤ orders n j) (u : Fin r → Z4 × Z4)
    (Γ : ChainDiagram (orders n)) (ha : Γ.Admissible)
    (H : ∀ j, Fin (n j) → T4 → ℂ) (C : ∀ j, Fin (n j) → ℝ)
    (hi : ∀ j i, Integrable (H j i) paperMeasure)
    (hc : ∀ j i, 0 ≤ C j i) (hb : ∀ j i k, ‖symbol (H j i) k‖ ≤ C j i * resolvent k) :
    ‖∫ v, boundaryModes hm u v * paths H v * etaProduct ρ ε Γ v
      ∂pointsMeasure (Slot (orders n))‖ ≤
      (∏ j, ∏ i, C j i) * ‖diagramValue ρ ε _ u Γ‖ := by
  apply dominated_by_survivor ρ hm u Γ ha he he'
    (prod_nonneg fun j _ => prod_nonneg fun i _ => hc j i)
  have h := (paths_dominated H C hi hb Γ).modes univ (fun j => (u j).2) (endSlot hm)
  simpa only [boundaryModes, mul_assoc] using h.modes univ (fun j => (u j).1) (startSlot hm)

end

end Anderson4D.Prop36.Extract
