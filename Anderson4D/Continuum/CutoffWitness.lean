module

public import Anderson4D.Continuum.Basic

@[expose] public section

/-!
# A closed witness for `SmoothCutoff` (non-vacuity of the cutoff class)

The main theorems quantify over `ρ : SmoothCutoff`.  This file constructs one
explicitly, so that those statements are not vacuous: the normalized product
`ρ(x) = c · ∏ᵢ φ(xᵢ)` of the even one-dimensional bump
`φ(t) = smoothTransition (1 - t²)`, which is smooth, nonnegative, supported in
the sup-norm unit ball, invariant under coordinate permutations and sign flips
(the class `𝓔`), and normalized to have integral one.

The construction gives `standardCutoff` and proves `nonempty_smoothCutoff`.
-/

noncomputable section

open MeasureTheory

namespace Anderson4D

namespace CutoffWitness

/-- The even one-dimensional bump `φ(t) = smoothTransition (1 - t²)`. -/
def bump1 (t : ℝ) : ℝ := Real.smoothTransition (1 - t ^ 2)

theorem bump1_nonneg (t : ℝ) : 0 ≤ bump1 t := Real.smoothTransition.nonneg _

theorem bump1_even (t : ℝ) : bump1 (-t) = bump1 t := by
  simp [bump1]

theorem bump1_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : bump1 t = 0 := by
  unfold bump1
  apply Real.smoothTransition.zero_of_nonpos
  have : 1 ≤ t ^ 2 := by
    have h := mul_le_mul ht ht zero_le_one (abs_nonneg t)
    simpa [abs_mul_abs_self, sq] using h
  linarith

theorem bump1_zero : bump1 0 = 1 := by
  simp [bump1, Real.smoothTransition.one]

theorem contDiff_bump1 (n : ℕ) : ContDiff ℝ n bump1 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)))

theorem continuous_bump1 : Continuous bump1 :=
  (contDiff_bump1 0).continuous

theorem hasCompactSupport_bump1 : HasCompactSupport bump1 := by
  refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)) ?_
  intro t ht
  apply bump1_eq_zero_of_one_le_abs
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The (positive) integral of the one-dimensional bump. -/
def bumpMass : ℝ := ∫ t, bump1 t

theorem bumpMass_pos : 0 < bumpMass :=
  continuous_bump1.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_bump1 bump1_nonneg (x := 0) (by simp [bump1_zero])

/-- The normalized product bump on `ℝ⁴`. -/
def prodBump (x : R4) : ℝ := (bumpMass ^ dim)⁻¹ * ∏ i, bump1 (x i)

theorem prodBump_nonneg (x : R4) : 0 ≤ prodBump x := by
  unfold prodBump
  have := bumpMass_pos
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => bump1_nonneg _)

theorem prodBump_contDiff (n : ℕ) : ContDiff ℝ n prodBump := by
  unfold prodBump
  refine contDiff_const.mul ?_
  exact contDiff_prod fun i _ => (contDiff_bump1 n).comp (contDiff_pi.1 contDiff_id i)

theorem prodBump_support_subset :
    Function.support prodBump ⊆ Metric.ball (0 : R4) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  intro i
  by_contra hi
  push Not at hi
  apply hx
  unfold prodBump
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  exact bump1_eq_zero_of_one_le_abs (by simpa [Real.norm_eq_abs] using hi)

theorem prodBump_memE : MemEClassR4 prodBump where
  perm_invariant σ x := by
    unfold prodBump
    congr 1
    exact Fintype.prod_equiv σ (fun i => bump1 ((x ∘ σ) i)) (fun i => bump1 (x i))
      (fun i => rfl)
  even_coord i x := by
    unfold prodBump
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [bump1_even]
    · simp [Function.update_of_ne hj]

theorem prodBump_integral : ∫ x, prodBump x = 1 := by
  unfold prodBump
  rw [integral_const_mul]
  have h : ∫ x : R4, ∏ i, bump1 (x i) = bumpMass ^ dim := by
    have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin dim)
      (E := fun _ => ℝ) (fun _ t => bump1 t)
    simpa [bumpMass, Finset.prod_const] using this
  rw [h]
  exact inv_mul_cancel₀ (pow_ne_zero _ bumpMass_pos.ne')

end CutoffWitness

/-- **Blueprint S7.** An explicit smooth cutoff in the class `𝓔`. -/
def standardCutoff : SmoothCutoff where
  toFun := CutoffWitness.prodBump
  radius := 1
  radius_pos := zero_lt_one
  smooth := CutoffWitness.prodBump_contDiff
  nonneg := CutoffWitness.prodBump_nonneg
  support_subset := CutoffWitness.prodBump_support_subset
  memE := CutoffWitness.prodBump_memE
  integral_one := CutoffWitness.prodBump_integral

/-- **Blueprint S7.** The cutoff class is inhabited by a closed term. -/
theorem nonempty_smoothCutoff : Nonempty SmoothCutoff := ⟨standardCutoff⟩

end Anderson4D
