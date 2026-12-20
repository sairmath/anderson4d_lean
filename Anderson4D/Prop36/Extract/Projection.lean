module

public import Anderson4D.Prop36.Extract.Covariance

@[expose] public section

/-!
# Fourier tests of a projection

Two integrable densities on different spaces agree after projection if
all their projected Fourier tests agree. The equality persists when
covariances are inserted between the projected slots.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset Filter

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {F : (I → T4) → ℂ} {G : (J → T4) → ℂ}

def liftFreq (e : J → I) (k : J → Z4) : I → Z4 :=
  ∑ j, Pi.single (e j) (k j)

omit [DecidableEq J] in
theorem wave_lift (e : J → I) (k : J → Z4) (v : I → T4) :
    wave (liftFreq e k) v = wave k (v ∘ e) := by
  have h (S : Finset J) :
      wave (∑ j ∈ S, Pi.single (e j) (k j)) v =
        ∏ j ∈ S, charT4 (k j) (v (e j)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [wave, charT4]
    | @insert j S hj ih =>
      rw [sum_insert hj, wave_add, wave_single, ih, prod_insert hj]
  exact h univ

omit [Fintype I] in
theorem lift_add (e : J → I) (k : J → Z4) (s : J) (q : Z4) :
    liftFreq e (k + Pi.single s q) = liftFreq e k + Pi.single (e s) q := by
  have h (i : I) (a b : Z4) : (Pi.single i (a + b) : I → Z4) = Pi.single i a + Pi.single i b := by
    ext j
    by_cases he : j = i <;> simp [he]
  simp only [liftFreq, Pi.add_apply, h, sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem s (mem_univ _), Pi.single_eq_same]
  intro j _ hne
  simp [hne]

theorem projection_covariances (ρ : SmoothCutoff) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (e : J → I) (p : J → J) (S : Finset J)
    (hf : Integrable F (pointsMeasure I)) (hg : Integrable G (pointsMeasure J))
    (ht : ∀ k, test F (liftFreq e k) = test G k) :
    (∫ v, F v * ∏ i ∈ S, (ρ.etaEpsT4 ε (v (e i) - v (e (p i))) : ℂ) ∂pointsMeasure I) =
    ∫ w, G w * ∏ i ∈ S, (ρ.etaEpsT4 ε (w i - w (p i)) : ℂ) ∂pointsMeasure J := by
  induction S using Finset.induction_on generalizing F G with
  | empty =>
    have h := ht 0
    simp only [test, wave_lift] at h
    simpa [wave, charT4] using h
  | @insert s S hs ih =>
    have h (k) : test (addCov ρ (e s) (e (p s)) ε F) (liftFreq e k) =
        test (addCov ρ s (p s) ε G) k := by
      have h₁ := test_addCov ρ (e s) (e (p s)) he hf (liftFreq e k)
      have h₂ := test_addCov ρ s (p s) he hg k
      simp_rw [← lift_add, ht] at h₁
      exact h₁.unique h₂
    simpa only [addCov, prod_insert hs, mul_assoc] using ih
      (integrable_addCov ρ _ _ he he' hf) (integrable_addCov ρ _ _ he he' hg) h

end

end Anderson4D.Prop36.Extract
