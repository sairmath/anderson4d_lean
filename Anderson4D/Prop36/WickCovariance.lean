module

public import Anderson4D.Probability.GaussianPolynomialMoments

@[expose] public section

/-!
# Changing the covariance in a Wick product

For a Gaussian family of covariance `C`, the expectation of a Wick
polynomial ordered with covariance `D` is the full pairing sum for
`C - D`. Taking `D` to be block diagonal leaves just the cross pairs.
The argument uses polynomial integration by parts, so repeated spatial
labels and singular covariances are allowed.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {C : ι → ι → ℝ} {X : ι → Ω → ℝ}

/-- Constant-coefficient covariance derivations commute even if the two
kernels are different. -/
private theorem derivation_comm (C D : ι → ι → ℝ) (a x : ι) (p : MvPolynomial ι ℝ) :
    covarianceDerivation C a (covarianceDerivation D x p) =
      covarianceDerivation D x (covarianceDerivation C a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z hp =>
    simp only [covarianceDerivation_mul, covarianceDerivation_X, map_add, covarianceDerivation_C]
    rw [hp]
    ring

/-- Appell identity for differentiation and normal ordering with different kernels. -/
theorem derivation_wick (C D : ι → ι → ℝ) (a : ι) (xs : List ι) :
    covarianceDerivation C a (wickMvPolynomial D xs) =
      ∑ j : Fin xs.length,
        MvPolynomial.C (C a (xs.get j)) * wickMvPolynomial D (xs.eraseIdx j) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [wickMvPolynomial_cons, wickCreation, map_sub, covarianceDerivation_mul,
      covarianceDerivation_X, derivation_comm, ih]
    change _ = ∑ j : Fin (xs.length + 1),
      MvPolynomial.C (C a ((x :: xs).get j)) * wickMvPolynomial D ((x :: xs).eraseIdx j)
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, add_sub_assoc]
    congr 1
    rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [covarianceDerivation_mul, covarianceDerivation_C]
    change _ = MvPolynomial.C (C a (xs.get i)) * wickMvPolynomial D (x :: xs.eraseIdx i)
    rw [wickMvPolynomial_cons, wickCreation]
    ring

/-- The expected Wick product retains exactly the difference between the
actual and the subtracted covariances. -/
theorem expectation_wick_sub (h : GaussianPolynomialLaw μ C X) (D : ι → ι → ℝ)
    (xs : List ι) :
    polynomialExpectation μ X (wickMvPolynomial D xs) =
      wickPairingList (fun a b => C a b - D a b) xs := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [polynomialExpectation, h.measureReal_univ]
    | cons x xs =>
      rw [wickMvPolynomial_cons, wickCreation, h.expectation_sub, h.expectation_X_mul,
        derivation_wick, derivation_wick, h.expectation_fintypeSum,
        h.expectation_fintypeSum, ← Finset.sum_sub_distrib, wickPairingList_cons]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : (xs.eraseIdx j).length < n := by
        have := List.length_eraseIdx_add_one j.isLt
        simp only [List.length_cons] at hlen
        omega
      rw [h.expectation_C_mul, h.expectation_C_mul, ← sub_mul, ih _ hlt _ rfl]

/-- Concatenating normally ordered lists with zero mutual covariance
multiplies their Wick polynomials. -/
theorem wick_append (D : ι → ι → ℝ) (xs ys : List ι)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, D x y = 0) :
    wickMvPolynomial D (xs ++ ys) = wickMvPolynomial D xs * wickMvPolynomial D ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hzero : covarianceDerivation D x (wickMvPolynomial D ys) = 0 := by
      rw [derivation_wick]
      apply Finset.sum_eq_zero
      intro j _
      rw [h x List.mem_cons_self _ (List.get_mem ys j), map_zero, zero_mul]
    rw [List.cons_append, wickMvPolynomial_cons, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),
      wickMvPolynomial_cons, wickCreation, wickCreation, covarianceDerivation_mul, hzero]
    ring

/-- Pull the raw Gaussian moment law back along a labeling, allowing
different slots to refer to the same random variable. -/
theorem gaussianListMomentLaw_comp {α : Type*} (h : GaussianListMomentLaw μ C X)
    (v : α → ι) :
    GaussianListMomentLaw μ (fun a b => C (v a) (v b)) (X ∘ v) where
  covariance_symm a b := h.covariance_symm _ _
  integrable_listProduct xs := by
    apply (h.integrable_listProduct (xs.map v)).congr
    filter_upwards with ω
    simp only [gaussianListProduct, List.map_map, Function.comp_def]
  integral_listProduct xs := by
    rw [← wickPairingList_map C v, ← h.integral_listProduct]
    simp only [gaussianListProduct, List.map_map, Function.comp_def]

end

end Anderson4D.Prop36
