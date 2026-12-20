module

public import Anderson4D.Prop36.CrossPairingSum
public import Anderson4D.Prop36.WickCovariance
public import Anderson4D.Parametrix.WickAtBridge

@[expose] public section

/-!
# Joint Wick moments of the parametrix chains

Index the Gaussian family by the singles, retaining the chain of each
occurrence even if two spatial positions coincide. The product of the
chain Wick factors is one Wick polynomial for the block diagonal part of
the covariance. Changing covariance under expectation leaves the full
contractions between distinct chains.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ}

/-- The raw list moment law for the mollified field, before normal ordering. -/
abbrev FieldMomentLaw (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ) :=
  GaussianListMomentLaw (volume : Measure M.Ω) (fun x y : T4 => ρ.etaEpsT4 ε (x - y))
    (fun x ω => M.xiEps ρ ε ω x)

variable {M : NoiseModel} {ρ : SmoothCutoff} {ε : ℝ}
  (κ : ∀ j, PartialPairing (Fin (m j))) (xt : ∀ j, Fin (m j + 2) → T4)

private def point (s : Single κ) : T4 := xt s.val.1 (varIdx s.val.2)

private def blockCov (ρ : SmoothCutoff) (ε : ℝ) (s t : Single κ) : ℝ :=
  if s.val.1 = t.val.1 then ρ.etaEpsT4 ε (point κ xt s - point κ xt t) else 0

private theorem blockCov_symm (h : FieldMomentLaw M ρ ε) :
    ∀ s t, blockCov κ xt ρ ε s t = blockCov κ xt ρ ε t s := by
  intro s t
  unfold blockCov
  by_cases he : s.val.1 = t.val.1
  · rw [ite_eq_left he, ite_eq_left he.symm]
    exact h.covariance_symm _ _
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

private theorem wick_chain (h : FieldMomentLaw M ρ ε) (j : Fin r) (ω : M.Ω) :
    MvPolynomial.eval (fun s => M.xiEps ρ ε ω (point κ xt s))
        (wickMvPolynomial (blockCov κ xt ρ ε) (chainList κ j)) =
      wickAt M ρ ε (κ j) (xt j) ω := by
  let v : (κ j).singles → Single κ := fun i => ⟨⟨j, i.val⟩, i.property⟩
  let X := fun s ω' => M.xiEps ρ ε ω' (point κ xt s)
  rw [eval_wickMvPolynomial_eq_wickPolynomial _ (blockCov_symm κ xt h) X,
    ← explicitPartialPairingWickList_apply_eq_wickPolynomial]
  refine (explicitPartialPairingWick_finsetSubtype_eq_list (κ j).singles
    (blockCov κ xt ρ ε) X v ω).symm.trans ?_
  rw [wickAt_eq_explicitPartialPairingWick]
  unfold explicitPartialPairingWick explicitPartialPairingWickBy
  apply Finset.sum_congr rfl
  intro π _
  simp only [partialPairingWickWeightBy, blockCov, v, point, X, ite_true]

private theorem wick_flatMap (ρ : SmoothCutoff) (ε : ℝ) (l : List (Fin r)) (hl : l.Nodup) :
    wickMvPolynomial (blockCov κ xt ρ ε) (l.flatMap (chainList κ)) =
      (l.map fun j => wickMvPolynomial (blockCov κ xt ρ ε) (chainList κ j)).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, wick_append, ih hl]
    intro s hs t ht
    obtain ⟨k, hk, ht⟩ := List.mem_flatMap.mp ht
    have hne : j ≠ k := fun e => hj (e.symm ▸ hk)
    rw [blockCov, ite_eq_right]
    rwa [chainList_fst κ hs, chainList_fst κ ht]

private theorem wick_all (h : FieldMomentLaw M ρ ε) (ω : M.Ω) :
    MvPolynomial.eval (fun s => M.xiEps ρ ε ω (point κ xt s))
        (wickMvPolynomial (blockCov κ xt ρ ε) (singleList κ)) =
      ∏ j, wickAt M ρ ε (κ j) (xt j) ω := by
  have hu : (List.finRange r).toFinset = Finset.univ := by ext; simp
  rw [singleList, wick_flatMap _ _ _ _ _ (List.nodup_finRange _),
    ← List.prod_toFinset _ (List.nodup_finRange _), hu, map_prod]
  exact Finset.prod_congr rfl fun j _ => wick_chain κ xt h j ω

/-- At fixed spatial arguments the product of any number of Wick factors
is integrable, including the empty product. -/
theorem integrable_prod_wickAt (h : FieldMomentLaw M ρ ε) :
    Integrable (fun ω => ∏ j, wickAt M ρ ε (κ j) (xt j) ω) := by
  have hlaw := (gaussianListMomentLaw_comp h (point κ xt)).toGaussianPolynomialLaw
  apply (hlaw.integrable_eval (wickMvPolynomial (blockCov κ xt ρ ε) (singleList κ))).congr
  exact Filter.Eventually.of_forall (wick_all κ xt h)

/-- Joint moment formula for Wick factors, with one term per cross matching. -/
theorem integral_prod_wickAt (h : FieldMomentLaw M ρ ε) :
    (∫ ω, ∏ j, wickAt M ρ ε (κ j) (xt j) ω) =
      ∑ π : CrossMatching κ, ∏ s ∈ (join π).crossReps,
        ρ.etaEpsT4 ε (xt s.1 (varIdx s.2) -
          xt ((join π).partner s).1 (varIdx ((join π).partner s).2)) := by
  have hlaw := (gaussianListMomentLaw_comp h (point κ xt)).toGaussianPolynomialLaw
  refine Eq.trans ?_ ((expectation_wick_sub hlaw (blockCov κ xt ρ ε) (singleList κ)).trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (wick_all κ xt h ω).symm)
  rw [pairingSum_cross _ (by intro s t he; rw [blockCov, ite_eq_left he, sub_self])]
  apply Finset.sum_congr rfl
  intro π _
  rw [prod_crossReps_join π (fun s t => ρ.etaEpsT4 ε
    (xt s.1 (varIdx s.2) - xt t.1 (varIdx t.2)))]
  apply Finset.prod_congr rfl
  intro s _
  rw [blockCov, ite_eq_right (π.property s).symm, sub_zero]
  rfl

end

end Anderson4D.Prop36
