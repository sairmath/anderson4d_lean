module

public import Anderson4D.Prop36.CoefficientProduct
public import Anderson4D.Continuum.GreenLiftIntegrability

@[expose] public section

/-!
# An integrable majorant for arbitrary fixed-order chains

At each vertex take twice the sum of absolute Green factors from all
earlier vertices. This controls both ordinary edges and every possible
renormalization difference. Each term in the last sum integrates by Haar
translation, so the product is integrable without expanding it into trees.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {n : ℕ}

/-- A bound for either type of edge ending at `i.succ`. -/
def edgeBound (x : Fin (n + 1) → T4) (i : Fin n) : ℝ :=
  2 * ∑ j : Fin (i.val + 1),
    ‖greenFn (x (Fin.castLE (by omega) j) - x i.succ)‖

theorem edgeBound_nonneg (x : Fin (n + 1) → T4) (i : Fin n) : 0 ≤ edgeBound x i := by
  unfold edgeBound
  positivity

private theorem twice_le_edgeBound (x : Fin (n + 1) → T4) (i : Fin n) (j : Fin (n + 1))
    (hj : j.val ≤ i.val) :
    2 * ‖greenFn (x j - x i.succ)‖ ≤ edgeBound x i := by
  unfold edgeBound
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ht := Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin (i.val + 1) =>
    ‖greenFn (x (Fin.castLE (by omega) k) - x i.succ)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j.val, by omega⟩ : Fin (i.val + 1)))
  exact ht

private theorem edgeBound_snoc (v : Fin (n + 1) → T4) (y : T4) (i : Fin n) :
    edgeBound (Fin.snoc v y) i.castSucc = edgeBound v i := by
  unfold edgeBound
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have ha : (Fin.castLE (by omega) j : Fin (n + 2)) =
      (Fin.castLE (by omega) j : Fin (n + 1)).castSucc := Fin.ext rfl
  have hb : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem edgeBound_last (v : Fin (n + 1) → T4) (y : T4) :
    edgeBound (Fin.snoc v y) (Fin.last n) =
      2 * ∑ j : Fin (n + 1), ‖greenFn (y - v j)‖ := by
  unfold edgeBound
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have ha : (Fin.castLE (by omega) j : Fin (n + 2)) = j.castSucc := Fin.ext rfl
  have hb : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_last, ← greenFn_memE.neg_invariant (v j - y), neg_sub]

/-- A triangular product of nonnegative factors. -/
def greenMajorant (x : Fin (n + 1) → T4) : ℝ := ∏ i, edgeBound x i

theorem greenMajorant_nonneg (x : Fin (n + 1) → T4) : 0 ≤ greenMajorant x :=
  Finset.prod_nonneg fun i _ => edgeBound_nonneg x i

theorem integrable_greenMajorant (n : ℕ) :
    Integrable (greenMajorant (n := n)) (pointsMeasure (Fin (n + 1))) := by
  induction n with
  | zero => unfold greenMajorant; simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => T4) (Fin.last (n + 1))
    have he : MeasurePreserving e (pointsMeasure (Fin (n + 2)))
        (paperMeasure.prod (pointsMeasure (Fin (n + 1)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => paperMeasure) (Fin.last (n + 1))
    apply (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp
    have ht (j : Fin (n + 1)) : Integrable
        (fun p : T4 × (Fin (n + 1) → T4) => ‖greenFn (p.1 - p.2 j)‖ * greenMajorant p.2)
        (paperMeasure.prod (pointsMeasure (Fin (n + 1)))) := by
      have hi := integrable_greenFn_sub_mul_lift (fun v => (greenMajorant v : ℂ))
        (fun v => v j) ih.ofReal (measurable_pi_apply j)
      apply hi.norm.congr
      filter_upwards with p
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (greenMajorant _),
        abs_of_nonneg (greenMajorant_nonneg _)]
    apply ((integrable_finsetSum Finset.univ (fun j _ => ht j)).const_mul 2).congr
    filter_upwards with p
    have hs : e.symm p = Fin.snoc p.2 p.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e]
    simp only [Function.comp_apply, hs, ← Finset.sum_mul]
    unfold greenMajorant
    rw [Fin.prod_univ_castSucc, edgeBound_last]
    simp_rw [edgeBound_snoc]
    ring

private theorem diff_le (x : Fin (n + 2) → T4) (p : Fin n × Fin n)
    (hp : p.1 ≤ p.2) : ‖diffFactor x p‖ ≤ edgeBound x p.2.succ := by
  let y := x p.2.succ.succ
  change ‖greenFn (x (varIdx p.2) - y) - greenFn (x (varIdx p.1) - y)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have h₁ : 2 * ‖greenFn (x (varIdx p.2) - y)‖ ≤ edgeBound x p.2.succ :=
    twice_le_edgeBound x p.2.succ (varIdx p.2) le_rfl
  have h₂ : 2 * ‖greenFn (x (varIdx p.1) - y)‖ ≤ edgeBound x p.2.succ :=
    twice_le_edgeBound x p.2.succ (varIdx p.1) (Nat.succ_le_succ hp)
  linarith

private theorem split_bound (κ : PartialPairing (Fin n)) (B : Fin (n + 1) → ℝ) :
    (∏ e, B e) =
      (∏ e : Fin (n + 1), if e.val ∈ ((extract κ).map fun p => p.2.val + 1) then 1 else B e) *
      ((extract κ).map fun p => B p.2.succ).prod := by
  let l := (extract κ).map (fun p => p.2.succ)
  have hnodup : l.Nodup := by
    simpa only [List.map_map, Function.comp_def, l] using
      (extract_map_snd_nodup κ).map (Fin.succ_injective _)
  have he (e : Fin (n + 1)) : e.val ∈ ((extract κ).map fun p => p.2.val + 1) ↔
      e ∈ l.toFinset := by
    simp only [l, List.mem_toFinset, List.mem_map, ← Fin.val_inj, Fin.val_succ]
  have hl : ((extract κ).map fun p => B p.2.succ).prod = ∏ e ∈ l.toFinset, B e := by
    rw [List.prod_toFinset _ hnodup, show l = (extract κ).map (fun p => p.2.succ) from rfl, List.map_map]
    rfl
  rw [hl, ← Fintype.prod_ite_mem l.toFinset, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ l.toFinset <;> simp [he e, h]

/-- All extraction patterns of a given order share the same majorant.
Only uniqueness of the extracted right endpoints and the endpoint order
are used. -/
theorem norm_detIntegrand_le (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin n))
    (x : Fin (n + 2) → T4) :
    ‖detIntegrand ρ ε n κ x‖ ≤ greenMajorant x *
      ‖∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
        ρ.etaEpsT4 ε (x (varIdx i) - x (varIdx (κ i)))‖ := by
  rw [detIntegrand, norm_mul, norm_mul, greenMajorant, split_bound κ (edgeBound x)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul _ _ (norm_nonneg _)
  · apply Finset.prod_nonneg
    intro i _
    split
    · exact zero_le_one
    · exact edgeBound_nonneg _ _
  · rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    split
    · exact le_of_eq (norm_one)
    · have ht := twice_le_edgeBound x i i.castSucc le_rfl
      exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans ht
  · rw [List.norm_prod, List.map_map]
    exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      fun p hp => diff_le x p (extract_spec κ p hp)


end

end Anderson4D.Prop36
