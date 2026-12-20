module

public import Anderson4D.Prop36.Asymp.RenormGrowth
public import Anderson4D.Prop36.Extract.PrimitiveMean

@[expose] public section

/-!
# A single summand of the primitive kernel

We pin the right endpoint at zero. Normalizing the absolute value of each
edge separately makes the chosen pairing a nonnegative summand of (4.2).
This also handles signed edges produced by previous reductions.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open MeasureTheory Filter Topology Real Finset

variable {ρ : SmoothCutoff} {n : ℕ}

/-- Only the ordinary estimate at unit coupling is needed at each fixed order. -/
def PrimitiveControl (ρ : SmoothCutoff) (n : ℕ) (hn : 1 ≤ n) : Prop :=
  ∃ S C : ℝ, 0 < S ∧ 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ G, IsAdmissiblePrimitiveInput n G → ∀ z,
      |primitiveKernelDiff ρ 1 ε n hn G z| ≤ primitiveKernelMajorant C 1 ε S n z

theorem control_of_proposition41 (hp : Proposition41 ρ) (hn : 1 ≤ n) :
    PrimitiveControl ρ n hn := by
  obtain ⟨A, S, C, hA, hS, hC, h⟩ := hp
  refine ⟨S, C, hS, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    tendsto_abs_log_nhdsGT_zero_atTop.eventually (eventually_ge_atTop (n / A : ℝ))]
    with ε he he' hl
  intro G hg z
  have ht : (n : ℝ) ≤ A * |log ε| := by
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp hl
  exact ((h 1 ε n hn G ⟨hn, he, he', zero_lt_one, hA, hS, hC, ht⟩ hg).2.2 z).1

theorem control_one (ρ : SmoothCutoff) : PrimitiveControl ρ 1 le_rfl := by
  obtain ⟨S, C, hS, hC, h⟩ := exists_uniform_primitiveKernelBounds_one ρ
  refine ⟨S, C, hS, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_one_le_abs_log] with ε he he' hl
  intro G hg z
  exact (h 1 ε 1 G ⟨le_rfl, he, he', zero_lt_one, zero_lt_one, hS, hC,
    by simpa using hl⟩ hg z).1

variable (ρ) (hn : 1 ≤ n) (κ : PartialPairing (Fin (2 * n)))

/-- No coupling constant is included. -/
def pinned (ε : ℝ) (G : Fin (2 * n - 1) → T4 → ℝ) (z : T4) : ℝ :=
  ∫ v, primitiveIntegrand ρ ε n hn G κ (primitiveAssemble n hn z 0 v)
    ∂pointsMeasure (Fin (2 * n - 2))

theorem pinned_memE (ε : ℝ) (G : Fin (2 * n - 1) → T4 → ℝ)
    (hg : ∀ i, MemEClassT4 (G i)) : MemEClassT4 (pinned ρ hn κ ε G) where
  perm_invariant σ z := by
    have h := primitiveIntegrandIntegral_permute ρ ε n hn G hg κ σ z 0
    rw [permuteT4_zero] at h
    exact h
  even_coord i z := by
    have h := primitiveIntegrandIntegral_coordinateFlip ρ ε n hn G hg κ i z 0
    rw [coordinateFlipT4_zero] at h
    exact h

theorem measurable_pinned (ε : ℝ) (G : Fin (2 * n - 1) → T4 → ℝ)
    (hg : ∀ i, Measurable (G i)) : Measurable (pinned ρ hn κ ε G) := by
  let x := fun p : T4 × (Fin (2 * n - 2) → T4) => primitiveAssemble n hn p.1 0 p.2
  have hx (i) : Measurable (fun p => x p i) := by
    unfold x primitiveAssemble assemble
    split_ifs <;> fun_prop
  have hm : Measurable (fun p => primitiveIntegrand ρ ε n hn G κ (x p)) := by
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun j _ => (hg j).comp ((hx _).sub (hx _))
    · exact Finset.measurable_prod _ fun _ _ =>
        (ρ.measurable_etaEpsT4 ε).comp ((hx _).sub (hx _))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma ae_pinned_edges {z : T4} (hz : z ≠ 0) :
    ∀ᵐ v ∂pointsMeasure (Fin (2 * n - 2)), ∀ j,
      primitiveAssemble n hn z 0 v (primitiveEdgeLeft n hn j) -
        primitiveAssemble n hn z 0 v (primitiveEdgeRight n hn j) ≠ 0 := by
  let : NullSingletonClass paperMeasure := ⟨paperMeasure_singleton⟩
  have hav (x : T4) : ∀ᵐ v : Fin (2 * n - 2) → T4 ∂pointsMeasure _, ∀ i, v i ≠ x :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin (2 * n - 2) => paperMeasure) i x
  have hcol : ∀ᵐ v : Fin (2 * n - 2) → T4 ∂pointsMeasure _, v ∉ collisionSet := by
    rw [pointsMeasure, paperMeasure_eq_volume, ← volume_pi]
    exact compl_mem_ae_iff.mpr volume_collisionSet
  filter_upwards [hav z, hav 0, hcol] with v hv hv' hc
  intro j
  apply sub_ne_zero.mpr
  unfold primitiveAssemble assemble primitiveEdgeLeft primitiveEdgeRight
  split_ifs
  all_goals try first | exact hz | exact Ne.symm (hv _) | exact hv' _
  all_goals simp only [Fin.val_cast] at *
  all_goals try omega
  intro h
  apply hc
  refine ⟨_, _, ?_, h⟩
  intro he
  have : j.val - 1 = j.val + 1 - 1 := congrArg Fin.val he
  have hne : j.val ≠ 0 := by assumption
  omega

private def normalized (A : ℝ) (f : T4 → ℝ) (z : T4) : ℝ :=
  if z = 0 then 0 else |f z| / A

private lemma normalized_memE {f : T4 → ℝ} (hf : MemEClassT4 f) (A : ℝ) :
    MemEClassT4 (normalized A f) := by
  apply memE_of_invariant
  intro e _ hs he z
  have h0 : e 0 = 0 := by simpa using hs 0 0
  have hz : e z = 0 ↔ z = 0 := by rw [← h0, e.injective.eq_iff, h0]
  simp only [normalized, hz, he _ hf]

theorem pinned_le (hκ : κ ∈ primitiveFullPairings n) {ε S C : ℝ} (hl : 0 < |log ε|)
    (hp : ∀ G, IsAdmissiblePrimitiveInput n G → ∀ z,
      |primitiveKernelDiff ρ 1 ε n hn G z| ≤ primitiveKernelMajorant C 1 ε S n z)
    {G : Fin (2 * n - 1) → T4 → ℝ} {A : Fin (2 * n - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (hs : ∀ i, MemEClassT4 (G i))
    (hb : ∀ i x, x ≠ 0 → |G i x| ≤ A i * invSqKer x) {z : T4} (hz : z ≠ 0) :
    |pinned ρ hn κ ε G z| ≤ (∏ i, A i) * (|log ε| ^ n * primitiveKernelMajorant C 1 ε S n z) := by
  let F := fun i => normalized (A i) (G i)
  have hf (i x) : 0 ≤ F i x := by
    have := hA i
    unfold F normalized
    split <;> positivity
  have hi : IsAdmissiblePrimitiveInput n F := by
    refine ⟨fun i => normalized_memE (hs i) _, fun i x => ?_⟩
    rw [abs_of_nonneg (hf _ _)]
    unfold F normalized
    split
    · exact invSqKer_nonneg _
    · rw [div_le_iff₀ (hA i), mul_comm]
      exact hb _ _ ‹_›
  have ha : 0 ≤ ∏ i, A i := prod_nonneg fun i _ => (hA i).le
  have h₁ : |pinned ρ hn κ ε G z| ≤ (∏ i, A i) * pinned ρ hn κ ε F z := by
    unfold pinned
    apply abs_integral_le_integral_abs.trans_eq
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_pinned_edges hn hz] with v hv
    rw [primitiveIntegrand, primitiveIntegrand, abs_mul,
      abs_of_nonneg (primitiveCovarianceProduct_nonneg _ _ _ _ _), ← mul_assoc]
    congr 1
    rw [primitiveChainProduct, primitiveChainProduct, ← prod_mul_distrib, Finset.abs_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [show F i = normalized (A i) (G i) from rfl, normalized, ite_eq_right (hv i),
      mul_div_cancel₀ _ (hA i).ne']
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ ha
  have h₂ : pinned ρ hn κ ε F z ≤ ∑ τ ∈ primitiveFullPairings n, pinned ρ hn τ ε F z :=
    single_le_sum (f := fun τ => pinned ρ hn τ ε F z)
      (fun τ _ => integral_nonneg fun _ => primitiveIntegrand_nonneg _ _ _ _ _ hf _ _) hκ
  apply h₂.trans
  have h₃ := (le_abs_self _).trans (hp F hi z)
  rw [primitiveKernelDiff, primitiveKernel, pow_mul, lamEps_sq hl, one_pow, div_pow,
    one_pow, one_div, inv_mul_le_iff₀ (pow_pos hl _)] at h₃
  exact h₃

end

end Anderson4D.Prop36.Extract.SingleChain
