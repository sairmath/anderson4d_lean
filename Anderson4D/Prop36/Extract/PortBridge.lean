module

public import Anderson4D.Prop36.Extract.Compression

@[expose] public section

/-!
# The two existing analytic theorems imply the extraction estimates

Apply Proposition 4.1 to the absolute values of the internal kernels.
The absolute integral of one pairing is a nonnegative summand. Using
unit coupling, exactly q powers of the logarithm undo the coupling
normalization. The other input is the one-block estimate from §4.1.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset

/-- The type of `exists_r322Collapse_le` using the local integral. -/
def CollapseEstimate : Prop :=
  ∀ {supportConstant : ℝ}, 0 < supportConstant →
    ∃ K : ℝ, 0 < K ∧
      ∀ (C lam ε A : ℝ) (n : ℕ) (Gp J : T4 → ℝ) (x : T4),
        0 ≤ C → 0 ≤ lam → 0 ≤ A → 0 < ε → ε ≤ 1 →
        1 ≤ |Real.log ε| → x ≠ 0 → Measurable J → MemEClassT4 J →
        (∀ u, |J u| ≤ primitiveKernelMajorant C lam ε supportConstant n u) →
        (∀ z, z ≠ 0 → |Gp z| ≤ A * invSqKer z) →
        Integrable (collapsed Gp J x) twoPoints →
        |∫ p, collapsed Gp J x p ∂twoPoints| ≤ A * (C * lam) ^ (2 * n) * K * invSqKer x

variable {q : ℕ} (ρ : SmoothCutoff) (ε : ℝ) (hq : 1 ≤ q)
    (G : Fin (2 * q - 1) → T4 → ℝ) (κ : PartialPairing (Fin (2 * q)))

theorem summand_input (hg : ∀ i, UnitKernel (G i)) : RealInput (summand ρ ε hq G κ) := by
  have he (i) := (hg i).1.2
  refine ⟨?_, ?_, ?_⟩
  · let X := T4 × (Fin (2 * q - 2) → T4)
    have hv (i) : Measurable (fun p : X => primitiveAssemble q hq p.1 0 p.2 i) :=
      (measurable_pi_apply _).comp ((measurable_assemble_prod _).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    have hm : Measurable (fun p : X => primitiveIntegrand ρ ε q hq G κ
        (primitiveAssemble q hq p.1 0 p.2)) := by
      unfold primitiveIntegrand primitiveChainProduct primitiveCovarianceProduct
      exact Measurable.mul (Finset.measurable_prod _ fun i _ =>
        (hg i).1.1.comp ((hv _).sub (hv _))) (Finset.measurable_prod _ fun i _ =>
          (ρ.measurable_etaEpsT4 ε).comp ((hv _).sub (hv _)))
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := pointsMeasure (Fin (2 * q - 2)))).measurable
  · intro σ z
    have ht := primitiveIntegrandIntegral_permute ρ ε q hq G he κ σ z 0
    rw [permuteT4_zero] at ht
    exact ht
  · intro i z
    have ht := primitiveIntegrandIntegral_coordinateFlip ρ ε q hq G he κ i z 0
    rw [coordinateFlipT4_zero] at ht
    exact ht

theorem summand_le (hk : κ ∈ primitiveFullPairings q) (z : T4) :
    lamEps 1 ε ^ (2 * q) * |summand ρ ε hq G κ z| ≤
      |primitiveKernelDiff ρ 1 ε q hq (fun i t => |G i t|) z| := by
  let F := fun i t => |G i t|
  have he (v) : |primitiveIntegrand ρ ε q hq G κ v| = primitiveIntegrand ρ ε q hq F κ v := by
    rw [primitiveIntegrand, abs_mul, abs_of_nonneg (primitiveCovarianceProduct_nonneg _ _ _ _ _),
      primitiveChainProduct, Finset.abs_prod]
    rfl
  refine le_trans ?_ (le_abs_self _)
  apply mul_le_mul_of_nonneg_left _ ((even_two_mul q).pow_nonneg _)
  refine le_trans ?_ (single_le_sum (f := fun k => summand ρ ε hq F k z) ?_ hk)
  · unfold summand
    refine abs_integral_le_integral_abs.trans_eq ?_
    simp_rw [he]
  · exact fun k _ => integral_nonneg fun _ =>
      primitiveIntegrand_nonneg ρ ε q hq F (fun _ _ => abs_nonneg _) k _

variable {ρ}

theorem endpointBound_of_estimates (hp : Proposition41 ρ) (hcoll : CollapseEstimate) :
    EndpointBound ρ := by
  obtain ⟨D, S, C, hd, hs, hc, hb⟩ := hp
  obtain ⟨K, hk, h⟩ := hcoll hs
  intro q hq κ hκ
  refine ⟨C ^ (2 * q) * K, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one,
    eventually_one_le_abs_log, tendsto_abs_log_nhdsGT_zero_atTop.eventually
      (eventually_ge_atTop ((q : ℝ) / D))] with ε he he' hl hq'
  intro H G hH hG x hx hi
  have hr : PrimitiveEstimateRegime q 1 ε D S C :=
    ⟨hq, he, he', zero_lt_one, hd, hs, hc, (div_le_iff₀' hd).mp hq'⟩
  have hg : IsAdmissiblePrimitiveInput q (fun i t => |G i t|) := by
    refine ⟨fun i => ⟨fun σ t => congrArg abs ((hG i).1.2.perm_invariant σ t),
      fun j t => congrArg abs ((hG i).1.2.even_coord j t)⟩, fun i t => ?_⟩
    rw [abs_abs]
    exact (hG i).2 t
  let J := summand ρ ε hq G κ
  let a := lamEps 1 ε ^ (2 * q)
  have ha : a = (|Real.log ε| ^ q)⁻¹ := by
    unfold a
    rw [lamEps, one_div, inv_pow, pow_mul, Real.sq_sqrt (abs_nonneg _)]
  have hj := summand_input ρ ε hq G κ hG
  have hj' (u) : |a * J u| ≤ primitiveKernelMajorant C 1 ε S q u := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a by rw [ha]; positivity)]
    exact (summand_le ρ ε hq G κ hκ u).trans ((hb 1 ε q hq _ hr hg).2.2 u).1
  have heq : collapsed H (fun u => a * J u) x = fun p => a * collapsed H J x p := by
    funext p
    unfold collapsed
    ring
  have hi' : Integrable (collapsed H (fun u => a * J u) x) twoPoints := by
    rw [heq]
    exact hi.const_mul _
  have ht := h C 1 ε 1 q H _ x hc.le zero_le_one zero_le_one he he' hl hx
    (hj.1.const_mul a) (hj.2.const_mul a) hj' (fun z _ => by simpa using (hH.2 z)) hi'
  have hl' : 0 < |Real.log ε| := zero_lt_one.trans_le hl
  rw [heq, integral_const_mul, abs_mul, ha, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by ring)

theorem prop36CorrectedFamily_of_estimates (M : NoiseModel)
    (hp : Proposition41 ρ) (hcoll : CollapseEstimate) : Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_endpointBound M (endpointBound_of_estimates hp hcoll)

end

end Anderson4D.Prop36.Extract
