module

public import Anderson4D.Prop36.Extract.TwoPoles
public import Anderson4D.Prop36.Extract.Endpoint
public import Anderson4D.Prop36.Extract.UnitKernel

@[expose] public section

/-!
# Polynomial cutoff for a single primitive summand

Bounding all covariance factors by their supremum leaves an ordinary
path of inverse squares. Its integral with fixed endpoints is controlled
by the inverse square at their displacement.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Finset

def pinned (x : T4) {n : ℕ} (v : Fin n → T4) : ℝ :=
  ∏ i : Fin (n + 1), invSqKer (assemble x 0 v i.castSucc - assemble x 0 v i.succ)

private theorem pinned_step {n : ℕ} (x z : T4) (v : Fin n → T4)
    (w : Fin (n + 1) → T4) (hw : w 0 = z) (hv : ∀ i, w i.succ = v i) :
    pinned x w = invSqKer (x - z) * pinned z v := by
  have ht (i : Fin (n + 2)) : assemble x 0 w i.succ = assemble z 0 v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [assemble, hw]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [assemble]
    · simp [assemble, show k.val ≠ n by omega]
      exact hv k
  rw [pinned, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, assemble_zero, Fin.castSucc_succ, ht]
  rfl

theorem pinned_bound (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : ℝ}, 0 ≤ B → ∀ x : T4, x ≠ 0 →
      ∀ f : (Fin n → T4) → ℝ, (∀ v, |f v| ≤ B * pinned x v) →
        |∫ v, f v ∂pointsMeasure (Fin n)| ≤ K * B * invSqKer x := by
  induction n with
  | zero =>
    refine ⟨(pointsMeasure (Fin 0)).real Set.univ, by positivity, ?_⟩
    intro B _ x _ f h
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (B * invSqKer x)) ?_).trans_eq ?_
    · filter_upwards with v
      rw [Real.norm_eq_abs]
      simpa [pinned, assemble] using h v
    · rw [integral_const, smul_eq_mul, mul_assoc]
  | succ n ih =>
    obtain ⟨K, hK, hk⟩ := ih
    have hm := invSqKerMass_nonneg
    refine ⟨16 * K * invSqKerMass, by positivity, ?_⟩
    intro B hb x hx f hf
    by_cases hi : Integrable f (pointsMeasure (Fin (n + 1)))
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T4) 0
      have he : MeasurePreserving e (pointsMeasure (Fin (n + 1)))
          (paperMeasure.prod (pointsMeasure (Fin n))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => paperMeasure) 0
      have hj : Integrable (fun p => f (e.symm p)) (paperMeasure.prod (pointsMeasure (Fin n))) :=
        he.symm.integrable_comp_of_integrable hi
      apply pole_le hx
      rw [← he.symm.integral_comp' f, integral_prod _ hj,
        ← abs_of_nonneg (torusDistSq_nonneg x), ← abs_mul, ← integral_const_mul,
        ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (((integrable_invSqKer_sub_left x).add
        integrable_invSqKer).const_mul (K * B * 8)) ?_).trans_eq ?_
      · have hn : ∀ᵐ z : T4 ∂paperMeasure, z ≠ 0 := compl_mem_ae_iff.mpr (paperMeasure_singleton _)
        filter_upwards [hn] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusDistSq_nonneg x)]
        have hs (v : Fin n → T4) :
            |(f ∘ e.symm) (z, v)| ≤ B * invSqKer (x - z) * pinned z v := by
          apply (hf _).trans_eq
          rw [pinned_step x z v _ (by simp [e]) (by intro i; simp [e]), mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hk (mul_nonneg hb (invSqKer_nonneg _)) z hz
          _ hs) (torusDistSq_nonneg x)).trans ?_
        calc
          _ = K * B * (torusDistSq x * (invSqKer z * invSqKer (x - z))) := by ring
          _ ≤ _ := by
            rw [mul_assoc (K * B) 8]
            exact mul_le_mul_of_nonneg_left (two_poles x z) (by positivity)
      · rw [integral_const_mul, integral_add' (integrable_invSqKer_sub_left x) integrable_invSqKer,
          integral_invSqKer_sub_left, invSqKerMass]
        ring
    · rw [integral_undef hi, abs_zero]
      exact mul_nonneg (by positivity) (invSqKer_nonneg _)

theorem summand_coarse (ρ : SmoothCutoff) {q : ℕ} (hq : 1 ≤ q)
    (κ : PartialPairing (Fin (2 * q))) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ G : Fin (2 * q - 1) → T4 → ℝ, (∀ i, UnitKernel (G i)) →
      ∀ x : T4, x ≠ 0 → |summand ρ ε hq G κ x| ≤ B * (ε ^ N)⁻¹ ^ 2 * invSqKer x := by
  obtain ⟨K, hk, h⟩ := pinned_bound (2 * q - 2)
  obtain ⟨D, hd, hD⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  let s := κ.pairSupport.filter (fun i => i < κ i)
  refine ⟨K * D ^ #s, 2 * #s, by positivity, ?_⟩
  intro ε he he' G hg x hx
  have heq : K * D ^ #s * (ε ^ (2 * #s))⁻¹ ^ 2 = K * (ε⁻¹ ^ dim * D) ^ #s := by
    rw [mul_pow, ← pow_mul, ← inv_pow,
      ← pow_mul, show 2 * #s * 2 = dim * #s by unfold dim; omega]
    ring
  rw [heq]
  apply h (by positivity) x hx
  intro v
  let w := primitiveAssemble q hq x 0 v
  rw [primitiveIntegrand, abs_mul, abs_of_nonneg (primitiveCovarianceProduct_nonneg _ _ _ _ _),
    mul_comm]
  have hb : primitiveCovarianceProduct ρ ε q κ w ≤ (ε⁻¹ ^ dim * D) ^ #s := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => ρ.etaEpsT4_nonneg _ _) (fun _ _ => hD he he' _)
  refine mul_le_mul hb ?_ (abs_nonneg _) (by positivity)
  rw [primitiveChainProduct, Finset.abs_prod, pinned]
  rw [← Equiv.prod_comp (finCongr (show 2 * q - 2 + 1 = 2 * q - 1 by omega))]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (hg _).2 _)

end

end Anderson4D.Prop36.Extract
