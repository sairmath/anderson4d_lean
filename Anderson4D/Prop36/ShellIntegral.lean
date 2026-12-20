module

public import Mathlib

@[expose] public section

/-!
# The Euclidean shell constant in four dimensions (blueprint node V0d)

The free Green function of `-Δ` on `ℝ⁴` is `G(x) = (4π² |x|²)⁻¹`, and the
"bubble" asymptotics `∫_{ε < |x| ≤ 1} G² ~ log(1/ε) / (8π²)` rest on the exact
shell identity
`∫_{a < |x| ≤ b} ((4π² |x|²)⁻¹)² dx = log (b / a) / (8π²)`  for `0 < a ≤ b`.
The constant comes from the surface area `2π²` of the unit 3-sphere:
`(4π²)⁻² · 2π² = 1 / (8π²)`.

## Main results

* `integral_shell_euclideanSpace`: the identity on `EuclideanSpace ℝ (Fin 4)`, with the
  shell `a < ‖x‖ ≤ b` (polar coordinates via `MeasureTheory.integral_fun_norm_addHaar`).
* `integral_shell_inv_euclidSq_sq`: the same identity on `Fin 4 → ℝ` with Lebesgue
  measure, the shell given by `a² < ∑ xᵢ² ≤ b²` (`euclidSq`). Note `Fin 4 → ℝ` carries the
  sup norm, so the polar computation is done on `EuclideanSpace` and transported along the
  volume-preserving map `WithLp.ofLp`.
* `integrableOn_shell_inv_euclidSq_sq`, `integral_shell_two_mul`, and the bound
  `setIntegral_inv_euclidSq_sq_le_of_subset` for subsets of a shell.
* `card_strictMono_fin`: there are `N.choose s` strictly increasing maps `Fin s → Fin N`;
  `abs_choose_sub_pow_div_factorial_le`: `|N.choose s - N^s/s!| ≤ s² N^(s-1)`.
-/

open MeasureTheory Set

namespace Anderson4D.Prop36

/-- Squared Euclidean norm on `Fin 4 → ℝ` (definitionally the project's
`euclideanDistSq`). -/
def euclidSq (x : Fin 4 → ℝ) : ℝ := ∑ i, x i ^ 2

/-! ## Polar coordinates on `EuclideanSpace ℝ (Fin 4)` -/

local notation "E4" => EuclideanSpace ℝ (Fin 4)

lemma finrank_E4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin

/-- The unit ball of `ℝ⁴` has volume `π² / 2`. -/
lemma volume_real_unitBall_E4 : volume.real (Metric.ball (0 : E4) 1) = Real.pi ^ 2 / 2 := by
  rw [measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [finrank_E4])]
  simp [Nat.factorial]
  positivity

/-- Polar decomposition of radial integrals on `ℝ⁴`: the sphere `S³` has area `2π²`. -/
lemma integral_radial_E4 (g : ℝ → ℝ) :
    ∫ x : E4, g ‖x‖ = 2 * Real.pi ^ 2 * ∫ y in Ioi (0 : ℝ), y ^ 3 * g y := by
  have h := integral_fun_norm_addHaar (volume : Measure E4) g
  rw [finrank_E4, volume_real_unitBall_E4] at h
  rw [h]
  simp only [nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- The one-dimensional radial integral. -/
lemma integral_Ioi_pow_three_mul_indicator {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in Ioi (0 : ℝ), y ^ 3 *
        (Ioc a b).indicator (fun r : ℝ => ((4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ 2) y
      = (16 * Real.pi ^ 4)⁻¹ * Real.log (b / a) := by
  have e1 : ∀ y : ℝ, y ^ 3 *
      (Ioc a b).indicator (fun r : ℝ => ((4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ 2) y
      = (Ioc a b).indicator (fun r : ℝ => r ^ 3 * ((4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ 2) y := by
    intro y; simp only [Set.indicator_apply]; split <;> simp
  simp only [e1]
  have hsub : Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b :=
    Set.inter_eq_self_of_subset_right fun y hy => ha.trans hy.1
  rw [setIntegral_indicator measurableSet_Ioc, hsub]
  have e2 : ∫ y in Ioc a b, y ^ 3 * ((4 * Real.pi ^ 2 * y ^ 2)⁻¹) ^ 2
      = ∫ y in Ioc a b, (16 * Real.pi ^ 4)⁻¹ * y⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy0 : y ≠ 0 := (ha.trans hy.1).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e2, integral_const_mul, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- **Shell identity on `EuclideanSpace ℝ (Fin 4)`.** -/
theorem integral_shell_euclideanSpace {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in {x : E4 | a < ‖x‖ ∧ ‖x‖ ≤ b}, ((4 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) ^ 2
      = Real.log (b / a) / (8 * Real.pi ^ 2) := by
  have hmeas : MeasurableSet {x : E4 | a < ‖x‖ ∧ ‖x‖ ≤ b} :=
    measurable_norm measurableSet_Ioc
  rw [← integral_indicator hmeas]
  have hind : ({x : E4 | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator
      fun x : E4 => ((4 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) ^ 2)
      = fun x : E4 => (Ioc a b).indicator
          (fun r : ℝ => ((4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ 2) ‖x‖ := rfl
  rw [hind, integral_radial_E4, integral_Ioi_pow_three_mul_indicator ha hab]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Integrability of `((4π²‖x‖²)⁻¹)²` on a Euclidean shell. -/
theorem integrableOn_shell_euclideanSpace {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E4 => ((4 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) ^ 2)
      {x : E4 | a < ‖x‖ ∧ ‖x‖ ≤ b} := by
  have hK : IsCompact (Metric.closedBall (0 : E4) b \ Metric.ball 0 a) :=
    (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hcont : ContinuousOn (fun x : E4 => ((4 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) ^ 2)
      (Metric.closedBall (0 : E4) b \ Metric.ball 0 a) := by
    intro x hx
    have hx0 : ‖x‖ ≠ 0 := by
      have : a ≤ ‖x‖ := by simpa using hx.2
      exact (ha.trans_le this).ne'
    have : (4 * Real.pi ^ 2 * ‖x‖ ^ 2) ≠ 0 := by positivity
    exact (((continuous_const.mul (continuous_norm.pow 2)).continuousAt.inv₀ this).pow
      2).continuousWithinAt
  refine (hcont.integrableOn_compact hK).mono_set fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp [Metric.mem_closedBall, Metric.mem_ball, hx.2, hx.1.le]

/-! ## Transfer to `Fin 4 → ℝ` -/

lemma euclidSq_ofLp (x : E4) : euclidSq (WithLp.ofLp x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

lemma ofLp_preimage_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (WithLp.ofLp : E4 → Fin 4 → ℝ) ⁻¹'
        {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2}
      = {x : E4 | a < ‖x‖ ∧ ‖x‖ ≤ b} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, euclidSq_ofLp]
  rw [pow_lt_pow_iff_left₀ ha.le (norm_nonneg x) two_ne_zero,
    pow_le_pow_iff_left₀ (norm_nonneg x) (ha.le.trans hab) two_ne_zero]

lemma measurePreserving_ofLp_E4 :
    MeasurePreserving (WithLp.ofLp : E4 → Fin 4 → ℝ) := PiLp.volume_preserving_ofLp (Fin 4)

lemma measurableEmbedding_ofLp_E4 :
    MeasurableEmbedding (WithLp.ofLp : E4 → Fin 4 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding

/-- **Shell identity on `Fin 4 → ℝ`**: `∫_{a² < |x|² ≤ b²} G(x)² dx = log (b/a) / (8π²)`. -/
theorem integral_shell_inv_euclidSq_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2},
      ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2 = Real.log (b / a) / (8 * Real.pi ^ 2) := by
  rw [← measurePreserving_ofLp_E4.setIntegral_preimage_emb measurableEmbedding_ofLp_E4,
    ofLp_preimage_shell ha hab]
  simp only [euclidSq_ofLp]
  exact integral_shell_euclideanSpace ha hab

/-- Integrability of `G²` on the shell `a² < |x|² ≤ b²` of `Fin 4 → ℝ`. -/
theorem integrableOn_shell_inv_euclidSq_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x : Fin 4 → ℝ => ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2)
      {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2} := by
  rw [← measurePreserving_ofLp_E4.integrableOn_comp_preimage measurableEmbedding_ofLp_E4,
    ofLp_preimage_shell ha hab]
  have h := integrableOn_shell_euclideanSpace (b := b) ha
  refine h.congr_fun (fun x _ => ?_) (measurable_norm measurableSet_Ioc)
  simp [Function.comp, euclidSq_ofLp]

/-- The dyadic shell `a < |x| ≤ 2a`. -/
theorem integral_shell_two_mul {a : ℝ} (ha : 0 < a) :
    ∫ x in {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ (2 * a) ^ 2},
      ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2 = Real.log 2 / (8 * Real.pi ^ 2) := by
  rw [integral_shell_inv_euclidSq_sq ha (by linarith), mul_div_assoc, div_self ha.ne',
    mul_one]

/-! ## Indicator form and bounds -/

lemma measurableSet_shell (a b : ℝ) :
    MeasurableSet {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2} := by
  have hm : Measurable euclidSq := by unfold euclidSq; fun_prop
  exact hm measurableSet_Ioc

/-- The kernel `G²` cut off to a shell is integrable on all of `Fin 4 → ℝ`. -/
theorem integrable_indicator_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable ({x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2}.indicator
      fun x => ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2) :=
  (integrable_indicator_iff (measurableSet_shell a b)).2
    (integrableOn_shell_inv_euclidSq_sq ha hab)

theorem integral_indicator_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x, {x : Fin 4 → ℝ | a ^ 2 < euclidSq x ∧ euclidSq x ≤ b ^ 2}.indicator
      (fun x => ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2) x
      = Real.log (b / a) / (8 * Real.pi ^ 2) := by
  rw [integral_indicator (measurableSet_shell a b), integral_shell_inv_euclidSq_sq ha hab]

/-- **Bound on sub-shells.** For any `s` contained in the shell
`a² < |x|² ≤ R²`, `∫_s G² ≤ log (R/a) / (8π²)`. In particular this applies to
`{x | a² < euclidSq x} ∩ {x | euclidSq x ≤ R²}` and to its intersection with any
measurable set. -/
theorem setIntegral_inv_euclidSq_sq_le_of_subset {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    {s : Set (Fin 4 → ℝ)}
    (hsub : s ⊆ {x | a ^ 2 < euclidSq x ∧ euclidSq x ≤ R ^ 2}) :
    ∫ x in s, ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2
      ≤ Real.log (R / a) / (8 * Real.pi ^ 2) := by
  rw [← integral_shell_inv_euclidSq_sq ha haR]
  exact setIntegral_mono_set (integrableOn_shell_inv_euclidSq_sq ha haR)
    (.of_forall fun x => sq_nonneg _) (.of_forall hsub)

/-- The cut-off form of the bound: `∫_{a² < |x|²} G² · 1_{|x|² ≤ R²} ≤ log (R/a) / (8π²)`. -/
theorem integral_inv_euclidSq_sq_le {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ x in {x : Fin 4 → ℝ | a ^ 2 < euclidSq x},
        {x : Fin 4 → ℝ | euclidSq x ≤ R ^ 2}.indicator
          (fun x => ((4 * Real.pi ^ 2 * euclidSq x)⁻¹) ^ 2) x
      ≤ Real.log (R / a) / (8 * Real.pi ^ 2) := by
  have hm : Measurable euclidSq := by unfold euclidSq; fun_prop
  have hS : MeasurableSet {x : Fin 4 → ℝ | euclidSq x ≤ R ^ 2} := hm measurableSet_Iic
  rw [setIntegral_indicator hS]
  exact le_of_eq (integral_shell_inv_euclidSq_sq ha haR)

/-! ## Counting ordered labels -/

/-- Strictly increasing maps `Fin s → Fin N` correspond to `s`-subsets of `Fin N`. -/
def strictMonoFinEquiv (s N : ℕ) :
    {f : Fin s → Fin N // StrictMono f} ≃ {t : Finset (Fin N) // t.card = s} where
  toFun f := ⟨Finset.univ.image f.1, by
    rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun t := ⟨t.1.orderEmbOfFin t.2, (t.1.orderEmbOfFin t.2).strictMono⟩
  left_inv f := Subtype.ext
    (Finset.orderEmbOfFin_unique _
      (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) f.2).symm
  right_inv t := Subtype.ext (by simp)

/-- The number of strictly increasing maps `Fin s → Fin N` is `N.choose s`. -/
theorem card_strictMono_fin (s N : ℕ) :
    Fintype.card {f : Fin s → Fin N // StrictMono f} = N.choose s := by
  rw [Fintype.card_congr (strictMonoFinEquiv s N)]
  simp

/-- `x^(k+1) - y^(k+1) ≤ (k+1) x^k (x - y)` for `0 ≤ y ≤ x`. -/
lemma pow_succ_sub_pow_succ_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (k : ℕ) :
    x ^ (k + 1) - y ^ (k + 1) ≤ (k + 1) * x ^ k * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ x := hy.trans hyx
    have h1 : y ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hy hyx _
    have e : x ^ (k + 2) - y ^ (k + 2)
        = x * (x ^ (k + 1) - y ^ (k + 1)) + y ^ (k + 1) * (x - y) := by ring
    rw [e]
    have h2 : x * (x ^ (k + 1) - y ^ (k + 1)) ≤ x * ((k + 1) * x ^ k * (x - y)) :=
      mul_le_mul_of_nonneg_left ih hx
    have h3 : y ^ (k + 1) * (x - y) ≤ x ^ (k + 1) * (x - y) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hyx)
    have e2 : x * ((k + 1) * x ^ k * (x - y)) = (k + 1) * x ^ (k + 1) * (x - y) := by ring
    push_cast
    linarith [h2, h3]

/-- Explicit form: `|N.choose s - N^s / s!| ≤ s² N^(s-1)` for every `N`. -/
theorem abs_choose_sub_pow_div_factorial_le (s N : ℕ) :
    |(N.choose s : ℝ) - (N : ℝ) ^ s / s.factorial| ≤ (s : ℝ) ^ 2 * (N : ℝ) ^ (s - 1) := by
  rcases s with _ | k
  · simp
  have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hfac0 : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have hup : (N.choose (k + 1) : ℝ) ≤ (N : ℝ) ^ (k + 1) / (k + 1).factorial :=
    Nat.choose_le_pow_div (k + 1) N
  have hlow : (((N + 1 - (k + 1) : ℕ) : ℝ) ^ (k + 1)) / (k + 1).factorial
      ≤ (N.choose (k + 1) : ℝ) := Nat.pow_le_choose (k + 1) N
  set y : ℝ := ((N + 1 - (k + 1) : ℕ) : ℝ) with hy
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hyN : y ≤ N := by rw [hy]; exact_mod_cast (by omega : N + 1 - (k + 1) ≤ N)
  have hNy : (N : ℝ) - y ≤ k := by
    rw [hy]
    have : N ≤ (N + 1 - (k + 1)) + k := by omega
    have : (N : ℝ) ≤ ((N + 1 - (k + 1) : ℕ) : ℝ) + k := by exact_mod_cast this
    linarith
  have hpow := pow_succ_sub_pow_succ_le hy0 hyN k
  have hNk : 0 ≤ (N : ℝ) ^ k := by positivity
  have key : (N : ℝ) ^ (k + 1) - y ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ k := by
    calc (N : ℝ) ^ (k + 1) - y ^ (k + 1) ≤ (k + 1) * (N : ℝ) ^ k * (N - y) := hpow
      _ ≤ (k + 1) * (N : ℝ) ^ k * k :=
          mul_le_mul_of_nonneg_left hNy (by positivity)
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ k := by
          push_cast; nlinarith [hNk]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hup), Nat.add_sub_cancel]
  have hdiv : (N : ℝ) ^ (k + 1) / (k + 1).factorial - y ^ (k + 1) / (k + 1).factorial
      ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ k := by
    rw [← sub_div, div_le_iff₀ hfac0]
    calc (N : ℝ) ^ (k + 1) - y ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ k := key
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ k * (k + 1).factorial :=
          le_mul_of_one_le_right (by positivity) hfac
  linarith

/-- Existential form, as used for counting ranked dyadic scale labels. -/
theorem exists_abs_choose_sub_pow_div_factorial_le (s : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(N.choose s : ℝ) - (N : ℝ) ^ s / s.factorial| ≤ C * (N : ℝ) ^ (s - 1) :=
  ⟨(s : ℝ) ^ 2, fun N _ => abs_choose_sub_pow_div_factorial_le s N⟩

end Anderson4D.Prop36
