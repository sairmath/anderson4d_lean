module

public import Anderson4D.Prop36.Asymp.KernelBounds
public import Anderson4D.Prop36.ShellIntegral
public import Anderson4D.Continuum.LogAsymptotics

@[expose] public section

/-!
# Polar coordinates on a small torus shell

The radius is Euclidean in the principal lift. Transport from the paper measure
to this lift gives the Euclidean shell constant with no extra volume factor.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Set MeasureTheory Real Filter Topology

/-- The fundamental cube used by `torusLift`. -/
def principalCube : Set R4 := Set.univ.pi fun _ => Ico (-π) π

lemma measurableSet_principalCube : MeasurableSet principalCube :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma measurePreserving_greenLocalPoint :
    MeasurePreserving greenLocalPoint (volume.restrict principalCube) paperMeasure := by
  rw [paperMeasure_eq_volume]
  have h := measurePreserving_pi
    (fun _ : Fin dim => volume.restrict (Ioc (-π) (-π + 2 * π)))
    (fun _ : Fin dim => (volume : Measure (AddCircle (2 * π))))
    (fun _ => AddCircle.measurePreserving_mk (2 * π) (-π))
  rw [show -π + 2 * π = π by ring] at h
  simp_rw [← restrict_Ico_eq_restrict_Ioc] at h
  rw [← Measure.restrict_pi_pi] at h
  exact h

lemma measurePreserving_torusLift :
    MeasurePreserving torusLift paperMeasure (volume.restrict principalCube) := by
  refine ⟨measurable_torusLift, ?_⟩
  have h := measurePreserving_greenLocalPoint
  rw [← h.map_eq, Measure.map_map measurable_torusLift h.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_principalCube] with x hx
  exact torusLift_greenLocalPoint (fun i => hx i (mem_univ i))

lemma measurableEmbedding_torusLift : MeasurableEmbedding torusLift :=
  measurable_torusLift.measurableEmbedding
    (Function.LeftInverse.injective (g := greenLocalPoint) greenLocalPoint_torusLift)

/-- A shell bounded away from the pole, with the outer sphere included. -/
def shell (a b : ℝ) : Set T4 := radius ⁻¹' Ioc a b

lemma measurableSet_torusShell (a b : ℝ) : MeasurableSet (shell a b) :=
  measurable_radius measurableSet_Ioc

lemma ne_zero_of_mem_shell {a b : ℝ} (ha : 0 < a) {z : T4} (hz : z ∈ shell a b) :
    z ≠ 0 := by
  rintro rfl
  have h : 0 < radius 0 := ha.trans hz.1
  simp [radius, (torusDistSq_eq_zero_iff 0).mpr rfl] at h

private lemma shell_subset_cube {a b : ℝ} (hb : b < π) :
    {x : R4 | a < √(euclidSq x) ∧ √(euclidSq x) ≤ b} ⊆ principalCube := by
  intro x hx i _
  have hi : |x i| < π := calc
    |x i| = √(x i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(euclidSq x) := Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ < π := hx.2.trans_lt hb
  exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩

/-- Polar coordinates inside the injectivity radius. -/
theorem integral_shell_radial {a b : ℝ} (ha : 0 < a) (hb : b < π) (g : ℝ → ℝ) :
    ∫ z in shell a b, g (radius z) ∂paperMeasure =
      2 * π ^ 2 * ∫ t in Ioc a b, t ^ 3 * g t := by
  let S := {x : R4 | a < √(euclidSq x) ∧ √(euclidSq x) ≤ b}
  change (∫ z in torusLift ⁻¹' S, (fun x => g (√(euclidSq x))) (torusLift z)
    ∂paperMeasure) = _
  rw [measurePreserving_torusLift.setIntegral_preimage_emb measurableEmbedding_torusLift
      (fun x => g (√(euclidSq x))) S,
    Measure.restrict_restrict_of_subset (shell_subset_cube (a := a) hb),
    ← measurePreserving_ofLp_E4.setIntegral_preimage_emb measurableEmbedding_ofLp_E4]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → R4) ⁻¹' S =
      {x : EuclideanSpace ℝ (Fin 4) | a < ‖x‖ ∧ ‖x‖ ≤ b} := by
    ext x
    simp only [S, mem_preimage, mem_ofPred_eq, euclidSq_ofLp, Real.sqrt_sq (norm_nonneg _)]
  rw [hpre, ← integral_indicator (show MeasurableSet
    {x : EuclideanSpace ℝ (Fin 4) | a < ‖x‖ ∧ ‖x‖ ≤ b} from measurable_norm measurableSet_Ioc)]
  simp only [euclidSq_ofLp, Real.sqrt_sq (norm_nonneg _)]
  change (∫ x : EuclideanSpace ℝ (Fin 4), (Ioc a b).indicator g ‖x‖) = _
  rw [integral_radial_E4]
  have he (t : ℝ) : t ^ 3 * (Ioc a b).indicator g t =
      (Ioc a b).indicator (fun u => u ^ 3 * g u) t := by
    simp only [indicator_apply]
    split <;> simp
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc a b ⊆ Ioi 0 from fun t ht => ha.trans ht.1)]

/-- Any negative integral power is bounded on a shell with positive inner radius. -/
lemma integrableOn_shell_inv_pow {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun z => (radius z)⁻¹ ^ n) (shell a b) paperMeasure := by
  refine (integrable_const (a⁻¹ ^ n)).mono'
    (measurable_radius.inv.pow_const n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusShell a b)] with z hz
  have h := (ha.trans hz.1).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr h) (inv_anti₀ ha hz.1.le) n

lemma integral_shell_inv_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ z in shell a b, (radius z)⁻¹ ^ 3 ∂paperMeasure = 2 * π ^ 2 * (b - a) := by
  rw [integral_shell_radial ha hb (fun t => t⁻¹ ^ 3)]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc (f := fun t => t ^ 3 * t⁻¹ ^ 3) (g := fun _ => (1 : ℝ))
    (fun t ht => by have := ha.trans ht.1; field_simp)]
  simp [Real.volume_real_Ioc, hab]

lemma integral_shell_inv_fifth {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ z in shell a b, (radius z)⁻¹ ^ 5 ∂paperMeasure = 2 * π ^ 2 * (a⁻¹ - b⁻¹) := by
  rw [integral_shell_radial ha hb (fun t => t⁻¹ ^ 5)]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc (f := fun t => t ^ 3 * t⁻¹ ^ 5) (g := fun t => t ^ (-2 : ℤ))
    (fun t ht => by have := ha.trans ht.1; field_simp),
    ← intervalIntegral.integral_of_le hab,
    integral_zpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)]
  norm_num
  ring

lemma pole_eq_inv_sq (z : T4) : pole z = (4 * π ^ 2)⁻¹ * (radius z)⁻¹ ^ 2 := by
  rw [pole, ← radius_sq, mul_inv, inv_pow]

lemma integrableOn_shell_pole_sq {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z => pole z ^ 2) (shell a b) paperMeasure := by
  simp_rw [pole_eq_inv_sq, mul_pow, ← pow_mul]
  exact (integrableOn_shell_inv_pow ha 4).const_mul _

/-- Exact logarithm in the normalization of `coeffTable`. -/
theorem integral_shell_pole_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ z in shell a b, pole z ^ 2 ∂paperMeasure = log (b / a) / (8 * π ^ 2) := by
  have he (z : T4) : pole z = (4 * π ^ 2 * radius z ^ 2)⁻¹ := by rw [pole, radius_sq]
  simp_rw [he]
  rw [integral_shell_radial ha hb (fun t => ((4 * π ^ 2 * t ^ 2)⁻¹) ^ 2)]
  rw [setIntegral_congr_fun measurableSet_Ioc (f := fun t => t ^ 3 * ((4 * π ^ 2 * t ^ 2)⁻¹) ^ 2)
    (g := fun t => (16 * π ^ 4)⁻¹ * t⁻¹)
    (fun t ht => by have := ha.trans ht.1; field_simp; ring),
    integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  field_simp
  ring

end

end Anderson4D.Prop36
