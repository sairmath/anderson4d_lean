module

public import Anderson4D.Prop36.Extract.Fourier
public import Anderson4D.Prop36.Extract.Quadratic

@[expose] public section

/-!
# Multiplier bound for each primitive pairing

A block with n slots loses a power of the logarithm relative to n/2.
The bound permits different even kernels on the internal Green edges
provided they obey the same inverse square bound.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology Finset ChainDiagram

variable {n : ℕ} (Γ : Block n) (ρ : SmoothCutoff)

/-- The internal density with arbitrary kernels on the path edges. -/
def blockWeight (ε : ℝ) (G : ↥Γ.greenEdges → T4 → ℂ) (w : Slot (singleOrder n) → T4) : ℂ :=
  (∏ s : ↥Γ.greenEdges, G s (w s - w (nextSlot s.val))) * etaProduct ρ ε Γ w

theorem blockWeight_even (ε : ℝ) (G : ↥Γ.greenEdges → T4 → ℂ)
    (he : ∀ s z, G s (-z) = G s z) (w : Slot (singleOrder n) → T4) :
    blockWeight Γ ρ ε G (-w) = blockWeight Γ ρ ε G w := by
  have hn (x y : T4) : -x - -y = -(x - y) := by abel
  simp only [blockWeight, etaProduct_eq_prod, Pi.neg_apply, hn, he, (ρ.etaEpsT4_memE ε).neg_invariant]

theorem blockWeight_translate (ε : ℝ) (G : ↥Γ.greenEdges → T4 → ℂ)
    (w : Slot (singleOrder n) → T4) (z : T4) :
    blockWeight Γ ρ ε G (w + fun _ => z) = blockWeight Γ ρ ε G w := by
  simp only [blockWeight, etaProduct_eq_prod, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem blockWeight_le (A ε : ℝ) (hA : 1 ≤ A) (G : ↥Γ.greenEdges → T4 → ℂ)
    (hG : ∀ s z, z ≠ 0 → ‖G s z‖ ≤ A * ‖z‖⁻¹ ^ 2)
    (hη : ∀ z, ‖(ρ.etaEpsT4 ε z : ℂ)‖ ≤ kernelBound A ε true z)
    (w : Slot (singleOrder n) → T4) (hw : w ∉ collisionSet) :
    ‖blockWeight Γ ρ ε G w‖ ≤ twoKindMajorant Γ.edgeKind Γ.edgeSrc Γ.edgeTgt A ε w := by
  rw [blockWeight, etaProduct_eq_prod, prod_subtype Γ.etaReps (fun _ => Iff.rfl),
    norm_mul, norm_prod, norm_prod, twoKindMajorant, Fintype.prod_sum_type]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hη _))
    (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_nonneg fun _ _ => kernelBound_nonneg (zero_le_one.trans hA) _ _)
  intro s _
  exact hG s _ fun h => hw ⟨_, _, Γ.edges_ne (.inl s), sub_eq_zero.mp h⟩

private theorem enlarge (A : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ A ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z,
      ‖(ρ.etaEpsT4 ε z : ℂ)‖ ≤ kernelBound B ε true z := by
  obtain ⟨D, _, hd⟩ := ρ.exists_pos_etaEpsT4_uniform_bound
  let B := max (max 1 A) (max D (2 * ρ.radius))
  have h₁ : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : 2 * ρ.radius ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, h₁, h₂, fun ε he he' z => ?_⟩
  by_cases hz : ρ.etaEpsT4 ε z = 0
  · rw [hz, Complex.ofReal_zero, norm_zero]
    exact kernelBound_nonneg (zero_le_one.trans h₁) _ _
  have hm : z ∈ {y : T4 | ‖y‖ ≤ B * ε} :=
    (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero he hz).le.trans
      (mul_le_mul_of_nonneg_right h₄ he.le)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.etaEpsT4_nonneg _ _),
    kernelBound, Set.indicator_of_mem hm, Pi.one_apply, mul_one, mul_comm B]
  exact (hd he he' z).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

/-- F2, uniform in the routed frequency, the chosen endpoints, and all
internal kernels satisfying the physical bound. -/
theorem primitive_multiplier_bound (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n) (A : ℝ) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (G : ↥Γ.greenEdges → T4 → ℂ),
      (∀ s z, G s (-z) = G s z) →
      (∀ s z, z ≠ 0 → ‖G s z‖ ≤ A * ‖z‖⁻¹ ^ 2) →
      ∀ (i j : Fin n) (k : Z4),
        ‖blockMultiplier (blockWeight Γ ρ ε G) (pos i) (pos j) k‖ ≤
          C * |Real.log ε| ^ (n / 2 - 1) := by
  obtain ⟨B, hb, hab, hη⟩ := enlarge ρ A
  obtain ⟨C, hC⟩ := quadraticMajorant_bound Γ B hb hp
  refine ⟨C / 2, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one]
    with ε hc he he'
  intro G hsym hG i j k
  refine (norm_blockMultiplier_le _ _ (blockWeight_even Γ ρ ε G hsym) hc.1 ?_ k).trans ?_
  · filter_upwards [compl_mem_ae_iff.mpr volume_collisionSet] with w hw
    exact (mul_le_mul_of_nonneg_left
      (blockWeight_le Γ ρ B ε hb G (fun s z hz => (hG s z hz).trans
        (mul_le_mul_of_nonneg_right hab (by positivity))) (hη ε he he') w hw)
      (torusDistSq_nonneg _)).trans (norm_sq_cancel Γ B hn hb ε w hw i j)
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc.2 (by norm_num)

theorem green_primitive_bound (hp : IsPrimitive (Γ.internal 0)) (hn : 2 ≤ n) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (i j : Fin n) (k : Z4),
      ‖blockMultiplier (blockWeight Γ ρ ε (fun _ z => greenFn z)) (pos i) (pos j) k‖ ≤
        C * |Real.log ε| ^ (n / 2 - 1) := by
  obtain ⟨A, ha, hG⟩ := greenFn_le
  obtain ⟨C, hC⟩ := primitive_multiplier_bound Γ ρ hp hn A
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ε hc
  refine hc _ (fun _ z => congrArg Complex.ofReal (greenFn_memE.neg_invariant z)) ?_
  intro _ z hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (greenFn_nonneg z),
    inv_pow, ← div_eq_mul_inv]
  exact (hG z (mt (torusDistSq_eq_zero_iff z).mp hz)).trans
    (div_le_div_of_nonneg_left ha.le (by positivity) (sq_norm_le_torusDistSq z))

end

end Anderson4D.Prop36.Extract
