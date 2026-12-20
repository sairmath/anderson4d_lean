module

public import Anderson4D.Prop36.Wick.ConnectedSum

@[expose] public section

/-!
# Log bounds for sums of connected extraction terms

A grouping key can keep exactly the data shared by terms in an estimate.
Only keys actually attained by a connected diagram with an extraction
are used. The absolute value is taken after summing each fibre.

The survivor criterion accounts for the powers of the logarithm when
a bound is given in terms of a shorter admissible diagram. A single
saved log suffices, independently of the number of removed pairs.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Filter Topology Finset ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ} {ρ : SmoothCutoff}

/-- Growth by at most an integer power of the logarithm strictly below
half the number of internal Green edges. -/
def SubcriticalLogBound (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (z : ℕ) (C : ℝ), 2 * z < n ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f ε‖ ≤ C * |Real.log ε| ^ z

namespace SubcriticalLogBound

variable {n : ℕ} {f : ℝ → ℂ}

theorem tendsto_zero (h : SubcriticalLogBound n f) :
    Tendsto (fun ε => ((Real.sqrt |Real.log ε| : ℂ)⁻¹) ^ n * f ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, hz, hh⟩ := h
  exact tendsto_zero_of_log_growth hz hh

/-- A connected block reduced to a scalar consists of a single chain
with `2p` slots. -/
theorem of_single_chain {p : ℕ} (hp : 1 ≤ p) {C : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f ε‖ ≤ C * |Real.log ε| ^ (p - 1)) :
    SubcriticalLogBound (2 * p - 1) f :=
  ⟨p - 1, C, by omega, h⟩

/-- Suppose `p` pairs were removed and the resulting sum is dominated by
an admissible diagram on positive lengths, with at most `p - 1` extra
powers of the logarithm. The remaining diagram need not be connected. -/
theorem of_survivor (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i)
    (u : Fin r → Z4 × Z4) (Δ : ChainDiagram m) (ha : Δ.Admissible)
    {p : ℕ} (hp : 1 ≤ p) (hn : n = (∑ i, m i) + 2 * p - r)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖f ε‖ ≤ C * |Real.log ε| ^ (p - 1) * ‖diagramValue ρ ε m u Δ‖) :
    SubcriticalLogBound n f := by
  obtain ⟨A, _, hA⟩ := exists_norm_diagramValue_le ρ hm u Δ ha
  refine ⟨(p - 1) + zmax₂ Δ.edgeKind Δ.edgeSrc Δ.edgeTgt, C * A, ?_, ?_⟩
  · have hle : r ≤ ∑ i, m i := by
      simpa using sum_le_sum (s := univ) (fun i _ => hm i)
    have := Δ.log_exponent_le hr hm
    omega
  filter_upwards [h, self_mem_nhdsWithin,
    eventually_smallScale_le (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε he he'
  refine hε.trans ((mul_le_mul_of_nonneg_left (hA ε he he') (by positivity)).trans_eq ?_)
  rw [pow_add]
  ac_rfl

end SubcriticalLogBound

variable {ι : Type*} [DecidableEq ι]

/-- Diagrams to be summed for a fixed value of a grouping key. -/
def connectedExtractionFiber (key : ChainDiagram m → ι) (i : ι) : Finset (ChainDiagram m) :=
  (univ.filter (fun Γ : ChainDiagram m => Γ.Connected ∧ ¬ Γ.Admissible)).filter
    (fun Γ => key Γ = i)

/-- Group first, then use a separate bound on each nonempty fibre.
Taking the key constant gives a criterion for a single signed sum.
Taking the identity recovers the individual diagram criterion. -/
theorem tendsto_connectedExtractionSum_of_fiber_bounds (u : Fin r → Z4 × Z4)
    (key : ChainDiagram m → ι)
    (h : ∀ Γ : ChainDiagram m, Γ.Connected → ¬ Γ.Admissible →
      SubcriticalLogBound ((∑ j, m j) - r)
        (fun ε => ∑ Δ ∈ connectedExtractionFiber key (key Γ), diagramValue ρ ε m u Δ)) :
    Tendsto (connectedExtractionSum ρ m u) (𝓝[>] 0) (𝓝 0) := by
  let S := univ.filter (fun Γ : ChainDiagram m => Γ.Connected ∧ ¬ Γ.Admissible)
  let T := S.image key
  let F := fun i ε => ∑ Δ ∈ connectedExtractionFiber key i, scaledSpatial ρ u Δ ε
  have hf (i) (hi : i ∈ T) : Tendsto (F i) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨Γ, hΓ, rfl⟩ := mem_image.mp hi
    obtain ⟨hc, ha⟩ := (mem_filter.mp hΓ).2
    refine (h Γ hc ha).tendsto_zero.congr' (Eventually.of_forall fun ε => ?_)
    rw [mul_sum]
    rfl
  have ht := tendsto_finsetSum T hf
  rw [sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  exact sum_fiberwise_of_maps_to (s := S) (t := T) (g := key)
    (fun Γ hΓ => mem_image_of_mem key hΓ) (fun Γ => scaledSpatial ρ u Γ ε)

end

end Anderson4D.Prop36
