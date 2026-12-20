module

public import Anderson4D.Prop36.Extract.Budget

@[expose] public section

/-!
# Edges obtained by successive primitive contractions

The index counts all pairs inserted in the edge, including the pairs
inside its internal kernels. The spatial estimate is needed only on
internal edges of another block. The incoming edge only needs a Fourier
estimate, so serial insertions require no additional analytic estimates.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram Finset

abbrev Kernel := ℝ → T4 → ℂ

def free : Kernel := fun _ z => greenFn z

def contract {n : ℕ} (ρ : SmoothCutoff) (Γ : Block (n + 1))
    (H : Kernel) (G : ↥Γ.greenEdges → Kernel) : Kernel :=
  fun ε => insertBlock (H ε) (blockWeight Γ ρ ε (fun s => G s ε)) (pos 0) (pos (Fin.last n))

inductive Generated (ρ : SmoothCutoff) : ℕ → Kernel → Prop
  | green : Generated ρ 0 free
  | insert {n d : ℕ} (Γ : Block (n + 1)) (hp : IsPrimitive (Γ.internal 0))
      (hn : 2 ≤ n + 1) {H : Kernel} {G : ↥Γ.greenEdges → Kernel} {e : ↥Γ.greenEdges → ℕ}
      (hH : Generated ρ d H) (hG : ∀ s, Generated ρ (e s) (G s)) :
      Generated ρ (d + (n + 1) / 2 + ∑ s, e s) (contract ρ Γ H G)

def SpatialBound (d : ℕ) (H : Kernel) : Prop :=
  ∃ A : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : T4, z ≠ 0 →
    ‖H ε z‖ ≤ A * |Real.log ε| ^ d * ‖z‖⁻¹ ^ 2

/-- The analytic input for nested extractions. -/
def Physical (ρ : SmoothCutoff) : Prop :=
  ∀ {d : ℕ} {H : Kernel}, Generated ρ d H → SpatialBound d H

variable {ρ : SmoothCutoff} {d : ℕ} {H : Kernel}

theorem free_spatial : SpatialBound 0 free := by
  obtain ⟨A, ha, hG⟩ := greenFn_le
  refine ⟨A, Eventually.of_forall fun ε z hz => ?_⟩
  rw [free, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (greenFn_nonneg z),
    pow_zero, mul_one, inv_pow, ← div_eq_mul_inv]
  exact (hG z (mt (torusDistSq_eq_zero_iff z).mp hz)).trans
    (div_le_div_of_nonneg_left ha.le (by positivity) (sq_norm_le_torusDistSq z))

theorem Generated.even (h : Generated ρ d H) (ε : ℝ) (z : T4) :
    H ε (-z) = H ε z := by
  induction h generalizing z with
  | green => exact congrArg Complex.ofReal (greenFn_memE.neg_invariant z)
  | insert Γ _ _ _ _ ih ig =>
    exact insertBlock_even ih (blockWeight_even Γ ρ ε _ ig) _ _ z

theorem Generated.integrable (h : Generated ρ d H) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    Integrable (H ε) paperMeasure := by
  induction h with
  | green => exact integrable_greenFn_paper.ofReal
  | insert Γ _ _ _ _ ih ig =>
    exact insertBlock_integrable ih (blockWeight_integrable Γ ρ he he' _ ig)
      (blockWeight_translate Γ ρ ε _) _ _

theorem EdgeBound.mono {e : ℕ} (h : EdgeBound H d) (hle : d ≤ e) : EdgeBound H e := by
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_one_le_abs_log] with ε hi hl
  exact ⟨hi.1, fun k => (hi.2 k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hle) hC) (resolvent_nonneg k))⟩

theorem contract_bound {n : ℕ} (Γ : Block (n + 1)) (hp : IsPrimitive (Γ.internal 0))
    (hn : 2 ≤ n + 1) {G : ↥Γ.greenEdges → Kernel} {e : ↥Γ.greenEdges → ℕ}
    (hH : EdgeBound H (d - 1)) (hG : ∀ s, Generated ρ (e s) (G s))
    (hb : ∀ s, SpatialBound (e s) (G s)) :
    EdgeBound (contract ρ Γ H G) (d + (n + 1) / 2 + (∑ s, e s) - 1) := by
  choose A ha using hb
  apply EdgeBound.mono (hH.insert_nested Γ ρ hp hn (fun ε s => G s ε)
    (∑ s, |A s|) e _ 0 (Fin.last n)) (by omega)
  filter_upwards [eventually_all.mpr ha, self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one]
    with ε hc he he'
  refine ⟨fun s => (hG s).integrable he he', fun s => (hG s).even ε, fun s z hz => ?_⟩
  exact (hc s z hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun s => |A s|) (fun _ _ => abs_nonneg _) (mem_univ s)))
      (by positivity)) (by positivity))

theorem Generated.edge (h : Generated ρ d H) (hphys : Physical ρ) : EdgeBound H (d - 1) := by
  induction h with
  | green => exact green_edge
  | insert Γ hp hn _ hG ih _ => exact contract_bound Γ hp hn ih hG (fun s => hphys (hG s))

end

end Anderson4D.Prop36.Extract
