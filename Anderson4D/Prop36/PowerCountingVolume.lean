module

public import Anderson4D.Continuum.Basic
public import Anderson4D.Prop36.PowerCountingCombinatorics

@[expose] public section

/-!
# Multiscale power counting: the volume of a tree of balls (blueprint nodes V2–V3)

For a valid merge chain `p : Fin m → V × V` (see `Anderson4D.Prop36.PowerCountingCombinatorics`)
and radii `ρ_i ≥ 0`, the set of configurations `w : V → 𝕋⁴` with `‖w a_i - w b_i‖ ≤ ρ_i` for
all steps `i` (where `(a_i, b_i) = p i`) has volume exactly
`(2π)^{4(|V| - m)} ∏_i vol(closedBall 0 ρ_i)` (`volume_chainBallSet`), in particular
`(2π)^4 ∏_i vol(closedBall 0 ρ_i)` for chains of length `|V| - 1` (`volume_chainBallSet_last`).

The proof does not use a change of variables along a spanning tree: at step `j` the
constraints of the earlier steps are invariant under translating the block `B` of `b_j` in
the partition `P_j` (`blockShift`), while `a_j ∉ B`; averaging over this translation
(`volume_inter_shift`) integrates the new constraint out, giving the factor
`vol(closedBall 0 ρ_j) / (2π)⁴`.

We also record the add-invariance instances of `volume` on `T4` and `V → T4`, the total masses,
and `volume_closedBall_T4`: `vol(closedBall x ρ) = min(2π, 2ρ)⁴`.
-/

namespace Anderson4D.Prop36

open MeasureTheory Metric Finset

noncomputable section

instance : (volume : Measure T4).IsAddLeftInvariant := by
  rw [volume_pi]; infer_instance

instance : (volume : Measure T4).IsAddRightInvariant := by
  rw [volume_pi]; infer_instance

instance {V : Type*} [Fintype V] : (volume : Measure (V → T4)).IsAddRightInvariant := by
  rw [volume_pi]; infer_instance

instance {V : Type*} [Fintype V] : BorelSpace (V → T4) := Pi.borelSpace

theorem volume_univ_T4 : volume (Set.univ : Set T4) = ENNReal.ofReal (2 * Real.pi) ^ 4 := by
  rw [volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ]

theorem volume_univ_T4_ne_zero : volume (Set.univ : Set T4) ≠ 0 := by
  rw [volume_univ_T4]
  exact pow_ne_zero _ (by simp [Real.pi_pos])

theorem volume_univ_T4_ne_top : volume (Set.univ : Set T4) ≠ ⊤ := by
  rw [volume_univ_T4]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem volume_univ_pi (V : Type*) [Fintype V] :
    volume (Set.univ : Set (V → T4)) = volume (Set.univ : Set T4) ^ Fintype.card V := by
  rw [volume_pi, Measure.pi_univ, Finset.prod_const, Finset.card_univ]

theorem volume_closedBall_T4 (x : T4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall x ρ) = ENNReal.ofReal (min (2 * Real.pi) (2 * ρ)) ^ 4 := by
  rw [volume_pi, Measure.pi_closedBall _ _ hρ]
  simp [AddCircle.volume_closedBall]

theorem volume_closedBall_T4_le (x : T4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall x ρ) ≤ ENNReal.ofReal ((2 * ρ) ^ 4) := by
  rw [volume_closedBall_T4 x hρ, ENNReal.ofReal_pow (by positivity)]
  gcongr
  exact min_le_right _ _

/-- The norm of an element of `T4` is at most `π`. -/
theorem norm_T4_le_pi (x : T4) : ‖x‖ ≤ Real.pi := by
  refine (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => ?_
  refine (AddCircle.norm_le_half_period (2 * Real.pi) (by positivity)).trans ?_
  rw [abs_of_pos (by positivity)]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Translation of the block `B` by `t`. -/
def blockShift (B : Finset V) (t : T4) : V → T4 := fun v => if v ∈ B then t else 0

omit [Fintype V] in
theorem continuous_blockShift (B : Finset V) : Continuous (blockShift B) :=
  continuous_pi fun v => by unfold blockShift; split_ifs <;> fun_prop

omit [Fintype V] in
theorem blockShift_sub (w : V → T4) (B : Finset V) (t : T4) {a b : V} (h : a ∈ B ↔ b ∈ B) :
    (w + blockShift B t) a - (w + blockShift B t) b = w a - w b := by
  simp only [Pi.add_apply, blockShift]
  by_cases ha : a ∈ B
  · rw [ite_eq_left ha, ite_eq_left (h.mp ha)]; abel
  · rw [ite_eq_right ha, ite_eq_right (fun hb => ha (h.mpr hb))]; simp

/-- **Averaging over a block translation.**  If `S` is invariant under translating the
block `B`, `a ∉ B` and `b ∈ B`, then the constraint `‖w a - w b‖ ≤ ρ` cuts the volume of `S`
by the factor `vol(closedBall 0 ρ) / vol(T4)`. -/
theorem volume_inter_shift {S : Set (V → T4)} (hS : MeasurableSet S) (B : Finset V)
    (hinv : ∀ w t, w + blockShift B t ∈ S ↔ w ∈ S) {a b : V} (ha : a ∉ B) (hb : b ∈ B)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Set.univ : Set T4) * volume (S ∩ {w | ‖w a - w b‖ ≤ ρ}) =
      volume (closedBall (0 : T4) ρ) * volume S := by
  set T : Set (V → T4) := {w | ‖w a - w b‖ ≤ ρ} with hT
  have hTm : MeasurableSet T := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hsh := continuous_blockShift (V := V) B
  have h1 : ∀ t : T4, volume (S ∩ T) =
      ∫⁻ w, S.indicator (1 : (V → T4) → ENNReal) w *
        T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t) := by
    intro t
    rw [← lintegral_indicator_one (hS.inter hTm), ← lintegral_add_right_eq_self _ (blockShift B t)]
    refine lintegral_congr fun w => ?_
    by_cases hw1 : w ∈ S <;> by_cases hw2 : w + blockShift B t ∈ T <;>
      simp [hw1, hw2, hinv]
  have h2 : ∀ w : V → T4, ∫⁻ t : T4, T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t) =
      volume (closedBall (0 : T4) ρ) := by
    intro w
    have : (fun t => T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t)) =
        (closedBall (w a - w b) ρ).indicator 1 := by
      funext t
      have hnorm : ‖(w + blockShift B t) a - (w + blockShift B t) b‖ = dist t (w a - w b) := by
        simp only [Pi.add_apply, blockShift, ite_eq_right ha, ite_eq_left hb, add_zero,
          dist_eq_norm]
        rw [← norm_neg]
        congr 1
        abel
      have hiff : w + blockShift B t ∈ T ↔ t ∈ closedBall (w a - w b) ρ := by
        rw [Metric.mem_closedBall, ← hnorm]
        rfl
      by_cases h : t ∈ closedBall (w a - w b) ρ
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
        rfl
      · rw [Set.indicator_of_notMem (fun h' => h (hiff.mp h')), Set.indicator_of_notMem h]
    rw [this, lintegral_indicator_one measurableSet_closedBall, volume_closedBall_T4 _ hρ,
      volume_closedBall_T4 _ hρ]
  have hmeas : Measurable (Function.uncurry fun (t : T4) (w : V → T4) =>
      S.indicator (1 : (V → T4) → ENNReal) w *
        T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t)) := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_one.indicator hS).comp measurable_snd
    · exact (measurable_one.indicator hTm).comp
        (continuous_snd.add (hsh.comp continuous_fst)).measurable
  have hmeas_t : ∀ w : V → T4,
      Measurable fun t : T4 => T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t) :=
    fun w => (measurable_one.indicator hTm).comp (continuous_const.add hsh).measurable
  calc volume (Set.univ : Set T4) * volume (S ∩ T)
      = ∫⁻ _ : T4, volume (S ∩ T) := by rw [lintegral_const, mul_comm]
    _ = ∫⁻ t : T4, ∫⁻ w, S.indicator (1 : (V → T4) → ENNReal) w *
          T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t) :=
        lintegral_congr fun t => h1 t
    _ = ∫⁻ w, ∫⁻ t : T4, S.indicator (1 : (V → T4) → ENNReal) w *
          T.indicator (1 : (V → T4) → ENNReal) (w + blockShift B t) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ w, S.indicator (1 : (V → T4) → ENNReal) w * volume (closedBall (0 : T4) ρ) := by
        refine lintegral_congr fun w => ?_
        rw [lintegral_const_mul _ (hmeas_t w), h2]
    _ = volume (closedBall (0 : T4) ρ) * volume S := by
        rw [lintegral_mul_const _ (measurable_one.indicator hS), lintegral_indicator_one hS,
          mul_comm]

/-- The configurations satisfying the first `j` ball constraints of the chain `p`. -/
def chainBallSet {m : ℕ} (p : Fin m → V × V) (ρ : Fin m → ℝ) (j : ℕ) : Set (V → T4) :=
  {w | ∀ i : Fin m, (i : ℕ) < j → ‖w (p i).1 - w (p i).2‖ ≤ ρ i}

variable {m : ℕ} {p : Fin m → V × V} {ρ : Fin m → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem isClosed_chainBallSet (j : ℕ) : IsClosed (chainBallSet p ρ j) := by
  unfold chainBallSet
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

omit [DecidableEq V] in
theorem measurableSet_chainBallSet (j : ℕ) : MeasurableSet (chainBallSet p ρ j) :=
  (isClosed_chainBallSet j).measurableSet

omit [Fintype V] in
/-- The earlier constraints are invariant under translating a block of `P_j`. -/
theorem chainBallSet_shift_iff (j : ℕ) (x : V) (w : V → T4) (t : T4) :
    w + blockShift (chainCl p j x) t ∈ chainBallSet p ρ j ↔ w ∈ chainBallSet p ρ j := by
  simp only [chainBallSet, Set.mem_ofPred_eq]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have hc := isBlockFn_chainCl p j
  have hsame : chainCl p j (p i).2 = chainCl p j (p i).1 :=
    hc.eq_of_mem (mem_chainCl_of_lt p hi)
  rw [blockShift_sub]
  rw [hc.mem_iff, hc.mem_iff, hsame]

/-- **Volume of a chain of balls**: `(2π)^{4j} vol(first j constraints) =
(2π)^{4|V|} ∏_{i < j} vol(closedBall 0 ρ_i)`. -/
theorem volume_chainBallSet (hp : ChainValid p) (hρ : ∀ i, 0 ≤ ρ i) :
    ∀ j, j ≤ m → volume (Set.univ : Set T4) ^ j * volume (chainBallSet p ρ j) =
      volume (Set.univ : Set T4) ^ Fintype.card V *
        ∏ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < j), volume (closedBall (0 : T4) (ρ i))
  | 0, _ => by
      have : chainBallSet p ρ 0 = Set.univ := by
        ext w; simp [chainBallSet]
      simp [this, volume_univ_pi]
  | j + 1, hj => by
      have ih := volume_chainBallSet hp hρ j (by omega)
      set i₀ : Fin m := ⟨j, by omega⟩ with hi₀
      have hset : chainBallSet p ρ (j + 1) =
          chainBallSet p ρ j ∩ {w | ‖w (p i₀).1 - w (p i₀).2‖ ≤ ρ i₀} := by
        ext w
        simp only [chainBallSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun i hi => h i (by omega), h i₀ (by simp [i₀])⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact h1 i hi
          · have : i = i₀ := Fin.ext hi
            subst this
            exact h2
      have hfilter : univ.filter (fun i : Fin m => (i : ℕ) < j + 1) =
          insert i₀ (univ.filter (fun i : Fin m => (i : ℕ) < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀,
          Fin.ext_iff]
        omega
      have hnotin : i₀ ∉ univ.filter (fun i : Fin m => (i : ℕ) < j) := by simp [i₀]
      have hab : (p i₀).1 ∉ chainCl p j (p i₀).2 := hp.not_mem_symm i₀
      have hb : (p i₀).2 ∈ chainCl p j (p i₀).2 := (isBlockFn_chainCl p j).mem_self _
      have key := volume_inter_shift (measurableSet_chainBallSet (ρ := ρ) j)
        (chainCl p j (p i₀).2) (chainBallSet_shift_iff (ρ := ρ) j (p i₀).2) hab hb (hρ i₀)
      rw [hset, hfilter, Finset.prod_insert hnotin]
      calc volume (Set.univ : Set T4) ^ (j + 1) *
            volume (chainBallSet p ρ j ∩ {w | ‖w (p i₀).1 - w (p i₀).2‖ ≤ ρ i₀})
          = volume (Set.univ : Set T4) ^ j * (volume (Set.univ : Set T4) *
            volume (chainBallSet p ρ j ∩ {w | ‖w (p i₀).1 - w (p i₀).2‖ ≤ ρ i₀})) := by ring
        _ = volume (Set.univ : Set T4) ^ j *
            (volume (closedBall (0 : T4) (ρ i₀)) * volume (chainBallSet p ρ j)) := by rw [key]
        _ = volume (closedBall (0 : T4) (ρ i₀)) *
            (volume (Set.univ : Set T4) ^ j * volume (chainBallSet p ρ j)) := by ring
        _ = _ := by rw [ih]; ring

/-- **Volume of a chain of balls** for a merge chain of length `|V| - 1`:
`vol{w : ‖w a_i - w b_i‖ ≤ ρ_i ∀ i} = (2π)⁴ ∏_i vol(closedBall 0 ρ_i)`. -/
theorem volume_chainBallSet_last (hp : ChainValid p) (hρ : ∀ i, 0 ≤ ρ i)
    (hm : m + 1 = Fintype.card V) :
    volume (chainBallSet p ρ m) =
      volume (Set.univ : Set T4) * ∏ i, volume (closedBall (0 : T4) (ρ i)) := by
  have h := volume_chainBallSet hp hρ m le_rfl
  have hfilter : univ.filter (fun i : Fin m => (i : ℕ) < m) = univ := by
    ext i; simp
  rw [hfilter, ← hm, pow_succ, mul_assoc] at h
  exact (ENNReal.mul_right_inj (pow_ne_zero _ volume_univ_T4_ne_zero)
    (ENNReal.pow_ne_top volume_univ_T4_ne_top)).mp h

end

end Anderson4D.Prop36
