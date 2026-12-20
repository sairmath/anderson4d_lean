module

public import Anderson4D.Prop36.PowerCountingVolume

@[expose] public section

/-!
# Multiscale power counting for logarithmically divergent integrals (blueprint nodes V2–V3)

Let `(V, E, src, tgt)` be a finite loopless multigraph with no quadratic subdivergence:
`2 e(S) ≤ 4 (|S| - 1)` for every vertex set `S` with `|S| ≥ 2`.  Then (Weinberg-type bound)
```
∫_{(𝕋⁴)^V} ∏_e (‖w (src e) - w (tgt e)‖ + ε)⁻² dw ≤ C · log(1/ε)^{zmax}      (0 < ε ≤ 1/2),
```
where `zmax` is the maximal number of steps with all blocks of deficit zero along a merge
chain (`Anderson4D.Prop36.zmax`).

## Proof

1. *Single linkage.*  For every configuration `w`, single linkage with the distances
   `‖w u - w v‖` (`slChain (configDist w)`, see `PowerCountingCombinatorics`) yields a valid
   merge chain with nondecreasing radii `r_i`; vertices in different blocks of `P_i` are at
   distance `≥ r_i`.
2. *Dyadic labels.*  `dyLabel N r` is the largest `k ≤ N` with `r ≤ scale k = π 2^{-k}`;
   radii below `scale N ≤ 2ε` are lumped into the label `N`.  The labels of the radii form an
   antitone sequence (`slLabels_mem`).
3. *Compatible sets.*  `compatSet N p n` is the (measurable) set of configurations compatible
   with the merge chain `p` and the labels `n`; it contains the configurations whose
   single-linkage history is `(p, n)` (`mem_compatSet_slChain`), so these sets cover the
   configuration space.
4. *Per-data bound* (`setLIntegral_compatSet_le`, `setIntegral_compatSet_le`): on
   `compatSet N p n` every edge first joined at step `i` has length `+ ε ≥ scale (n_i + 1)`,
   and the volume of `compatSet N p n` is at most `(2π)⁴ ∏_i (2 scale n_i)⁴`
   (`PowerCountingVolume`).  By Abel summation this gives
   `∫_{compatSet N p n} ∏_e (‖·‖ + ε)⁻² ≤ pcConst · ∏_k 2^{-(n_k - n_{k+1}) D_k}` with
   `D_k = ∑_{B ∈ P_{k+1}} deficit B ≥ 0`.
5. *Label sum* (`sum_labels_geom_le`) and the bound `N + 1 ≤ (4 / log 2) log(1/ε)`.

## Main results

* `exists_integral_prod_le_log_pow`: the power-counting bound;
* `exists_abs_integral_prod_kernel_le`: the same bound for `|∫ ∏_e K_e(w (src e) - w (tgt e)) Φ(w)|`
  with `|K_e x| ≤ (‖x‖ + ε)⁻²` and `|Φ| ≤ 1` (no measurability needed);
* `setLIntegral_compatSet_le`, `setIntegral_compatSet_le`: the per-data bound;
* `setIntegral_slHistorySet_le`: the per-data bound over the configurations whose
  single-linkage history and labels are given (`slHistorySet`);
* `mem_compatSet_slChain`, `mem_slHistorySet`, `slLabels_mem`, `slRadius_joinStep_le`: the
  single-linkage history of a configuration.
-/

namespace Anderson4D.Prop36

open MeasureTheory Metric Finset

noncomputable section

/-! ### Dyadic scales -/

/-- The dyadic scales `π 2^{-k}` (`π` bounds the norm on `T4`). -/
def scale (k : ℕ) : ℝ := Real.pi * (1 / 2) ^ k

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_succ (k : ℕ) : scale (k + 1) = scale k / 2 := by
  unfold scale; rw [pow_succ]; ring

theorem scale_anti {k l : ℕ} (h : k ≤ l) : scale l ≤ scale k := by
  unfold scale
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    Real.pi_pos.le

theorem inv_scale_succ_sq (k : ℕ) :
    (scale (k + 1))⁻¹ ^ 2 = (2 / Real.pi) ^ 2 * 2 ^ (2 * k) := by
  unfold scale
  have hπ := Real.pi_pos.ne'
  have h2 : (1 / 2 : ℝ) ^ (k + 1) = 1 / (2 * 2 ^ k) := by rw [one_div_pow, pow_succ' (2 : ℝ) k]
  have h3 : (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2, h3]
  field_simp

theorem two_mul_scale_pow (k : ℕ) :
    (2 * scale k) ^ 4 = (2 * Real.pi) ^ 4 * (1 / 2) ^ (4 * k) := by
  unfold scale; rw [pow_mul']; ring

/-- The constant of the per-data bound: `(2π)⁴ (2π)^{4m} (2/π)^{2|E|}`. -/
def pcConst (m e : ℕ) : ℝ := (2 * Real.pi) ^ 4 * (2 * Real.pi) ^ (4 * m) * (2 / Real.pi) ^ (2 * e)

theorem pcConst_pos (m e : ℕ) : 0 < pcConst m e := by unfold pcConst; positivity

/-- A label cutoff `N` adapted to `ε`: `scale N ≤ 2ε` and `N + 1 ≤ (4 / log 2) log(1/ε)`. -/
theorem exists_label_cutoff {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ N : ℕ, scale N ≤ 2 * ε ∧ (N : ℝ) + 1 ≤ 4 / Real.log 2 * Real.log (1 / ε) := by
  classical
  have hex : ∃ N : ℕ, 1 / ε ≤ 2 ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨N, hN.le⟩
  set N₀ := Nat.find hex with hN₀
  have h1 : 1 / ε ≤ 2 ^ N₀ := Nat.find_spec hex
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hge : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hlogε : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log two_pos hge
  have h2 : (N₀ : ℝ) * Real.log 2 ≤ Real.log (1 / ε) + Real.log 2 := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hlt : ¬ (1 / ε ≤ 2 ^ (N₀ - 1)) := Nat.find_min hex (by omega)
      rw [not_le] at hlt
      have := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at this
      have hcast : ((N₀ - 1 : ℕ) : ℝ) = N₀ - 1 := by rw [Nat.cast_sub hpos]; simp
      rw [hcast] at this
      nlinarith
  refine ⟨N₀ + 1, ?_, ?_⟩
  · have h3 : (1 / 2 : ℝ) ^ N₀ ≤ ε := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h1
      linarith
    unfold scale
    rw [pow_succ]
    have := Real.pi_le_four
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ N₀ := by positivity
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    push_cast
    nlinarith

/-! ### The integrand -/

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E] (src tgt : E → V)

/-- The integrand `∏_e (‖w (src e) - w (tgt e)‖ + ε)⁻²`. -/
def pcIntegrand (ε : ℝ) (w : V → T4) : ℝ := ∏ e, (‖w (src e) - w (tgt e)‖ + ε)⁻¹ ^ 2

omit [Fintype V] [DecidableEq V] in
theorem pcIntegrand_nonneg (ε : ℝ) (w : V → T4) : 0 ≤ pcIntegrand src tgt ε w :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem continuous_pcIntegrand {ε : ℝ} (hε : 0 < ε) : Continuous (pcIntegrand src tgt ε) := by
  unfold pcIntegrand
  refine continuous_finsetProd _ fun e _ => ?_
  refine Continuous.pow (Continuous.inv₀ ?_ fun w => ?_) 2
  · fun_prop
  · exact (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'

omit [Fintype V] [DecidableEq V] in
theorem pcIntegrand_le {ε : ℝ} (hε : 0 < ε) (w : V → T4) :
    pcIntegrand src tgt ε w ≤ (ε⁻¹ ^ 2) ^ Fintype.card E := by
  unfold pcIntegrand
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun e _ => sq_nonneg _) fun e _ => ?_
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hε (le_add_of_nonneg_left (norm_nonneg _))) 2

omit [DecidableEq V] in
/-- The integrand is integrable (it is continuous and bounded by `ε^{-2|E|}`). -/
theorem integrable_pcIntegrand {ε : ℝ} (hε : 0 < ε) :
    Integrable (pcIntegrand src tgt ε) :=
  Integrable.of_bound (continuous_pcIntegrand src tgt hε).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (pcIntegrand_nonneg src tgt ε w)]
      exact pcIntegrand_le src tgt hε w)

/-! ### Compatible sets and the per-data bound -/

variable {m : ℕ}

/-- The configurations compatible with the merge chain `p` and the labels `n` (lumping at
`N`): at each step `i`, with `r_i = ‖w (p i).1 - w (p i).2‖`,
* pairs in different blocks of `P_i` are at distance `≥ r_i`,
* `r_i ≤ scale (n i)`, and `scale (n i + 1) < r_i` unless `n i = N` (lumped label). -/
def compatSet (N : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) : Set (V → T4) :=
  {w | ∀ i : Fin m,
    (∀ u v, v ∉ chainCl p i u → ‖w (p i).1 - w (p i).2‖ ≤ ‖w u - w v‖) ∧
    ‖w (p i).1 - w (p i).2‖ ≤ scale (n i) ∧
    (n i < N → scale (n i + 1) < ‖w (p i).1 - w (p i).2‖)}

omit [Fintype E] in
theorem measurableSet_compatSet (N : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) :
    MeasurableSet (compatSet N p n) := by
  have hf : ∀ a b : V, Measurable fun w : V → T4 => ‖w a - w b‖ := fun a b =>
    (by fun_prop : Continuous fun w : V → T4 => ‖w a - w b‖).measurable
  refine measurableSet_setOfPred.mpr (Measurable.forall fun i => ?_)
  refine Measurable.and ?_ (Measurable.and ?_ ?_)
  · refine Measurable.forall fun u => Measurable.forall fun v => Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.mp (measurableSet_le (hf _ _) (hf _ _))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf _ _) measurable_const)
  · exact Measurable.imp measurable_const
      (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hf _ _)))

omit [Fintype V] [Fintype E] in
theorem compatSet_subset_chainBallSet (N : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) :
    compatSet N p n ⊆ chainBallSet p (fun i => scale (n i)) m :=
  fun _ hw i _ => (hw i).2.1

variable {src tgt}

omit [Fintype V] in
/-- On `compatSet N p n` the integrand is at most `∏_e scale(n_{joinStep e} + 1)⁻²`. -/
theorem pcIntegrand_le_of_mem_compatSet [Fintype V] (hne : ∀ e, src e ≠ tgt e)
    {p : Fin m → V × V} (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : scale N ≤ 2 * ε) {n : Fin m → ℕ} {w : V → T4} (hw : w ∈ compatSet N p n) :
    pcIntegrand src tgt ε w ≤ ∏ e, (scale (lab n (joinStep src tgt p e) + 1))⁻¹ ^ 2 := by
  unfold pcIntegrand
  refine Finset.prod_le_prod₀ (fun e _ => sq_nonneg _) fun e _ => ?_
  have hk := joinStep_lt hp hm hne e
  set i : Fin m := ⟨joinStep src tgt p e, hk⟩ with hi
  have hlab : lab n (joinStep src tgt p e) = n i := lab_coe n i
  obtain ⟨h1, -, h3⟩ := hw i
  have hedge : ‖w (p i).1 - w (p i).2‖ ≤ ‖w (src e) - w (tgt e)‖ :=
    h1 _ _ (not_mem_chainCl_joinStep hp hm hne e)
  have hnorm := norm_nonneg (w (src e) - w (tgt e))
  have key : scale (n i + 1) ≤ ‖w (src e) - w (tgt e)‖ + ε := by
    by_cases hNi : n i < N
    · linarith [h3 hNi]
    · have : scale (n i + 1) ≤ scale (N + 1) := scale_anti (by omega)
      rw [scale_succ N] at this
      linarith
  rw [hlab]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (scale_pos _) key) 2

omit [Fintype E] in
theorem volume_compatSet_le {p : Fin m → V × V} (hp : ChainValid p)
    (hm : m + 1 = Fintype.card V) (N : ℕ) (n : Fin m → ℕ) :
    volume (compatSet N p n) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ 4 * ∏ i, (2 * scale (n i)) ^ 4) := by
  calc volume (compatSet N p n)
      ≤ volume (chainBallSet p (fun i => scale (n i)) m) :=
        measure_mono (compatSet_subset_chainBallSet N p n)
    _ = volume (Set.univ : Set T4) * ∏ i, volume (closedBall (0 : T4) (scale (n i))) :=
        volume_chainBallSet_last hp (fun i => (scale_pos _).le) hm
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ 4) * ∏ i, ENNReal.ofReal ((2 * scale (n i)) ^ 4) := by
        rw [volume_univ_T4, ← ENNReal.ofReal_pow (by positivity)]
        gcongr with i
        exact volume_closedBall_T4_le _ (scale_pos _).le
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The exponent bookkeeping (Abel summation): the integrand bound times the volume bound
equals `pcConst · ∏_k 2^{-(n_k - n_{k+1}) D_k}`. -/
theorem compat_bound_eq (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1))
    {p : Fin m → V × V} (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {n : Fin m → ℕ}
    (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) :
    (∏ e, (scale (lab n (joinStep src tgt p e) + 1))⁻¹ ^ 2) *
        ((2 * Real.pi) ^ 4 * ∏ i, (2 * scale (n i)) ^ 4) =
      pcConst m (Fintype.card E) *
        ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat) := by
  set A := ∑ e, lab n (joinStep src tgt p e) with hA
  set S := ∑ k ∈ range m, lab n k with hS
  set G := ∑ k ∈ range m, gap n k * (chainDeficit src tgt p k).toNat with hG
  have hkey : 4 * S = 2 * A + G := by
    rw [hS, hA, hG, sum_lab_range hn, sum_lab_comp hn univ (joinStep src tgt p), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    have h1 := chainDeficit_eq src tgt hp hm hk'
    have h2 := chainDeficit_nonneg src tgt (p := p) hne hdef k
    have h3 : (chainDeficit src tgt p k).toNat + 2 * #{e | joinStep src tgt p e ≤ k} =
        4 * (k + 1) := by omega
    calc 4 * (gap n k * (k + 1)) = gap n k * (4 * (k + 1)) := by ring
      _ = gap n k * ((chainDeficit src tgt p k).toNat +
            2 * #{e | joinStep src tgt p e ≤ k}) := by rw [h3]
      _ = _ := by ring
  have hE : ∏ e, (scale (lab n (joinStep src tgt p e) + 1))⁻¹ ^ 2 =
      (2 / Real.pi) ^ (2 * Fintype.card E) * 2 ^ (2 * A) := by
    simp_rw [inv_scale_succ_sq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm 2,
      Finset.prod_pow_eq_pow_sum, hA, Finset.mul_sum]
  have hsum : ∑ i : Fin m, n i = S := by
    rw [hS, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (lab_coe n i).symm
  have hV : ∏ i : Fin m, (2 * scale (n i)) ^ 4 = (2 * Real.pi) ^ (4 * m) * (1 / 2) ^ (4 * S) := by
    simp_rw [two_mul_scale_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum]
  have hD : ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat) =
      (1 / 2) ^ G := by rw [hG, Finset.prod_pow_eq_pow_sum]
  rw [hE, hV, hD, hkey, pow_add]
  unfold pcConst
  have hx : (2 : ℝ) ^ (2 * A) * (1 / 2) ^ (2 * A) = 1 := by rw [← mul_pow]; norm_num
  generalize (2 : ℝ) ^ (2 * A) = X at hx ⊢
  generalize (1 / 2 : ℝ) ^ (2 * A) = Y at hx ⊢
  linear_combination ((2 / Real.pi) ^ (2 * Fintype.card E) * (2 * Real.pi) ^ 4 *
    (2 * Real.pi) ^ (4 * m) * (1 / 2) ^ G) * hx

/-- **Per-data bound** (lintegral form).  For a valid merge chain `p` of length `|V| - 1` and
antitone labels `n` (lumped at `N` with `scale N ≤ 2ε`),
`∫_{compatSet N p n} ∏_e (‖·‖ + ε)⁻² ≤ pcConst · ∏_k 2^{-(n_k - n_{k+1}) D_k}` where
`D_k = chainDeficit p k = ∑_{B ∈ P_{k+1}} deficit B ≥ 0`. -/
theorem setLIntegral_compatSet_le (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1))
    {p : Fin m → V × V} (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : scale N ≤ 2 * ε) {n : Fin m → ℕ} (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) :
    ∫⁻ w in compatSet N p n, ENNReal.ofReal (pcIntegrand src tgt ε w) ≤
      ENNReal.ofReal (pcConst m (Fintype.card E) *
        ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat)) := by
  set Bnd := ∏ e, (scale (lab n (joinStep src tgt p e) + 1))⁻¹ ^ 2 with hBnd
  have hBnd0 : 0 ≤ Bnd := Finset.prod_nonneg fun _ _ => sq_nonneg _
  calc ∫⁻ w in compatSet N p n, ENNReal.ofReal (pcIntegrand src tgt ε w)
      ≤ ∫⁻ _ in compatSet N p n, ENNReal.ofReal Bnd :=
        setLIntegral_mono' (measurableSet_compatSet N p n) fun w hw =>
          ENNReal.ofReal_le_ofReal (pcIntegrand_le_of_mem_compatSet hne hp hm hε hN hw)
    _ = ENNReal.ofReal Bnd * volume (compatSet N p n) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal Bnd *
          ENNReal.ofReal ((2 * Real.pi) ^ 4 * ∏ i, (2 * scale (n i)) ^ 4) := by
        gcongr
        exact volume_compatSet_le hp hm N n
    _ = ENNReal.ofReal (Bnd * ((2 * Real.pi) ^ 4 * ∏ i, (2 * scale (n i)) ^ 4)) :=
        (ENNReal.ofReal_mul hBnd0).symm
    _ = _ := by rw [hBnd, compat_bound_eq hne hdef hp hm hn]

/-- **Per-data bound** (Bochner form). -/
theorem setIntegral_compatSet_le (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1))
    {p : Fin m → V × V} (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : scale N ≤ 2 * ε) {n : Fin m → ℕ} (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) :
    ∫ w in compatSet N p n, ∏ e, (‖w (src e) - w (tgt e)‖ + ε)⁻¹ ^ 2 ≤
      pcConst m (Fintype.card E) *
        ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat) := by
  change ∫ w in compatSet N p n, pcIntegrand src tgt ε w ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w => pcIntegrand_nonneg src tgt ε w)
    (continuous_pcIntegrand src tgt hε).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (pcConst_pos _ _).le (Finset.prod_nonneg fun _ _ => by positivity))
    (setLIntegral_compatSet_le hne hdef hp hm hε hN hn)

/-! ### The single-linkage history of a configuration -/

section SingleLinkage

variable [Nonempty V]

/-- The distance function of a configuration. -/
def configDist (w : V → T4) : V → V → ℝ := fun u v => ‖w u - w v‖

/-- The dyadic label of a radius `r ≤ π`: the largest `k ≤ N` with `r ≤ scale k`. -/
def dyLabel (N : ℕ) (r : ℝ) : ℕ := Nat.findGreatest (fun k => r ≤ scale k) N

/-- The labels of the single-linkage radii of `w`. -/
def slLabels (N : ℕ) (w : V → T4) : Fin (Fintype.card V - 1) → ℕ :=
  fun i => dyLabel N (slRadius (configDist w) i)

omit [Fintype E] in
/-- The single-linkage labels are antitone and bounded by `N`. -/
theorem slLabels_mem (N : ℕ) (w : V → T4) : slLabels N w ∈ labels (Fintype.card V - 1) N := by
  rw [mem_labels]
  refine ⟨fun i => Nat.findGreatest_le N, fun i j hij => ?_⟩
  exact Nat.findGreatest_mono_left
    (fun k hk => (slRadius_mono (configDist w) hij j.isLt).trans hk) N

omit [Fintype E] in
/-- Every configuration lies in the compatible set of its own single-linkage history. -/
theorem mem_compatSet_slChain (N : ℕ) (w : V → T4) :
    w ∈ compatSet N (slChain (configDist w)) (slLabels N w) := by
  intro i
  refine ⟨fun u v huv => slRadius_le (configDist w) i huv, ?_, fun hlt => ?_⟩
  · exact Nat.findGreatest_spec (P := fun k => slRadius (configDist w) i ≤ scale k)
      (Nat.zero_le N) (by rw [scale, pow_zero, mul_one]; exact norm_T4_le_pi _)
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest
      (P := fun k => slRadius (configDist w) i ≤ scale k) (n := N) (Nat.lt_succ_self _) hlt)

/-- The configurations whose single-linkage history (with labels lumped at `N`) is `(p, n)`. -/
def slHistorySet (N : ℕ) (p : Fin (Fintype.card V - 1) → V × V)
    (n : Fin (Fintype.card V - 1) → ℕ) : Set (V → T4) :=
  {w | slChain (configDist w) = p ∧ slLabels N w = n}

/-- The history sets cover the configuration space. -/
theorem mem_slHistorySet (N : ℕ) (w : V → T4) :
    w ∈ slHistorySet N (slChain (configDist w)) (slLabels N w) := ⟨rfl, rfl⟩

omit [Fintype E] in
theorem slHistorySet_subset_compatSet (N : ℕ) (p : Fin (Fintype.card V - 1) → V × V)
    (n : Fin (Fintype.card V - 1) → ℕ) : slHistorySet N p n ⊆ compatSet N p n := by
  rintro w ⟨rfl, rfl⟩
  exact mem_compatSet_slChain N w

/-- **Per-data bound** over the configurations with a given single-linkage history `p` and
given labels `n` (lumped at `N`, `scale N ≤ 2ε`):
`∫_{history = (p, n)} ∏_e (‖·‖ + ε)⁻² ≤ pcConst · ∏_k 2^{-(n_k - n_{k+1}) D_k}`. -/
theorem setIntegral_slHistorySet_le (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1)) {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : scale N ≤ 2 * ε) (p : Fin (Fintype.card V - 1) → V × V)
    (n : Fin (Fintype.card V - 1) → ℕ) :
    ∫ w in slHistorySet N p n, ∏ e, (‖w (src e) - w (tgt e)‖ + ε)⁻¹ ^ 2 ≤
      pcConst (Fintype.card V - 1) (Fintype.card E) *
        ∏ k ∈ range (Fintype.card V - 1),
          (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat) := by
  rcases (slHistorySet N p n).eq_empty_or_nonempty with h | ⟨w₀, hp, hn⟩
  · rw [h, setIntegral_empty]
    exact mul_nonneg (pcConst_pos _ _).le (Finset.prod_nonneg fun _ _ => by positivity)
  · have hpv : ChainValid p := hp ▸ slChain_valid _
    have hnm : ∀ i j : Fin (Fintype.card V - 1), i ≤ j → n j ≤ n i :=
      hn ▸ (mem_labels.mp (slLabels_mem N w₀)).2
    refine le_trans ?_ (setIntegral_compatSet_le hne hdef hpv card_sub_one_add_one hε hN hnm)
    refine setIntegral_mono_set ?_ ?_
      (Filter.Eventually.of_forall fun w hw => slHistorySet_subset_compatSet N p n hw)
    · exact (integrable_pcIntegrand src tgt hε).integrableOn
    · exact Filter.Eventually.of_forall fun w => pcIntegrand_nonneg src tgt ε w

omit [Fintype E] in
/-- An edge first joined at step `i` of the single-linkage history has length `≥ r_i`. -/
theorem slRadius_joinStep_le (hne : ∀ e, src e ≠ tgt e) (w : V → T4) (e : E) :
    slRadius (configDist w) (joinStep src tgt (slChain (configDist w)) e) ≤
      ‖w (src e) - w (tgt e)‖ :=
  slRadius_le (configDist w)
    ⟨_, joinStep_lt (slChain_valid _) card_sub_one_add_one hne e⟩
    (not_mem_chainCl_joinStep (slChain_valid _) card_sub_one_add_one hne e)

end SingleLinkage

/-! ### The main theorem -/

variable (src tgt)

/-- **Multiscale power counting** (Weinberg-type bound for logarithmically divergent
integrals on `(𝕋⁴)^V`). -/
theorem exists_integral_prod_le_log_pow (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ S.card → 2 * edgesIn src tgt S ≤ 4 * (S.card - 1)) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∫ w : V → T4, ∏ e, (‖w (src e) - w (tgt e)‖ + ε)⁻¹ ^ 2 ≤
        C * (Real.log (1 / ε)) ^ zmax src tgt := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨1, fun ε _ _ => ?_⟩
    have hE : IsEmpty E := ⟨fun e => hV.false (src e)⟩
    have hz : zmax src tgt = 0 := by
      have := zmax_le src tgt
      rw [Fintype.card_eq_zero] at this
      omega
    rw [hz, pow_zero, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, volume_univ_pi,
      Fintype.card_eq_zero, pow_zero, ENNReal.toReal_one]
  set m := Fintype.card V - 1 with hm_def
  have hm : m + 1 = Fintype.card V := card_sub_one_add_one
  set VC := (univ : Finset (Fin m → V × V)).filter ChainValid with hVC
  set C₀ := pcConst m (Fintype.card E) with hC₀
  refine ⟨VC.card * C₀ * 2 ^ m * (4 / Real.log 2) ^ zmax src tgt, fun ε hε hε2 => ?_⟩
  obtain ⟨N, hN, hNlog⟩ := exists_label_cutoff hε hε2
  have hlog : 0 ≤ Real.log (1 / ε) := by
    have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    exact Real.log_nonneg this
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set f : (V → T4) → ENNReal := fun w => ENNReal.ofReal (pcIntegrand src tgt ε w) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (continuous_pcIntegrand src tgt hε).measurable
  -- covering by the compatible sets of the single-linkage histories
  have hcov : ∀ w, f w ≤ ∑ p ∈ VC, ∑ n ∈ labels m N, (compatSet N p n).indicator f w := by
    intro w
    have hp₀ : slChain (configDist w) ∈ VC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, slChain_valid _⟩
    calc f w = (compatSet N (slChain (configDist w)) (slLabels N w)).indicator f w :=
          (Set.indicator_of_mem (mem_compatSet_slChain N w) f).symm
      _ ≤ ∑ n ∈ labels m N, (compatSet N (slChain (configDist w)) n).indicator f w :=
          Finset.single_le_sum (f := fun n => (compatSet N (slChain (configDist w)) n).indicator f w)
            (fun _ _ => zero_le) (slLabels_mem N w)
      _ ≤ ∑ p ∈ VC, ∑ n ∈ labels m N, (compatSet N p n).indicator f w :=
          Finset.single_le_sum
            (f := fun p => ∑ n ∈ labels m N, (compatSet N p n).indicator f w)
            (fun _ _ => zero_le) hp₀
  have hbound : ∫⁻ w, f w ≤ ENNReal.ofReal (∑ p ∈ VC, ∑ n ∈ labels m N,
      C₀ * ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat)) := by
    calc ∫⁻ w, f w
        ≤ ∫⁻ w, ∑ p ∈ VC, ∑ n ∈ labels m N, (compatSet N p n).indicator f w :=
          lintegral_mono hcov
      _ = ∑ p ∈ VC, ∑ n ∈ labels m N, ∫⁻ w in compatSet N p n, f w := by
          rw [lintegral_finsetSum _ (fun p _ => Finset.measurable_sum _ fun n _ =>
            hfm.indicator (measurableSet_compatSet N p n))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [lintegral_finsetSum _ (fun n _ => hfm.indicator (measurableSet_compatSet N p n))]
          exact Finset.sum_congr rfl fun n _ => lintegral_indicator (measurableSet_compatSet N p n) _
      _ ≤ ∑ p ∈ VC, ∑ n ∈ labels m N, ENNReal.ofReal (C₀ *
            ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat)) := by
          gcongr with p hp n hn
          exact setLIntegral_compatSet_le hne hdef (Finset.mem_filter.mp hp).2 hm hε hN
            (mem_labels.mp hn).2
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun n _ =>
            mul_nonneg (pcConst_pos _ _).le (Finset.prod_nonneg fun _ _ => by positivity))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ =>
            mul_nonneg (pcConst_pos _ _).le (Finset.prod_nonneg fun _ _ => by positivity))]
  have hreal : ∑ p ∈ VC, ∑ n ∈ labels m N,
      C₀ * ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat) ≤
      VC.card * C₀ * 2 ^ m * (4 / Real.log 2) ^ zmax src tgt *
        Real.log (1 / ε) ^ zmax src tgt := by
    calc ∑ p ∈ VC, ∑ n ∈ labels m N,
          C₀ * ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * (chainDeficit src tgt p k).toNat)
        ≤ ∑ p ∈ VC, C₀ * (2 ^ m * ((N : ℝ) + 1) ^ zmax src tgt) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (pcConst_pos _ _).le
          refine (sum_labels_geom_le m N _).trans ?_
          rw [← zeroCount_eq src tgt hne hdef]
          gcongr
          · exact le_add_of_nonneg_left (Nat.cast_nonneg N)
          · exact zeroCount_le_zmax src tgt (Finset.mem_filter.mp hp).2
      _ = VC.card * C₀ * 2 ^ m * ((N : ℝ) + 1) ^ zmax src tgt := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ VC.card * C₀ * 2 ^ m * (4 / Real.log 2 * Real.log (1 / ε)) ^ zmax src tgt := by
          have hC0 : 0 ≤ C₀ := (pcConst_pos _ _).le
          gcongr
      _ = _ := by rw [mul_pow]; ring
  change ∫ w, pcIntegrand src tgt ε w ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w => pcIntegrand_nonneg src tgt ε w)
    (continuous_pcIntegrand src tgt hε).aestronglyMeasurable]
  have hC0 : 0 ≤ C₀ := (pcConst_pos _ _).le
  refine ENNReal.toReal_le_of_le_ofReal ?_ (hbound.trans (ENNReal.ofReal_le_ofReal hreal))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) (by positivity))
    (pow_nonneg (div_nonneg (by norm_num) hlog2.le) _)) (pow_nonneg hlog _)

/-- **Multiscale power counting with general kernels**: for kernels `K e` with
`|K e x| ≤ (‖x‖ + ε)⁻²` and any `Φ` with `|Φ| ≤ 1`,
`|∫ ∏_e K_e(w (src e) - w (tgt e)) Φ(w) dw| ≤ C log(1/ε)^{zmax}` (`C` independent of
`ε`, `K`, `Φ`). -/
theorem exists_abs_integral_prod_kernel_le (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ S.card → 2 * edgesIn src tgt S ≤ 4 * (S.card - 1)) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (K : E → T4 → ℝ) (Φ : (V → T4) → ℝ),
      (∀ e x, |K e x| ≤ (‖x‖ + ε)⁻¹ ^ 2) → (∀ w, |Φ w| ≤ 1) →
      |∫ w : V → T4, (∏ e, K e (w (src e) - w (tgt e))) * Φ w| ≤
        C * (Real.log (1 / ε)) ^ zmax src tgt := by
  obtain ⟨C, hC⟩ := exists_integral_prod_le_log_pow src tgt hne hdef
  refine ⟨C, fun ε hε hε2 K Φ hK hΦ => ?_⟩
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun w => abs_nonneg _) (integrable_pcIntegrand src tgt hε)
    (Filter.Eventually.of_forall fun w => ?_)).trans (hC ε hε hε2))
  show |(∏ e, K e (w (src e) - w (tgt e))) * Φ w| ≤ pcIntegrand src tgt ε w
  rw [abs_mul, Finset.abs_prod]
  calc (∏ e, |K e (w (src e) - w (tgt e))|) * |Φ w| ≤ pcIntegrand src tgt ε w * 1 :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => hK e _) (hΦ w)
          (abs_nonneg _) (pcIntegrand_nonneg src tgt ε w)
    _ = _ := mul_one _

end

end Anderson4D.Prop36
