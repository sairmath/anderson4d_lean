module

public import Anderson4D.Prop36.PowerCounting

@[expose] public section

/-!
# Multiscale power counting with two kinds of edges (blueprint nodes V2–V3)

Edges carry a kind `kind : E → Bool`: `true` = η-edge (mollified covariance, bounded and
supported at scale `ε`), `false` = G-edge (Green function, singular at `0`, no `ε`-cutoff).
With a constant `A ≥ 1` the kernels satisfy
* G-edge: `|K e x| ≤ A ‖x‖⁻²`;
* η-edge: `|K e x| ≤ A ε⁻⁴ 1{‖x‖ ≤ A ε}`.

Write `G(S)` / `η(S)` for the number of G-edges / η-edges inside `S` (`gEdgesIn`, `etaEdgesIn`).
Hypotheses: (UV) `2 G(S) < 4 (|S| - 1)` and (IR) `2 G(S) + 4 η(S) ≤ 4 (|S| - 1)` for `|S| ≥ 2`.

The chain deficit is `D_k = ∑_{B ∈ P_{k+1}} (4 (|B| - 1) - 2 G(B) - 4 η(B))` (`chainDeficit₂`,
`≥ 0` by IR).  `pinStep p` is the last step at which an η-edge is first joined; the zero count
is `zeroCount₂ p = #{k ≥ pinStep p : D_k = 0} - 1` if there are η-edges and `#{k : D_k = 0}`
otherwise; `zmax₂` is its maximum over valid merge chains of length `|V| - 1`.

## Main results

* `exists_abs_integral_twoKind_le`: `|∫ ∏_e K_e(w (src e) - w (tgt e)) Φ(w) dw| ≤
  C log(1/ε)^{zmax₂}` for `0 < ε ≤ 1/2`, `|Φ| ≤ 1` (`C` depends on the graph and `A` only);
* `integrable_twoKindMajorant` (every `ε > 0`), `lintegral_twoKindMajorant_le`,
  `exists_lintegral_twoKindMajorant_le`: the majorant `∏_e (kernel bound)` is integrable
  (from UV), with `∫ ≤ twoKindConst · (etaCut A ε + 1)^{zmax₂} ≤ C log(1/ε)^{zmax₂}`;
* `setLIntegral_exactSet_twoKind_le` (**per-data bound**): on the set `exactSet p n` of
  configurations compatible with the merge chain `p` and the unlumped dyadic labels `n`
  (`scale (n_i + 1) < r_i ≤ scale n_i`), `∫ majorant ≤ pcConst₂ · twoKindWeight`, where the
  weight is `0` unless every η-edge is pinned (`etaCut A ε ≤ n_{joinStep e}`), and is
  `∏_k 2^{-(n_k - n_{k+1}) D_k} · 2^{-4 ∑_η (n_{joinStep e} - etaCut A ε)}` otherwise;
* `sum_labels_twoKindWeight_le` (**label sum**): `∑_{n ∈ labels m L} twoKindWeight ≤
  2^m S_m (etaCut A ε + 1)^{zeroCount₂ p}` uniformly in `L` (`S_m = ∑_x (x+1)^m 2^{-x}`);
  the abstract version is `sum_labels_pinned_le` / `sum_box_pinned_le`;
* `zmax₂_le_zmax_etaGraph` (**bridge**): if the η-edges form a perfect matching of `V`
  (`π v` = the η-edge containing `v`), then `zmax₂ ≤ zmax` of the vertex graph with vertex type
  `EtaEdge kind` and edges `π (src e)`–`π (tgt e)` for the G-edges `e`.

The proof covers almost every configuration (`collisionSet` is null) by the exact sets of its
single-linkage history (`mem_exactSet_slChain`), with countably many labels.
-/

namespace Anderson4D.Prop36

open MeasureTheory Metric Finset

noncomputable section

/-! ### Polynomial-geometric sums -/

/-- `∑_{x ≥ 0} (x + 1)^m 2^{-x}`. -/
def polyGeomSum (m : ℕ) : ℝ := ∑' x : ℕ, ((x : ℝ) + 1) ^ m * (1 / 2) ^ x

theorem summable_polyGeom (m : ℕ) :
    Summable fun x : ℕ => ((x : ℝ) + 1) ^ m * (1 / 2) ^ x := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine (h2.mul_left 2).congr fun x => ?_
  push_cast
  ring

theorem sum_le_polyGeomSum {m k : ℕ} (hk : k ≤ m) (K : ℕ) :
    ∑ x ∈ range K, ((x : ℝ) + 1) ^ k * (1 / 2) ^ x ≤ polyGeomSum m := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    ((summable_polyGeom m).sum_le_tsum _ fun x _ => by positivity)
  have h1 : (1 : ℝ) ≤ x + 1 := by have := (Nat.cast_nonneg x : (0 : ℝ) ≤ x); linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hk) (by positivity)

theorem one_le_polyGeomSum (m : ℕ) : 1 ≤ polyGeomSum m := by
  have := sum_le_polyGeomSum (Nat.zero_le m) 1
  simpa using this

/-! ### Pinned label sums -/

/-- **Pinned box sum.**  Gap vectors `g ∈ [0, L]^m`; the tail `t = {i ≥ s}` carries the
constraint `∑_{i ∈ t} g_i ≥ N₁` with excess weight `2^{-(∑_t g - N₁)}`, every coordinate
outside `Z = {i ∈ t : e_i = 0}` decays like `2^{-g_i}`.  The sum is
`≤ 2^m S_m (N₁ + 1)^{|Z| - 1}`. -/
theorem sum_box_pinned_le (m L N₁ s : ℕ) (e : ℕ → ℕ)
    (he : ∀ k, ¬ (s ≤ k ∧ e k = 0) → 1 ≤ e k) :
    ∑ g ∈ Fintype.piFinset (fun _ : Fin m => range (L + 1)),
      (if N₁ ≤ ∑ i ∈ univ.filter (fun i : Fin m => s ≤ (i : ℕ)), g i then
        (1 / 2 : ℝ) ^ (∑ i, g i * e i +
          (∑ i ∈ univ.filter (fun i : Fin m => s ≤ (i : ℕ)), g i - N₁)) else 0) ≤
      2 ^ m * polyGeomSum m *
        ((N₁ : ℝ) + 1) ^ (#(univ.filter fun i : Fin m => s ≤ (i : ℕ) ∧ e i = 0) - 1) := by
  classical
  set t := univ.filter (fun i : Fin m => s ≤ (i : ℕ)) with ht
  set Z := univ.filter (fun i : Fin m => s ≤ (i : ℕ) ∧ e i = 0) with hZ
  set box := Fintype.piFinset (fun _ : Fin m => range (L + 1)) with hbox
  set q : Fin m → ℝ := fun i => (1 / 2 : ℝ) ^ e i with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => by positivity
  have hqZ : ∀ i ∈ Z, q i = 1 := fun i hi => by
    simp only [hq, (Finset.mem_filter.mp hi).2.2, pow_zero]
  have hqnZ : ∀ i ∉ Z, q i ≤ 1 / 2 := fun i hi => by
    have : 1 ≤ e i := he i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hgeom : ∀ i ∉ Z, ∀ K, ∑ d ∈ range K, q i ^ d ≤ 2 := fun i hi K =>
    (Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (hq0 i) (hqnZ i hi) d).trans
      (sum_geometric_two_le K)
  have hterm : ∀ g : Fin m → ℕ, (1 / 2 : ℝ) ^ (∑ i, g i * e i + (∑ i ∈ t, g i - N₁)) =
      (1 / 2 : ℝ) ^ (∑ i ∈ t, g i - N₁) * ∏ i, q i ^ g i := by
    intro g
    rw [pow_add, mul_comm]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [hq, ← pow_mul, mul_comm]
  have hprod0 : ∀ g : Fin m → ℕ, 0 ≤ ∏ i, q i ^ g i :=
    fun g => Finset.prod_nonneg fun i _ => pow_nonneg (hq0 i) _
  have hP := one_le_polyGeomSum m
  have hZm : #Z ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
  · have hZc : #Z = 0 := by rw [hZe, card_empty]
    rw [hZc, Nat.zero_sub, pow_zero, mul_one]
    calc _ ≤ ∑ g ∈ box, ∏ i, q i ^ g i := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · rw [hterm]
            exact mul_le_of_le_one_left (hprod0 g) (pow_le_one₀ (by norm_num) (by norm_num))
          · exact hprod0 g
      _ = ∏ i : Fin m, ∑ d ∈ range (L + 1), q i ^ d :=
          (Finset.prod_univ_sum (fun _ : Fin m => range (L + 1)) (fun i d => q i ^ d)).symm
      _ ≤ ∏ _i : Fin m, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun d _ => pow_nonneg (hq0 i) d)
            fun i _ => hgeom i (by rw [hZe]; exact Finset.notMem_empty i) _
      _ = 2 ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 ^ m * polyGeomSum m := le_mul_of_one_le_right (by positivity) hP
  · have hz₀t : z₀ ∈ t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz₀).2.1⟩
    have hqz₀ : q z₀ = 1 := hqZ z₀ hz₀
    set T : (Fin m → ℕ) → ℕ := fun g => ∑ i ∈ t, g i with hT
    have hTle : ∀ g ∈ box, T g ≤ m * L := by
      intro g hg
      rw [Fintype.mem_piFinset] at hg
      calc T g ≤ ∑ _i ∈ t, L :=
            Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hg i))
        _ = #t * L := by rw [sum_const, smul_eq_mul]
        _ ≤ m * L := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))
    have hinner : ∀ x : ℕ,
        ∑ g ∈ (box.filter fun g => N₁ ≤ T g).filter (fun g => T g - N₁ = x), ∏ i, q i ^ g i ≤
          2 ^ m * ((N₁ : ℝ) + x + 1) ^ (#Z - 1) := by
      intro x
      set F := (box.filter fun g => N₁ ≤ T g).filter (fun g => T g - N₁ = x) with hF
      set φ : (Fin m → ℕ) → (Fin m → ℕ) := fun g => Function.update g z₀ 0 with hφ
      set S : Fin m → Finset ℕ := fun i =>
        if i = z₀ then {0} else if i ∈ Z then range (N₁ + x + 1) else range (L + 1) with hS
      have hFT : ∀ g ∈ F, T g = N₁ + x := by
        intro g hg
        simp only [hF, Finset.mem_filter] at hg
        omega
      have hinj : Set.InjOn φ F := by
        intro g hg g' hg' h
        have hT1 := hFT g hg
        have hT2 := hFT g' hg'
        have hne : ∀ i, i ≠ z₀ → g i = g' i := fun i hi => by
          have := congrFun h i
          simpa [hφ, Function.update_of_ne hi] using this
        funext i
        by_cases hi : i = z₀
        · subst hi
          have h1 : T g = g i + ∑ j ∈ t.erase i, g j := (Finset.add_sum_erase t g hz₀t).symm
          have h2 : T g' = g' i + ∑ j ∈ t.erase i, g' j :=
            (Finset.add_sum_erase t g' hz₀t).symm
          have h3 : ∑ j ∈ t.erase i, g j = ∑ j ∈ t.erase i, g' j :=
            Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
          omega
        · exact hne i hi
      have himg : F.image φ ⊆ Fintype.piFinset S := by
        intro h hh
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
        have hgbox : g ∈ box := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
        rw [Fintype.mem_piFinset] at hgbox ⊢
        intro i
        by_cases hi : i = z₀
        · subst hi
          simp [hS, hφ]
        · simp only [hS, hφ, Function.update_of_ne hi, ite_eq_right hi]
          split_ifs with hiZ
          · rw [Finset.mem_range, Nat.lt_succ_iff, ← hFT g hg]
            exact Finset.single_le_sum (fun j _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiZ).2.1⟩)
          · exact hgbox i
      have hprod : ∀ g, ∏ i, q i ^ (φ g) i = ∏ i, q i ^ g i := by
        intro g
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = z₀
        · subst hi; rw [hqz₀, one_pow, one_pow]
        · simp only [hφ, Function.update_of_ne hi]
      have hcard : #(univ.filter fun i : Fin m => i ∈ Z.erase z₀) = #Z - 1 := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_erase_of_mem hz₀]
      calc ∑ g ∈ F, ∏ i, q i ^ g i = ∑ g ∈ F, ∏ i, q i ^ (φ g) i :=
            Finset.sum_congr rfl fun g _ => (hprod g).symm
        _ = ∑ h ∈ F.image φ, ∏ i, q i ^ h i :=
            (Finset.sum_image (f := fun h : Fin m → ℕ => ∏ i, q i ^ h i) hinj).symm
        _ ≤ ∑ h ∈ Fintype.piFinset S, ∏ i, q i ^ h i :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun h _ _ => hprod0 h)
        _ = ∏ i, ∑ d ∈ S i, q i ^ d := (Finset.prod_univ_sum S (fun i d => q i ^ d)).symm
        _ ≤ ∏ i, (if i ∈ Z.erase z₀ then ((N₁ : ℝ) + x + 1) else 2) := by
            refine Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg fun d _ => pow_nonneg (hq0 i) d) fun i _ => ?_
            by_cases hi : i = z₀
            · subst hi
              simp [hS]
            · by_cases hiZ : i ∈ Z
              · have h' : i ∈ Z.erase z₀ := Finset.mem_erase.mpr ⟨hi, hiZ⟩
                simp only [hS, ite_eq_right hi, ite_eq_left hiZ, ite_eq_left h', hqZ i hiZ,
                  one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
                push_cast
                exact le_rfl
              · have h' : i ∉ Z.erase z₀ := fun h => hiZ (Finset.mem_of_mem_erase h)
                simp only [hS, ite_eq_right hi, ite_eq_right hiZ, ite_eq_right h']
                exact hgeom i hiZ _
        _ = ((N₁ : ℝ) + x + 1) ^ (#Z - 1) *
              2 ^ #(univ.filter fun i : Fin m => i ∉ Z.erase z₀) := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard]
        _ ≤ ((N₁ : ℝ) + x + 1) ^ (#Z - 1) * 2 ^ m := by
            gcongr
            · norm_num
            · exact (Finset.card_filter_le _ _).trans (by simp)
        _ = 2 ^ m * ((N₁ : ℝ) + x + 1) ^ (#Z - 1) := mul_comm _ _
    calc ∑ g ∈ box, (if N₁ ≤ T g then (1 / 2 : ℝ) ^ (∑ i, g i * e i + (T g - N₁)) else 0)
        = ∑ g ∈ box.filter (fun g => N₁ ≤ T g), (1 / 2 : ℝ) ^ (T g - N₁) * ∏ i, q i ^ g i := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun g _ => by split_ifs <;> first | rw [hterm] | rfl
      _ = ∑ x ∈ range (m * L + 1), ∑ g ∈ (box.filter fun g => N₁ ≤ T g).filter
            (fun g => T g - N₁ = x), (1 / 2 : ℝ) ^ (T g - N₁) * ∏ i, q i ^ g i := by
          refine (Finset.sum_fiberwise_of_maps_to (fun g hg => ?_) _).symm
          have := hTle g (Finset.mem_filter.mp hg).1
          rw [Finset.mem_range]
          omega
      _ = ∑ x ∈ range (m * L + 1), (1 / 2 : ℝ) ^ x * ∑ g ∈ (box.filter fun g => N₁ ≤ T g).filter
            (fun g => T g - N₁ = x), ∏ i, q i ^ g i := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
      _ ≤ ∑ x ∈ range (m * L + 1), (1 / 2 : ℝ) ^ x * (2 ^ m * ((N₁ : ℝ) + x + 1) ^ (#Z - 1)) := by
          gcongr with x
          exact hinner x
      _ ≤ ∑ x ∈ range (m * L + 1), (1 / 2 : ℝ) ^ x *
            (2 ^ m * (((N₁ : ℝ) + 1) ^ (#Z - 1) * ((x : ℝ) + 1) ^ (#Z - 1))) := by
          gcongr with x
          rw [← mul_pow]
          gcongr
          have h0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
          have h1 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
          nlinarith
      _ = 2 ^ m * ((N₁ : ℝ) + 1) ^ (#Z - 1) *
            ∑ x ∈ range (m * L + 1), ((x : ℝ) + 1) ^ (#Z - 1) * (1 / 2) ^ x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 2 ^ m * ((N₁ : ℝ) + 1) ^ (#Z - 1) * polyGeomSum m := by
          gcongr
          exact sum_le_polyGeomSum (by omega) _
      _ = _ := by ring

/-- Sums over antitone labels are bounded by sums over the box of gap vectors. -/
theorem sum_labels_le_box (m L : ℕ) (F : (Fin m → ℕ) → ℝ) (hF : ∀ g, 0 ≤ F g) :
    ∑ n ∈ labels m L, F (fun i => gap n i) ≤
      ∑ g ∈ Fintype.piFinset (fun _ : Fin m => range (L + 1)), F g := by
  classical
  have hsub : (labels m L).image (fun n : Fin m → ℕ => fun i : Fin m => gap n i) ⊆
      Fintype.piFinset fun _ : Fin m => range (L + 1) := by
    intro δ hδ
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hδ
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.sub_le _ _).trans (lab_le_of_mem_labels hn i)
  rw [← Finset.sum_image (f := F) (gap_injOn L)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hF g

theorem sum_Ico_eq_sum_fin (m s : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Ico s m, f k = ∑ i ∈ univ.filter (fun i : Fin m => s ≤ (i : ℕ)), f i := by
  rw [Finset.sum_filter, ← Finset.sum_range (fun k => if s ≤ k then f k else 0),
    ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

theorem card_filter_Ico_eq_fin (m s : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{k ∈ Ico s m | P k} = #(univ.filter fun i : Fin m => s ≤ (i : ℕ) ∧ P i) := by
  rw [Finset.card_filter, Finset.card_filter, sum_Ico_eq_sum_fin m s (fun k => if P k then 1 else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : s ≤ (i : ℕ) <;> by_cases h2 : P i <;> simp [h1, h2]

/-- **Pinned label sum.**  For antitone labels `N ≥ n₀ ≥ ⋯ ≥ n_{m-1}` with pinning
`n_s ≥ N₁`, gap weights `U_k ≥ 1` before `s` and `D_k ≥ 0` from `s` on, and excess weight
`2^{-(n_s - N₁)}`: the sum is `≤ 2^m S_m (N₁ + 1)^{#{k ∈ [s, m) : D_k = 0} - 1}`. -/
theorem sum_labels_pinned_le (m L N₁ s : ℕ) (hs : s ≤ m) (U D : ℕ → ℕ)
    (hU : ∀ k < s, 1 ≤ U k) :
    ∑ n ∈ labels m L, (if N₁ ≤ lab n s then
      (1 / 2 : ℝ) ^ (∑ k ∈ range s, gap n k * U k + ∑ k ∈ Ico s m, gap n k * D k +
        (lab n s - N₁)) else 0) ≤
      2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ (#{k ∈ Ico s m | D k = 0} - 1) := by
  classical
  set e : ℕ → ℕ := fun k => if k < s then U k else D k with he
  have he' : ∀ k, ¬ (s ≤ k ∧ e k = 0) → 1 ≤ e k := by
    intro k hk
    by_cases h : k < s
    · simp only [he, ite_eq_left h]; exact hU k h
    · simp only [he, ite_eq_right h] at hk ⊢
      push Not at hk
      exact Nat.one_le_iff_ne_zero.mpr (hk (by omega))
  have hbox := sum_box_pinned_le m L N₁ s e he'
  have hZ : #{k ∈ Ico s m | D k = 0} =
      #(univ.filter fun i : Fin m => s ≤ (i : ℕ) ∧ e i = 0) := by
    rw [card_filter_Ico_eq_fin m s (fun k => D k = 0)]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp only [he, ite_eq_right (by omega : ¬ (i : ℕ) < s)]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa only [he, ite_eq_right (by omega : ¬ (i : ℕ) < s)] using h2⟩
  rw [hZ]
  refine le_trans (le_of_eq ?_) ((sum_labels_le_box m L _ fun g => by positivity).trans hbox)
  refine Finset.sum_congr rfl fun n hn => ?_
  have hanti := (mem_labels.mp hn).2
  have hlab : lab n s = ∑ i ∈ univ.filter (fun i : Fin m => s ≤ (i : ℕ)), gap n i := by
    rw [lab_eq_sum_gap hanti, sum_Ico_eq_sum_fin m s (gap n)]
  have hexp : ∑ k ∈ range s, gap n k * U k + ∑ k ∈ Ico s m, gap n k * D k =
      ∑ i : Fin m, gap n i * e i := by
    rw [← Finset.sum_range (fun k => gap n k * e k), ← Finset.sum_range_add_sum_Ico _ hs]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by
        simp only [he, ite_eq_left (Finset.mem_range.mp hk)]
    · exact Finset.sum_congr rfl fun k hk => by
        simp only [he, ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega : ¬ k < s)]
  rw [hlab, hexp]

/-! ### Two-kind graph data -/

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E]
variable (kind : E → Bool) (src tgt : E → V)

/-- The G-edges (`kind e = false`). -/
abbrev GEdge := {e : E // kind e = false}

/-- The η-edges (`kind e = true`). -/
abbrev EtaEdge := {e : E // kind e = true}

/-- `G(S)`: the number of G-edges inside `S`. -/
def gEdgesIn (S : Finset V) : ℕ :=
  edgesIn (fun e : GEdge kind => src e.1) (fun e : GEdge kind => tgt e.1) S

/-- `η(S)`: the number of η-edges inside `S`. -/
def etaEdgesIn (S : Finset V) : ℕ :=
  edgesIn (fun e : EtaEdge kind => src e.1) (fun e : EtaEdge kind => tgt e.1) S

theorem card_filter_subtype {P : E → Prop} [DecidablePred P] (Q : E → Prop) [DecidablePred Q] :
    #{e : {e // P e} | Q e.1} = #{e | P e ∧ Q e} := by
  rw [← Finset.card_map (Function.Embedding.subtype P)]
  congr 1
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩

omit [Fintype V] in
theorem gEdgesIn_eq (S : Finset V) :
    gEdgesIn kind src tgt S = #{e | kind e = false ∧ src e ∈ S ∧ tgt e ∈ S} :=
  card_filter_subtype (P := fun e => kind e = false) (fun e => src e ∈ S ∧ tgt e ∈ S)

omit [Fintype V] in
theorem etaEdgesIn_eq (S : Finset V) :
    etaEdgesIn kind src tgt S = #{e | kind e = true ∧ src e ∈ S ∧ tgt e ∈ S} :=
  card_filter_subtype (P := fun e => kind e = true) (fun e => src e ∈ S ∧ tgt e ∈ S)

/-- The two-kind deficit `4 (|S| - 1) - 2 G(S) - 4 η(S)`. -/
def deficit₂ (S : Finset V) : ℤ :=
  4 * ((#S : ℤ) - 1) - 2 * (gEdgesIn kind src tgt S : ℤ) - 4 * (etaEdgesIn kind src tgt S : ℤ)

variable {m : ℕ} {p : Fin m → V × V}

/-- The two-kind chain deficit `D_k = ∑_{B ∈ P_{k+1}} deficit₂ B`. -/
def chainDeficit₂ (p : Fin m → V × V) (k : ℕ) : ℤ :=
  ∑ B ∈ univ.image (chainCl p (k + 1)), deficit₂ kind src tgt B

/-- The UV chain deficit `∑_{B ∈ P_{k+1}} (4 (|B| - 1) - 2 G(B))`. -/
def chainDeficitUV (p : Fin m → V × V) (k : ℕ) : ℤ :=
  chainDeficit (fun e : GEdge kind => src e.1) (fun e : GEdge kind => tgt e.1) p k

/-- The last step at which an η-edge is first joined (`0` if there is no η-edge). -/
noncomputable def pinStep (p : Fin m → V × V) : ℕ :=
  univ.sup fun e : EtaEdge kind => joinStep src tgt p e.1

/-- The two-kind zero count: `#{k ∈ [pinStep p, m) : D_k = 0} - 1` if there are η-edges,
`#{k < m : D_k = 0}` otherwise. -/
noncomputable def zeroCount₂ (p : Fin m → V × V) : ℕ :=
  if ∃ e, kind e = true then
    #{k ∈ Ico (pinStep kind src tgt p) m | chainDeficit₂ kind src tgt p k = 0} - 1
  else #{k ∈ range m | chainDeficit₂ kind src tgt p k = 0}

/-- `zmax₂`: the maximal two-kind zero count over valid merge chains of length `|V| - 1`. -/
noncomputable def zmax₂ : ℕ :=
  (univ.filter fun p : Fin (Fintype.card V - 1) → V × V => ChainValid p).sup
    (zeroCount₂ kind src tgt)

theorem zeroCount₂_le (p : Fin m → V × V) : zeroCount₂ kind src tgt p ≤ m := by
  unfold zeroCount₂
  split_ifs
  · exact (Nat.sub_le _ _).trans ((Finset.card_filter_le _ _).trans (by simp))
  · exact (Finset.card_filter_le _ _).trans (by simp)

theorem zmax₂_le : zmax₂ kind src tgt ≤ Fintype.card V - 1 :=
  Finset.sup_le fun p _ => zeroCount₂_le kind src tgt p

theorem zeroCount₂_le_zmax₂ {p : Fin (Fintype.card V - 1) → V × V} (hp : ChainValid p) :
    zeroCount₂ kind src tgt p ≤ zmax₂ kind src tgt :=
  Finset.le_sup (f := zeroCount₂ kind src tgt) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)

/-! ### Deficit identities -/

variable {kind src tgt}

theorem chainDeficit₂_eq_UV_sub (p : Fin m → V × V) (k : ℕ) :
    chainDeficit₂ kind src tgt p k = chainDeficitUV kind src tgt p k -
      4 * ∑ B ∈ univ.image (chainCl p (k + 1)), (etaEdgesIn kind src tgt B : ℤ) := by
  unfold chainDeficit₂ chainDeficitUV chainDeficit
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [deficit₂, deficit, gEdgesIn]

theorem chainDeficitUV_eq (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {k : ℕ}
    (hk : k < m) :
    chainDeficitUV kind src tgt p k =
      4 * ((k : ℤ) + 1) - 2 * (#{e | kind e = false ∧ joinStep src tgt p e ≤ k} : ℤ) := by
  unfold chainDeficitUV
  rw [chainDeficit_eq _ _ hp hm hk]
  congr 3
  exact card_filter_subtype (P := fun e => kind e = false) (fun e => joinStep src tgt p e ≤ k)

theorem sum_etaEdgesIn_eq (hp : ChainValid p) (hm : m + 1 = Fintype.card V) (k : ℕ) :
    ∑ B ∈ univ.image (chainCl p (k + 1)), etaEdgesIn kind src tgt B =
      #{e | kind e = true ∧ joinStep src tgt p e ≤ k} := by
  unfold etaEdgesIn
  rw [(isBlockFn_chainCl p (k + 1)).sum_edgesIn_image, ← card_joinStep_le hp hm k]
  exact card_filter_subtype (P := fun e => kind e = true) (fun e => joinStep src tgt p e ≤ k)

theorem chainDeficit₂_eq (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {k : ℕ}
    (hk : k < m) :
    chainDeficit₂ kind src tgt p k =
      4 * ((k : ℤ) + 1) - 2 * (#{e | kind e = false ∧ joinStep src tgt p e ≤ k} : ℤ) -
        4 * (#{e | kind e = true ∧ joinStep src tgt p e ≤ k} : ℤ) := by
  rw [chainDeficit₂_eq_UV_sub, chainDeficitUV_eq hp hm hk]
  have := sum_etaEdgesIn_eq (kind := kind) (src := src) (tgt := tgt) hp hm k
  have h' : ∑ B ∈ univ.image (chainCl p (k + 1)), (etaEdgesIn kind src tgt B : ℤ) =
      #{e | kind e = true ∧ joinStep src tgt p e ≤ k} := by exact_mod_cast this
  rw [h']

omit [Fintype V] in
theorem deficit₂_nonneg (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    {S : Finset V} (hS : S.Nonempty) : 0 ≤ deficit₂ kind src tgt S := by
  rcases Nat.lt_or_ge (#S) 2 with h | h
  · obtain ⟨v, rfl⟩ : ∃ v, S = {v} := Finset.card_eq_one.mp (by have := hS.card_pos; omega)
    have h1 : gEdgesIn kind src tgt {v} = 0 :=
      edgesIn_singleton (fun e : GEdge kind => src e.1) (fun e => tgt e.1) (fun e => hne e.1) v
    have h2 : etaEdgesIn kind src tgt {v} = 0 :=
      edgesIn_singleton (fun e : EtaEdge kind => src e.1) (fun e => tgt e.1) (fun e => hne e.1) v
    simp [deficit₂, h1, h2]
  · have := hIR S h
    unfold deficit₂
    omega

theorem chainDeficit₂_nonneg (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (p : Fin m → V × V) (k : ℕ) : 0 ≤ chainDeficit₂ kind src tgt p k := by
  refine Finset.sum_nonneg fun B hB => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  exact deficit₂_nonneg hne hIR ((isBlockFn_chainCl p (k + 1)).nonempty u)

/-- Under (UV), the UV chain deficit is positive at every step of a valid chain. -/
theorem one_le_chainDeficitUV (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    {p : Fin m → V × V} (hp : ChainValid p) {k : ℕ} (hk : k < m) :
    1 ≤ chainDeficitUV kind src tgt p k := by
  have hdefG : ∀ S : Finset V, 2 ≤ #S →
      2 * edgesIn (fun e : GEdge kind => src e.1) (fun e : GEdge kind => tgt e.1) S ≤
        4 * (#S - 1) := fun S hS => (hUV S hS).le
  have hneG : ∀ e : GEdge kind, src e.1 ≠ tgt e.1 := fun e => hne e.1
  set i : Fin m := ⟨k, hk⟩
  set B₀ := chainCl p (k + 1) (p i).1
  have hB₀ : B₀ ∈ univ.image (chainCl p (k + 1)) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard : 2 ≤ #B₀ := by
    have h1 : (p i).1 ∈ B₀ := (isBlockFn_chainCl p (k + 1)).mem_self _
    have h2 : (p i).2 ∈ B₀ := mem_chainCl_succ p i
    have h3 : (p i).1 ≠ (p i).2 := by
      intro h
      apply hp i
      rw [← h]
      exact (isBlockFn_chainCl p i).mem_self _
    exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, h3⟩
  have hpos : 1 ≤ deficit (fun e : GEdge kind => src e.1) (fun e : GEdge kind => tgt e.1) B₀ := by
    have := hUV B₀ hcard
    unfold deficit
    simp only [gEdgesIn] at this
    omega
  unfold chainDeficitUV chainDeficit
  refine le_trans hpos (Finset.single_le_sum (f := fun B =>
    deficit (fun e : GEdge kind => src e.1) (fun e : GEdge kind => tgt e.1) B) (fun B hB => ?_) hB₀)
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  exact deficit_nonneg _ _ hneG hdefG ((isBlockFn_chainCl p (k + 1)).nonempty u)

/-! ### The pinning step -/

omit [Fintype V] in
theorem joinStep_le_pinStep (p : Fin m → V × V) {e : E} (he : kind e = true) :
    joinStep src tgt p e ≤ pinStep kind src tgt p :=
  Finset.le_sup (f := fun e : EtaEdge kind => joinStep src tgt p e.1)
    (Finset.mem_univ ⟨e, he⟩)

omit [Fintype V] in
theorem exists_joinStep_eq_pinStep (p : Fin m → V × V) (h : ∃ e, kind e = true) :
    ∃ e, kind e = true ∧ joinStep src tgt p e = pinStep kind src tgt p := by
  obtain ⟨e₀, he₀⟩ := h
  have hne : (univ : Finset (EtaEdge kind)).Nonempty := ⟨⟨e₀, he₀⟩, Finset.mem_univ _⟩
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup univ hne
    (fun e : EtaEdge kind => joinStep src tgt p e.1)
  exact ⟨e.1, e.2, he.symm⟩

theorem pinStep_lt (hne : ∀ e, src e ≠ tgt e) {p : Fin m → V × V} (hp : ChainValid p)
    (hm : m + 1 = Fintype.card V) (h : ∃ e, kind e = true) : pinStep kind src tgt p < m := by
  obtain ⟨e, -, he⟩ := exists_joinStep_eq_pinStep (src := src) (tgt := tgt) p h
  rw [← he]
  exact joinStep_lt hp hm hne e


/-! ### Kernel bounds and the majorant -/

/-- The kernel bound for an edge of kind `b`: `A ε⁻⁴ 1{‖x‖ ≤ A ε}` for an η-edge (`true`),
`A ‖x‖⁻²` for a G-edge (`false`). -/
def kernelBound (A ε : ℝ) : Bool → T4 → ℝ
  | true, x => A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 x
  | false, x => A * ‖x‖⁻¹ ^ 2

theorem indicator_one_le (s : Set T4) (x : T4) : Set.indicator s (1 : T4 → ℝ) x ≤ 1 := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]; exact le_rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

theorem indicator_one_nonneg (s : Set T4) (x : T4) : 0 ≤ Set.indicator s (1 : T4 → ℝ) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem kernelBound_nonneg {A ε : ℝ} (hA : 0 ≤ A) (b : Bool) (x : T4) :
    0 ≤ kernelBound A ε b x := by
  cases b
  · exact mul_nonneg hA (by positivity)
  · exact mul_nonneg (mul_nonneg hA (by positivity)) (indicator_one_nonneg _ _)

theorem measurable_kernelBound (A ε : ℝ) (b : Bool) : Measurable (kernelBound A ε b) := by
  cases b
  · show Measurable fun x : T4 => A * ‖x‖⁻¹ ^ 2
    exact (measurable_norm.inv.pow_const 2).const_mul A
  · show Measurable fun x : T4 => A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 x
    exact (measurable_const.indicator
      (measurableSet_le measurable_norm measurable_const)).const_mul _

variable (kind src tgt) in
/-- The majorant `∏_e (kernel bound of e)(w (src e) - w (tgt e))`. -/
def twoKindMajorant (A ε : ℝ) (w : V → T4) : ℝ :=
  ∏ e, kernelBound A ε (kind e) (w (src e) - w (tgt e))

omit [Fintype V] [DecidableEq V] in
theorem twoKindMajorant_nonneg {A ε : ℝ} (hA : 0 ≤ A) (w : V → T4) :
    0 ≤ twoKindMajorant kind src tgt A ε w :=
  Finset.prod_nonneg fun _ _ => kernelBound_nonneg hA _ _

omit [DecidableEq V] in
theorem measurable_twoKindMajorant (A ε : ℝ) :
    Measurable (twoKindMajorant kind src tgt A ε) :=
  Finset.measurable_prod _ fun e _ => (measurable_kernelBound A ε (kind e)).comp
    (by fun_prop : Continuous fun w : V → T4 => w (src e) - w (tgt e)).measurable

/-! ### Dyadic labels without lumping -/

theorem exists_scale_succ_lt {r : ℝ} (hr : 0 < r) : ∃ n, scale (n + 1) < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr Real.pi_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, lt_of_le_of_lt (scale_anti (Nat.le_succ n)) ?_⟩
  rw [lt_div_iff₀ Real.pi_pos] at hn
  unfold scale
  linarith

/-- The dyadic label of a radius `r > 0`: the least `n` with `scale (n + 1) < r`, so that
`scale (n + 1) < r ≤ scale n` when `r ≤ π`. -/
noncomputable def exactLabel (r : ℝ) : ℕ := by
  classical exact
  if h : ∃ n, scale (n + 1) < r then Nat.find h else 0

theorem scale_exactLabel_succ_lt {r : ℝ} (hr : 0 < r) : scale (exactLabel r + 1) < r := by
  have h := exists_scale_succ_lt hr
  rw [exactLabel, dite_eq_left h]
  exact Nat.find_spec h

theorem exactLabel_le {r : ℝ} {n : ℕ} (h : scale (n + 1) < r) : exactLabel r ≤ n := by
  have h' : ∃ n, scale (n + 1) < r := ⟨n, h⟩
  rw [exactLabel, dite_eq_left h']
  exact Nat.find_min' h' h

theorem le_scale_exactLabel {r : ℝ} (hr : 0 < r) (hπ : r ≤ Real.pi) :
    r ≤ scale (exactLabel r) := by
  have h := exists_scale_succ_lt hr
  rw [exactLabel, dite_eq_left h]
  rcases hk : Nat.find h with _ | k
  · simpa [scale] using hπ
  · have := Nat.find_min h (by omega : k < Nat.find h)
    exact not_lt.mp this

theorem exactLabel_anti {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') : exactLabel r' ≤ exactLabel r := by
  have h := exists_scale_succ_lt hr
  have h' := exists_scale_succ_lt (hr.trans_le hrr)
  rw [exactLabel, exactLabel, dite_eq_left h, dite_eq_left h']
  exact Nat.find_mono fun n hn => hn.trans_le hrr

/-- The η-cutoff `N₁ = etaCut A ε ≈ log₂ (1/ε)`: an η-edge first joined at a step with label
`n < N₁` has length `> A ε`, so its kernel vanishes. -/
noncomputable def etaCut (A ε : ℝ) : ℕ := exactLabel (A * ε)

theorem etaCut_le_of_lt {A ε : ℝ} {n : ℕ} (h : scale (n + 1) < A * ε) : etaCut A ε ≤ n :=
  exactLabel_le h

theorem inv_pow_four_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ε⁻¹ ^ 4 ≤ (2 * A / Real.pi) ^ 4 * 2 ^ (4 * etaCut A ε) := by
  set N := etaCut A ε
  have h := scale_exactLabel_succ_lt (mul_pos hA hε)
  change scale (N + 1) < A * ε at h
  unfold scale at h
  have hx : (1 / 2 : ℝ) ^ (N + 1) = 1 / (2 * 2 ^ N) := by rw [one_div_pow, pow_succ']
  rw [hx] at h
  have hpos : (0 : ℝ) < 2 * 2 ^ N := by positivity
  have h1 : Real.pi < A * ε * (2 * 2 ^ N) := by
    have : Real.pi * (1 / (2 * 2 ^ N)) = Real.pi / (2 * 2 ^ N) := by ring
    rw [this, div_lt_iff₀ hpos] at h
    exact h
  have h2 : ε⁻¹ ≤ 2 * A / Real.pi * 2 ^ N := by
    rw [inv_eq_one_div, div_le_iff₀ hε,
      show 2 * A / Real.pi * 2 ^ N * ε = A * ε * (2 * 2 ^ N) / Real.pi by ring,
      le_div_iff₀ Real.pi_pos, one_mul]
    exact h1.le
  calc ε⁻¹ ^ 4 ≤ (2 * A / Real.pi * 2 ^ N) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm N 4]

theorem etaCut_bound {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (etaCut A ε : ℝ) + 1 ≤ 5 / Real.log 2 * Real.log (1 / ε) := by
  obtain ⟨N, hN, hNlog⟩ := exists_label_cutoff hε hε2
  have hcut : etaCut A ε ≤ N + 1 := by
    refine etaCut_le_of_lt ?_
    have h1 : scale (N + 1 + 1) = scale N / 4 := by rw [scale_succ, scale_succ]; ring
    rw [h1]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have h1 : (1 : ℝ) ≤ 1 / Real.log 2 * Real.log (1 / ε) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2, one_mul]; exact hlog
  have h2 : (etaCut A ε : ℝ) ≤ N + 1 := by exact_mod_cast hcut
  have h3 : 4 / Real.log 2 * Real.log (1 / ε) + 1 / Real.log 2 * Real.log (1 / ε) =
      5 / Real.log 2 * Real.log (1 / ε) := by ring
  linarith

/-! ### Exact compatible sets and the per-data bound -/

/-- The configurations compatible with the merge chain `p` and the (unlumped) labels `n`: at
each step `i`, `‖w (p i).1 - w (p i).2‖ ≤ scale (n i)` and all pairs in different blocks of
`P_i` are at distance `> scale (n i + 1)`. -/
def exactSet (p : Fin m → V × V) (n : Fin m → ℕ) : Set (V → T4) :=
  {w | ∀ i : Fin m, ‖w (p i).1 - w (p i).2‖ ≤ scale (n i) ∧
    ∀ u v, v ∉ chainCl p i u → scale (n i + 1) < ‖w u - w v‖}

theorem measurableSet_exactSet (p : Fin m → V × V) (n : Fin m → ℕ) :
    MeasurableSet (exactSet p n) := by
  have hf : ∀ a b : V, Measurable fun w : V → T4 => ‖w a - w b‖ := fun a b =>
    (by fun_prop : Continuous fun w : V → T4 => ‖w a - w b‖).measurable
  refine measurableSet_setOfPred.mpr (Measurable.forall fun i => Measurable.and ?_ ?_)
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf _ _) measurable_const)
  · refine Measurable.forall fun u => Measurable.forall fun v => Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hf _ _))

theorem volume_exactSet_le (hp : ChainValid p) (hm : m + 1 = Fintype.card V) (n : Fin m → ℕ) :
    volume (exactSet p n) ≤ ENNReal.ofReal ((2 * Real.pi) ^ 4 *
      ((2 * Real.pi) ^ (4 * m) * (1 / 2) ^ (4 * ∑ i, n i))) := by
  have hsub : exactSet p n ⊆ chainBallSet p (fun i => scale (n i)) m :=
    fun _ hw i _ => (hw i).1
  have hV : ∏ i : Fin m, (2 * scale (n i)) ^ 4 =
      (2 * Real.pi) ^ (4 * m) * (1 / 2) ^ (4 * ∑ i, n i) := by
    simp_rw [two_mul_scale_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  calc volume (exactSet p n)
      ≤ volume (chainBallSet p (fun i => scale (n i)) m) := measure_mono hsub
    _ = volume (Set.univ : Set T4) * ∏ i, volume (closedBall (0 : T4) (scale (n i))) :=
        volume_chainBallSet_last hp (fun i => (scale_pos _).le) hm
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ 4) * ∏ i, ENNReal.ofReal ((2 * scale (n i)) ^ 4) := by
        rw [volume_univ_T4, ← ENNReal.ofReal_pow (by positivity)]
        gcongr with i
        exact volume_closedBall_T4_le _ (scale_pos _).le
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity), hV]

/-- The per-edge constant `A ((2/π)² + (2A/π)⁴)`. -/
def edgeConst (A : ℝ) : ℝ := A * ((2 / Real.pi) ^ 2 + (2 * A / Real.pi) ^ 4)

/-- The constant of the two-kind per-data bound. -/
def pcConst₂ (m e : ℕ) (A : ℝ) : ℝ :=
  (2 * Real.pi) ^ 4 * (2 * Real.pi) ^ (4 * m) * edgeConst A ^ e

theorem pcConst₂_pos (m e : ℕ) {A : ℝ} (hA : 0 < A) : 0 < pcConst₂ m e A := by
  unfold pcConst₂ edgeConst; positivity

variable (kind src tgt) in
/-- All η-edges are pinned: `N₁ ≤ n_{joinStep e}`. -/
def IsPinned (N₁ : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) : Prop :=
  ∀ e, kind e = true → N₁ ≤ lab n (joinStep src tgt p e)

variable (kind src tgt) in
/-- The exponent `∑_k (n_k - n_{k+1}) D_k + 4 ∑_{η-edges} (n_{joinStep e} - N₁)`. -/
def twoKindExp (N₁ : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) : ℕ :=
  ∑ k ∈ range m, gap n k * (chainDeficit₂ kind src tgt p k).toNat +
    4 * ∑ e ∈ univ.filter (fun e => kind e = true), (lab n (joinStep src tgt p e) - N₁)

variable (kind src tgt) in
/-- The weight of the per-data bound: `2^{-twoKindExp}` if all η-edges are pinned, else `0`. -/
noncomputable def twoKindWeight (N₁ : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) : ℝ := by
  classical
  exact if IsPinned kind src tgt N₁ p n then (1 / 2 : ℝ) ^ twoKindExp kind src tgt N₁ p n else 0

theorem twoKindWeight_nonneg (N₁ : ℕ) (p : Fin m → V × V) (n : Fin m → ℕ) :
    0 ≤ twoKindWeight kind src tgt N₁ p n := by
  unfold twoKindWeight; split_ifs <;> positivity

/-- On `exactSet p n` the majorant is at most `edgeConst^|E| · 2^{2 ∑_G n_j + 4 N₁ |η|}`. -/
theorem twoKindMajorant_le_of_mem_exactSet (hne : ∀ e, src e ≠ tgt e) (hp : ChainValid p)
    (hm : m + 1 = Fintype.card V) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {n : Fin m → ℕ}
    {w : V → T4} (hw : w ∈ exactSet p n) :
    twoKindMajorant kind src tgt A ε w ≤ edgeConst A ^ Fintype.card E *
      2 ^ (2 * ∑ e ∈ univ.filter (fun e => kind e = false), lab n (joinStep src tgt p e) +
        4 * etaCut A ε * #{e | kind e = true}) := by
  set x : E → ℕ := fun e =>
    if kind e = true then 4 * etaCut A ε else 2 * lab n (joinStep src tgt p e) with hx
  have hsum : ∑ e, x e = 2 * ∑ e ∈ univ.filter (fun e => kind e = false),
      lab n (joinStep src tgt p e) + 4 * etaCut A ε * #{e | kind e = true} := by
    rw [hx, Finset.sum_ite, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have : univ.filter (fun e => ¬ kind e = true) = univ.filter (fun e => kind e = false) := by
      congr 1; ext e; simp
    rw [this]; ring
  have hc : 0 ≤ edgeConst A := by unfold edgeConst; positivity
  have hc1 : A * (2 / Real.pi) ^ 2 ≤ edgeConst A := by
    unfold edgeConst; nlinarith [pow_nonneg (div_nonneg (mul_nonneg zero_le_two hA.le)
      Real.pi_pos.le) 4]
  have hc2 : A * (2 * A / Real.pi) ^ 4 ≤ edgeConst A := by
    unfold edgeConst; nlinarith [pow_nonneg (div_nonneg zero_le_two Real.pi_pos.le) 2]
  calc twoKindMajorant kind src tgt A ε w ≤ ∏ e, edgeConst A * 2 ^ x e := by
        refine Finset.prod_le_prod₀ (fun e _ => kernelBound_nonneg hA.le _ _) fun e _ => ?_
        have hk := joinStep_lt hp hm hne e
        set i : Fin m := ⟨joinStep src tgt p e, hk⟩ with hi
        have hlab : lab n (joinStep src tgt p e) = n i := lab_coe n i
        have hlow : scale (n i + 1) < ‖w (src e) - w (tgt e)‖ :=
          (hw i).2 _ _ (not_mem_chainCl_joinStep hp hm hne e)
        simp only [hx]
        cases hke : kind e
        · simp only [Bool.false_eq_true, ite_false, hlab]
          show A * ‖w (src e) - w (tgt e)‖⁻¹ ^ 2 ≤ _
          have h1 : ‖w (src e) - w (tgt e)‖⁻¹ ^ 2 ≤ (scale (n i + 1))⁻¹ ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ (scale_pos _) hlow.le) 2
          rw [inv_scale_succ_sq] at h1
          calc A * ‖w (src e) - w (tgt e)‖⁻¹ ^ 2 ≤ A * ((2 / Real.pi) ^ 2 * 2 ^ (2 * n i)) :=
                mul_le_mul_of_nonneg_left h1 hA.le
            _ = A * (2 / Real.pi) ^ 2 * 2 ^ (2 * n i) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hc1 (by positivity)
        · simp only [ite_true]
          show A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 (w (src e) - w (tgt e)) ≤ _
          calc A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 (w (src e) - w (tgt e))
              ≤ A * ε⁻¹ ^ 4 * 1 :=
                mul_le_mul_of_nonneg_left (indicator_one_le _ _) (by positivity)
            _ ≤ A * ((2 * A / Real.pi) ^ 4 * 2 ^ (4 * etaCut A ε)) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (inv_pow_four_le hA hε) hA.le
            _ = A * (2 * A / Real.pi) ^ 4 * 2 ^ (4 * etaCut A ε) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (by positivity)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Finset.prod_pow_eq_pow_sum, hsum]

/-- If some η-edge is not pinned, the majorant vanishes on `exactSet p n`. -/
theorem twoKindMajorant_eq_zero_of_mem_exactSet (hne : ∀ e, src e ≠ tgt e) (hp : ChainValid p)
    (hm : m + 1 = Fintype.card V) {A ε : ℝ} {n : Fin m → ℕ}
    (hpin : ¬ IsPinned kind src tgt (etaCut A ε) p n) {w : V → T4} (hw : w ∈ exactSet p n) :
    twoKindMajorant kind src tgt A ε w = 0 := by
  unfold IsPinned at hpin
  push Not at hpin
  obtain ⟨e, hke, hlt⟩ := hpin
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have hk := joinStep_lt hp hm hne e
  set i : Fin m := ⟨joinStep src tgt p e, hk⟩ with hi
  have hlab : lab n (joinStep src tgt p e) = n i := lab_coe n i
  have hlow : scale (n i + 1) < ‖w (src e) - w (tgt e)‖ :=
    (hw i).2 _ _ (not_mem_chainCl_joinStep hp hm hne e)
  have hge : A * ε ≤ scale (n i + 1) := by
    by_contra h
    have := etaCut_le_of_lt (not_le.mp h)
    omega
  rw [hke]
  show A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 (w (src e) - w (tgt e)) = 0
  rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; linarith), mul_zero]

/-- Abel summation for the two-kind exponent. -/
theorem four_mul_sum_eq (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {n : Fin m → ℕ}
    (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) {N₁ : ℕ} (hpin : IsPinned kind src tgt N₁ p n) :
    4 * ∑ i, n i = (2 * ∑ e ∈ univ.filter (fun e => kind e = false),
      lab n (joinStep src tgt p e) + 4 * N₁ * #{e | kind e = true}) +
        twoKindExp kind src tgt N₁ p n := by
  set SG := ∑ e ∈ univ.filter (fun e => kind e = false), lab n (joinStep src tgt p e) with hSG
  set SH := ∑ e ∈ univ.filter (fun e => kind e = true), lab n (joinStep src tgt p e) with hSH
  set R := ∑ e ∈ univ.filter (fun e => kind e = true), (lab n (joinStep src tgt p e) - N₁)
    with hRd
  set Dg := ∑ k ∈ range m, gap n k * (chainDeficit₂ kind src tgt p k).toNat with hDg
  have hsum : ∑ i : Fin m, n i = ∑ k ∈ range m, lab n k := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => (lab_coe n i).symm
  have hR : R + N₁ * #{e | kind e = true} = SH := by
    rw [hRd, hSH, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he => Nat.sub_add_cancel (hpin e (Finset.mem_filter.mp he).2)
  have hkey : 4 * ∑ k ∈ range m, lab n k = 2 * SG + 4 * SH + Dg := by
    rw [hSG, hSH, hDg, sum_lab_range hn, sum_lab_comp hn _ (joinStep src tgt p),
      sum_lab_comp hn _ (joinStep src tgt p), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    have h1 := chainDeficit₂_eq (kind := kind) (src := src) (tgt := tgt) hp hm hk'
    have h2 := chainDeficit₂_nonneg hne hIR p k
    rw [Finset.filter_filter, Finset.filter_filter]
    have h3 : (chainDeficit₂ kind src tgt p k).toNat +
        2 * #{e | kind e = false ∧ joinStep src tgt p e ≤ k} +
          4 * #{e | kind e = true ∧ joinStep src tgt p e ≤ k} = 4 * (k + 1) := by omega
    calc 4 * (gap n k * (k + 1)) = gap n k * (4 * (k + 1)) := by ring
      _ = gap n k * ((chainDeficit₂ kind src tgt p k).toNat +
          2 * #{e | kind e = false ∧ joinStep src tgt p e ≤ k} +
            4 * #{e | kind e = true ∧ joinStep src tgt p e ≤ k}) := by rw [h3]
      _ = _ := by ring
  have hexp : twoKindExp kind src tgt N₁ p n = Dg + 4 * R := by rw [hDg, hRd]; rfl
  rw [hsum, hkey, hexp, ← hR]
  ring

/-- **Per-data bound** (two kinds of edges).  For a valid merge chain `p` of length `|V| - 1`
and antitone unlumped labels `n`,
`∫_{exactSet p n} majorant ≤ pcConst₂ · twoKindWeight (etaCut A ε) p n`. -/
theorem setLIntegral_exactSet_twoKind_le (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    {n : Fin m → ℕ} (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) :
    ∫⁻ w in exactSet p n, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w) ≤
      ENNReal.ofReal (pcConst₂ m (Fintype.card E) A *
        twoKindWeight kind src tgt (etaCut A ε) p n) := by
  have hms := measurableSet_exactSet p n
  by_cases hpin : IsPinned kind src tgt (etaCut A ε) p n
  · set X := 2 * ∑ e ∈ univ.filter (fun e => kind e = false), lab n (joinStep src tgt p e) +
      4 * etaCut A ε * #{e | kind e = true}
    set Bnd := edgeConst A ^ Fintype.card E * (2 : ℝ) ^ X with hBnd
    have hc : 0 ≤ edgeConst A := by unfold edgeConst; positivity
    have hBnd0 : 0 ≤ Bnd := by positivity
    have hW : twoKindWeight kind src tgt (etaCut A ε) p n =
        (1 / 2 : ℝ) ^ twoKindExp kind src tgt (etaCut A ε) p n := by
      unfold twoKindWeight; rw [ite_eq_left hpin]
    have h4 := four_mul_sum_eq hne hIR hp hm hn hpin
    calc ∫⁻ w in exactSet p n, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w)
        ≤ ∫⁻ _ in exactSet p n, ENNReal.ofReal Bnd :=
          setLIntegral_mono' hms fun w hw => ENNReal.ofReal_le_ofReal
            (twoKindMajorant_le_of_mem_exactSet hne hp hm hA hε hw)
      _ = ENNReal.ofReal Bnd * volume (exactSet p n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal Bnd * ENNReal.ofReal ((2 * Real.pi) ^ 4 *
            ((2 * Real.pi) ^ (4 * m) * (1 / 2) ^ (4 * ∑ i, n i))) := by
          gcongr
          exact volume_exactSet_le hp hm n
      _ = ENNReal.ofReal (Bnd * ((2 * Real.pi) ^ 4 *
            ((2 * Real.pi) ^ (4 * m) * (1 / 2) ^ (4 * ∑ i, n i)))) :=
          (ENNReal.ofReal_mul hBnd0).symm
      _ = _ := by
          congr 1
          rw [hW, h4, pow_add, hBnd]
          unfold pcConst₂
          have hx : (2 : ℝ) ^ X * (1 / 2) ^ X = 1 := by rw [← mul_pow]; norm_num
          generalize (2 : ℝ) ^ X = P at hx ⊢
          generalize (1 / 2 : ℝ) ^ X = Q at hx ⊢
          linear_combination (edgeConst A ^ Fintype.card E * (2 * Real.pi) ^ 4 *
            (2 * Real.pi) ^ (4 * m) *
              (1 / 2) ^ twoKindExp kind src tgt (etaCut A ε) p n) * hx
  · calc ∫⁻ w in exactSet p n, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w)
        ≤ ∫⁻ _ in exactSet p n, 0 :=
          setLIntegral_mono' hms fun w hw => by
            rw [twoKindMajorant_eq_zero_of_mem_exactSet hne hp hm hpin hw, ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le

/-! ### The label sum -/

/-- **Label sum** (two kinds of edges).  Uniformly in the label bound `L`,
`∑_{n ∈ labels m L} twoKindWeight N₁ p n ≤ 2^m S_m (N₁ + 1)^{zeroCount₂ p}`. -/
theorem sum_labels_twoKindWeight_le (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (hp : ChainValid p) (hm : m + 1 = Fintype.card V) (N₁ L : ℕ) :
    ∑ n ∈ labels m L, twoKindWeight kind src tgt N₁ p n ≤
      2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p := by
  have hD0 := chainDeficit₂_nonneg hne hIR p
  -- `D_k = D^UV_k - 4 #{η-edges joined by step k}`
  have hDU : ∀ k, (chainDeficitUV kind src tgt p k).toNat =
      (chainDeficit₂ kind src tgt p k).toNat +
        4 * #{e | kind e = true ∧ joinStep src tgt p e ≤ k} := by
    intro k
    have h1 := chainDeficit₂_eq_UV_sub (kind := kind) (src := src) (tgt := tgt) p k
    have h2 := sum_etaEdgesIn_eq (kind := kind) (src := src) (tgt := tgt) hp hm k
    have h2' : ∑ B ∈ univ.image (chainCl p (k + 1)), (etaEdgesIn kind src tgt B : ℤ) =
        #{e | kind e = true ∧ joinStep src tgt p e ≤ k} := by exact_mod_cast h2
    have := hD0 k
    omega
  by_cases hη : ∃ e, kind e = true
  · set s := pinStep kind src tgt p with hs_def
    have hs : s < m := pinStep_lt hne hp hm hη
    obtain ⟨e₀, he₀, hje₀⟩ := exists_joinStep_eq_pinStep (src := src) (tgt := tgt) p hη
    have hU : ∀ k < s, 1 ≤ (chainDeficitUV kind src tgt p k).toNat := fun k hk => by
      have := one_le_chainDeficitUV hne hUV hp (by omega : k < m); omega
    have hmain := sum_labels_pinned_le m L N₁ s hs.le
      (fun k => (chainDeficitUV kind src tgt p k).toNat)
      (fun k => (chainDeficit₂ kind src tgt p k).toNat) hU
    have hzc : zeroCount₂ kind src tgt p =
        #{k ∈ Ico s m | (chainDeficit₂ kind src tgt p k).toNat = 0} - 1 := by
      rw [zeroCount₂, ite_eq_left hη]
      congr 2
      refine Finset.filter_congr fun k _ => ?_
      have := hD0 k
      omega
    rw [hzc]
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) hmain
    have hanti := (mem_labels.mp hn).2
    unfold twoKindWeight
    split_ifs with hpin hNs
    · -- the exponent comparison
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      obtain ⟨t, ht⟩ : ∃ t, lab n s = N₁ + t := ⟨_, (Nat.add_sub_cancel' hNs).symm⟩
      rw [ht, Nat.add_sub_cancel_left]
      set c : ℕ → ℕ := fun k => #{e | kind e = true ∧ joinStep src tgt p e ≤ k} with hc
      set η := #{e | kind e = true} with hη_def
      set P := ∑ k ∈ range s, gap n k * (chainDeficit₂ kind src tgt p k).toNat with hP
      set Q := ∑ k ∈ Ico s m, gap n k * (chainDeficit₂ kind src tgt p k).toNat with hQ
      set Pc := ∑ k ∈ range s, gap n k * c k with hPc
      set R := ∑ e ∈ univ.filter (fun e => kind e = true), (lab n (joinStep src tgt p e) - N₁)
        with hRd
      set SH := ∑ e ∈ univ.filter (fun e => kind e = true), lab n (joinStep src tgt p e)
        with hSHd
      have hW : twoKindExp kind src tgt N₁ p n = P + Q + 4 * R := by
        rw [hP, hQ, hRd]
        unfold twoKindExp
        rw [← Finset.sum_range_add_sum_Ico _ hs.le]
      have hUs : ∑ k ∈ range s, gap n k * (chainDeficitUV kind src tgt p k).toNat = P + 4 * Pc := by
        rw [hP, hPc, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hDU k]; ring
      have hR : R + N₁ * η = SH := by
        rw [hRd, hSHd, hη_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e he =>
          Nat.sub_add_cancel (hpin e (Finset.mem_filter.mp he).2)
      have hSH : SH = Pc + η * lab n s := by
        have h1 := sum_lab_comp hanti (univ.filter fun e => kind e = true) (joinStep src tgt p)
        simp only [Finset.filter_filter] at h1
        rw [hSHd, hPc, h1, ← Finset.sum_range_add_sum_Ico _ hs.le]
        congr 1
        rw [lab_eq_sum_gap hanti s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := (Finset.mem_Ico.mp hk).1
        have : #{e | kind e = true ∧ joinStep src tgt p e ≤ k} = η := by
          rw [hη_def]
          congr 1
          refine Finset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          exact (joinStep_le_pinStep p h).trans hk'
        rw [this, mul_comm]
      have hη1 : 1 ≤ η := by
        rw [hη_def]
        exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
      have hηt : t ≤ η * t := Nat.le_mul_of_pos_left t hη1
      rw [hW, hUs]
      rw [ht] at hSH
      nlinarith
    · have := hpin e₀ he₀
      rw [hje₀] at this
      exact absurd this hNs
    · positivity
    · exact le_rfl
  · push Not at hη
    have hc0 : ∀ k, #{e | kind e = true ∧ joinStep src tgt p e ≤ k} = 0 := fun k => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e _ h => hη e h.1
    have hD1 : ∀ k < m, 1 ≤ (chainDeficit₂ kind src tgt p k).toNat := fun k hk => by
      have h1 := one_le_chainDeficitUV hne hUV hp hk
      have h2 := hDU k
      rw [hc0] at h2
      omega
    have hzc : zeroCount₂ kind src tgt p = 0 := by
      rw [zeroCount₂, ite_eq_right (by push Not; exact hη), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro k hk h0
      have := hD1 k (Finset.mem_range.mp hk)
      omega
    have hmain := sum_labels_pinned_le m L 0 m le_rfl
      (fun k => (chainDeficit₂ kind src tgt p k).toNat)
      (fun k => (chainDeficit₂ kind src tgt p k).toNat) (fun k hk => hD1 k hk)
    rw [hzc, pow_zero, mul_one]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (hmain.trans (le_of_eq ?_))
    · have hpin : IsPinned kind src tgt N₁ p n := fun e he => absurd he (hη e)
      have hfil : univ.filter (fun e => kind e = true) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e _ => hη e
      unfold twoKindWeight
      rw [ite_eq_left hpin, ite_eq_left (Nat.zero_le _)]
      congr 1
      simp [twoKindExp, hfil, lab_of_le n le_rfl]
    · simp

/-! ### Summing over unbounded labels -/

theorem tsum_ofReal_le_of_labels {F : (Fin m → ℕ) → ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hFa : ∀ n, F n ≠ 0 → ∀ i j : Fin m, i ≤ j → n j ≤ n i) {B : ℝ}
    (hB : ∀ L, ∑ n ∈ labels m L, F n ≤ B) :
    ∑' n, ENNReal.ofReal (F n) ≤ ENNReal.ofReal B := by
  refine tsum_le_of_sum_le' zero_le fun s => ?_
  set L := s.sup fun n => univ.sup n
  calc ∑ n ∈ s, ENNReal.ofReal (F n) ≤ ∑ n ∈ labels m L, ENNReal.ofReal (F n) := by
        refine Finset.sum_le_sum_of_ne_zero fun n hn hne => ?_
        have hF : F n ≠ 0 := fun h => hne (by rw [h, ENNReal.ofReal_zero])
        refine mem_labels.mpr ⟨fun i => ?_, hFa n hF⟩
        exact (Finset.le_sup (f := n) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun n : Fin m → ℕ => univ.sup n) hn)
    _ = ENNReal.ofReal (∑ n ∈ labels m L, F n) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => hF0 n).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB L)

/-! ### Collisions are negligible -/

/-- Configurations with two coinciding points. -/
def collisionSet : Set (V → T4) := {w | ∃ u v, u ≠ v ∧ w u = w v}

omit [Fintype E] in
theorem volume_diag_eq_zero {a b : V} (hab : a ≠ b) :
    volume {w : V → T4 | w a = w b} = 0 := by
  set X := {w : V → T4 | w a = w b}
  have hkey : ∀ ρ : ℝ, 0 < ρ → volume (Set.univ : Set T4) * volume X ≤
      ENNReal.ofReal ((2 * ρ) ^ 4) * volume (Set.univ : Set (V → T4)) := by
    intro ρ hρ
    have h := volume_inter_shift (S := Set.univ) MeasurableSet.univ {b} (fun _ _ => by simp)
      (a := a) (b := b) (by simpa using hab) (Finset.mem_singleton_self b) hρ.le
    rw [Set.univ_inter] at h
    calc volume (Set.univ : Set T4) * volume X
        ≤ volume (Set.univ : Set T4) * volume {w : V → T4 | ‖w a - w b‖ ≤ ρ} := by
          gcongr
          intro w hw
          change w a = w b at hw
          change ‖w a - w b‖ ≤ ρ
          rw [hw, sub_self, norm_zero]
          exact hρ.le
      _ = volume (closedBall (0 : T4) ρ) * volume (Set.univ : Set (V → T4)) := h
      _ ≤ _ := by
          gcongr
          exact volume_closedBall_T4_le _ hρ.le
  have hM : volume (Set.univ : Set (V → T4)) ≠ ⊤ := by
    rw [volume_univ_pi]; exact ENNReal.pow_ne_top volume_univ_T4_ne_top
  have hlim : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ k) ^ 4) *
      volume (Set.univ : Set (V → T4))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (2 * (1 / 2 : ℝ) ^ k) ^ 4) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2).pow 4
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hM)
    simpa using h2
  have h0 : volume (Set.univ : Set T4) * volume X ≤ 0 :=
    ge_of_tendsto' hlim fun k => hkey _ (by positivity)
  rcases mul_eq_zero.mp (le_antisymm h0 zero_le) with h | h
  · exact absurd h volume_univ_T4_ne_zero
  · exact h

omit [Fintype E] in
theorem volume_collisionSet : volume (collisionSet : Set (V → T4)) = 0 := by
  refine measure_mono_null (t := ⋃ q : {q : V × V // q.1 ≠ q.2}, {w : V → T4 | w q.1.1 = w q.1.2})
    ?_ (measure_iUnion_null fun q => volume_diag_eq_zero q.2)
  rintro w ⟨u, v, huv, h⟩
  exact Set.mem_iUnion.mpr ⟨⟨(u, v), huv⟩, h⟩

/-! ### The single-linkage history with exact labels -/

section Cover

variable [Nonempty V]

/-- The exact dyadic labels of the single-linkage radii of `w`. -/
noncomputable def exLabels (w : V → T4) : Fin (Fintype.card V - 1) → ℕ :=
  fun i => exactLabel (slRadius (configDist w) i)

omit [Fintype E] in
theorem slRadius_eq (w : V → T4) (i : Fin (Fintype.card V - 1)) :
    slRadius (configDist w) i =
      ‖w (slChain (configDist w) i).1 - w (slChain (configDist w) i).2‖ := rfl

omit [Fintype E] in
theorem slRadius_pos {w : V → T4} (hw : w ∉ collisionSet) (i : Fin (Fintype.card V - 1)) :
    0 < slRadius (configDist w) i := by
  rw [slRadius_eq]
  have hval := slChain_valid (configDist w) i
  have hne : (slChain (configDist w) i).1 ≠ (slChain (configDist w) i).2 := by
    intro h; apply hval; rw [← h]; exact (isBlockFn_chainCl _ _).mem_self _
  have : w (slChain (configDist w) i).1 ≠ w (slChain (configDist w) i).2 :=
    fun h => hw ⟨_, _, hne, h⟩
  exact norm_pos_iff.mpr (sub_ne_zero.mpr this)

omit [Fintype E] in
theorem exLabels_anti {w : V → T4} (hw : w ∉ collisionSet) :
    ∀ i j : Fin (Fintype.card V - 1), i ≤ j → exLabels w j ≤ exLabels w i :=
  fun i j hij => exactLabel_anti (slRadius_pos hw i) (slRadius_mono _ hij j.isLt)

omit [Fintype E] in
theorem mem_exactSet_slChain {w : V → T4} (hw : w ∉ collisionSet) :
    w ∈ exactSet (slChain (configDist w)) (exLabels w) := by
  intro i
  have hr := slRadius_pos hw i
  refine ⟨?_, fun u v huv => ?_⟩
  · rw [← slRadius_eq]
    exact le_scale_exactLabel hr ((slRadius_eq w i).trans_le (norm_T4_le_pi _))
  · exact (scale_exactLabel_succ_lt hr).trans_le (slRadius_le (configDist w) i huv)

end Cover

/-! ### The main theorem -/

/-- `exactSet p n` if `n` is antitone, `∅` otherwise. -/
def goodSet (p : Fin m → V × V) (n : Fin m → ℕ) : Set (V → T4) :=
  {_w | ∀ i j : Fin m, i ≤ j → n j ≤ n i} ∩ exactSet p n

theorem measurableSet_goodSet (p : Fin m → V × V) (n : Fin m → ℕ) :
    MeasurableSet (goodSet p n) :=
  (MeasurableSet.const _).inter (measurableSet_exactSet p n)

variable (V E) in
/-- The constant of `lintegral_twoKindMajorant_le`. -/
noncomputable def twoKindConst (A : ℝ) : ℝ :=
  #(univ.filter fun p : Fin (Fintype.card V - 1) → V × V => ChainValid p) *
    pcConst₂ (Fintype.card V - 1) (Fintype.card E) A * 2 ^ (Fintype.card V - 1) *
      polyGeomSum (Fintype.card V - 1)

theorem twoKindConst_nonneg {A : ℝ} (hA : 0 < A) : 0 ≤ twoKindConst V E A := by
  unfold twoKindConst
  have := pcConst₂_pos (Fintype.card V - 1) (Fintype.card E) hA
  have := one_le_polyGeomSum (Fintype.card V - 1)
  positivity

variable (kind src tgt)

/-- **Integral of the majorant** (any `ε > 0`, `A > 0`):
`∫ majorant ≤ twoKindConst · (etaCut A ε + 1)^{zmax₂}`. -/
theorem lintegral_twoKindMajorant_le [Nonempty V] (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∫⁻ w, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w) ≤
      ENNReal.ofReal (twoKindConst V E A * ((etaCut A ε : ℝ) + 1) ^ zmax₂ kind src tgt) := by
  set m := Fintype.card V - 1 with hm_def
  have hm : m + 1 = Fintype.card V := card_sub_one_add_one
  set N₁ := etaCut A ε with hN₁
  set VC := (univ : Finset (Fin m → V × V)).filter ChainValid with hVC
  have hC₀0 : 0 ≤ pcConst₂ m (Fintype.card E) A := (pcConst₂_pos _ _ hA).le
  have hS0 : 0 ≤ polyGeomSum m := zero_le_one.trans (one_le_polyGeomSum m)
  set f : (V → T4) → ENNReal := fun w => ENNReal.ofReal (twoKindMajorant kind src tgt A ε w)
    with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (measurable_twoKindMajorant A ε)
  -- almost every configuration lies in the exact set of its single-linkage history
  have hcov : ∀ᵐ w, f w ≤ ∑ p ∈ VC, ∑' n, (goodSet p n).indicator f w := by
    refine ae_iff.mpr (measure_mono_null (fun w hw => ?_) (volume_collisionSet (V := V)))
    by_contra hc
    have hp₀ : slChain (configDist w) ∈ VC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, slChain_valid _⟩
    exact hw (calc f w = (goodSet (slChain (configDist w)) (exLabels w)).indicator f w :=
          (Set.indicator_of_mem (show w ∈ goodSet (slChain (configDist w)) (exLabels w) from
            ⟨exLabels_anti hc, mem_exactSet_slChain hc⟩) f).symm
      _ ≤ ∑' n, (goodSet (slChain (configDist w)) n).indicator f w :=
          le_tsum (fun n => (goodSet (slChain (configDist w)) n).indicator f w) _
      _ ≤ ∑ p ∈ VC, ∑' n, (goodSet p n).indicator f w :=
          Finset.single_le_sum (f := fun p => ∑' n, (goodSet p n).indicator f w)
            (fun _ _ => zero_le) hp₀)
  -- the sum over labels, for a fixed chain
  have hF : ∀ p ∈ VC, ∑' n, ∫⁻ w in goodSet p n, f w ≤ ENNReal.ofReal
      (pcConst₂ m (Fintype.card E) A *
        (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p)) := by
    intro p hp
    have hpv : ChainValid p := (Finset.mem_filter.mp hp).2
    obtain ⟨F, hF_def⟩ : ∃ F : (Fin m → ℕ) → ℝ, ∀ n, F n =
        if (∀ i j : Fin m, i ≤ j → n j ≤ n i) then
          pcConst₂ m (Fintype.card E) A * twoKindWeight kind src tgt N₁ p n else 0 :=
      ⟨fun n => if (∀ i j : Fin m, i ≤ j → n j ≤ n i) then
          pcConst₂ m (Fintype.card E) A * twoKindWeight kind src tgt N₁ p n else 0,
        fun n => rfl⟩
    have hF0 : ∀ n, 0 ≤ F n := fun n => by
      rw [hF_def n]; split_ifs
      · exact mul_nonneg hC₀0 (twoKindWeight_nonneg _ _ _)
      · exact le_rfl
    calc ∑' n, ∫⁻ w in goodSet p n, f w ≤ ∑' n, ENNReal.ofReal (F n) := by
          refine tsum_le_tsum fun n => ?_
          by_cases hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i
          · rw [hF_def n, ite_eq_left hn]
            exact (lintegral_mono_set Set.inter_subset_right).trans
              (setLIntegral_exactSet_twoKind_le hne hIR hpv hm hA hε hn)
          · have hempty : goodSet p n = ∅ :=
              Set.eq_empty_of_forall_notMem fun w hw => hn hw.1
            rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
      _ ≤ _ := by
          refine tsum_ofReal_le_of_labels hF0 (fun n hn => ?_) (fun L => ?_)
          · by_contra h
            exact hn (by rw [hF_def n, ite_eq_right h])
          · calc ∑ n ∈ labels m L, F n = pcConst₂ m (Fintype.card E) A *
                  ∑ n ∈ labels m L, twoKindWeight kind src tgt N₁ p n := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun n hn => by
                    rw [hF_def n, ite_eq_left (mem_labels.mp hn).2]
              _ ≤ _ := mul_le_mul_of_nonneg_left
                  (sum_labels_twoKindWeight_le hne hUV hIR hpv hm N₁ L) hC₀0
  have hpos : ∀ p : Fin m → V × V, 0 ≤ pcConst₂ m (Fintype.card E) A *
      (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p) := fun p =>
    mul_nonneg hC₀0 (mul_nonneg (mul_nonneg (by positivity) hS0) (by positivity))
  calc ∫⁻ w, f w ≤ ∫⁻ w, ∑ p ∈ VC, ∑' n, (goodSet p n).indicator f w := lintegral_mono_ae hcov
    _ = ∑ p ∈ VC, ∑' n, ∫⁻ w in goodSet p n, f w := by
        rw [lintegral_finsetSum _ (fun p _ => Measurable.tsum fun n =>
          hfm.indicator (measurableSet_goodSet p n))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [lintegral_tsum (fun n => (hfm.indicator (measurableSet_goodSet p n)).aemeasurable)]
        exact tsum_congr fun n => lintegral_indicator (measurableSet_goodSet p n) _
    _ ≤ ∑ p ∈ VC, ENNReal.ofReal (pcConst₂ m (Fintype.card E) A *
          (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p)) :=
        Finset.sum_le_sum hF
    _ = ENNReal.ofReal (∑ p ∈ VC, pcConst₂ m (Fintype.card E) A *
          (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p)) :=
        (ENNReal.ofReal_sum_of_nonneg fun p _ => hpos p).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∑ p ∈ VC, pcConst₂ m (Fintype.card E) A *
              (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zeroCount₂ kind src tgt p)
            ≤ ∑ p ∈ VC, pcConst₂ m (Fintype.card E) A *
              (2 ^ m * polyGeomSum m * ((N₁ : ℝ) + 1) ^ zmax₂ kind src tgt) := by
              refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_
                  (zeroCount₂_le_zmax₂ kind src tgt (Finset.mem_filter.mp hp).2))
                  (mul_nonneg (by positivity) hS0)) hC₀0
              exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold twoKindConst; ring

/-- **Integrability of the two-kind majorant** (from (UV) and (IR)), for every `ε > 0`. -/
theorem integrable_twoKindMajorant (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    Integrable (twoKindMajorant kind src tgt A ε) := by
  refine ⟨(measurable_twoKindMajorant A ε).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun w => twoKindMajorant_nonneg hA.le w)]
  rcases isEmpty_or_nonempty V with hV | hV
  · have hE : IsEmpty E := ⟨fun e => hV.false (src e)⟩
    have h1 : ∀ w : V → T4, twoKindMajorant kind src tgt A ε w = 1 := fun w => by
      simp [twoKindMajorant, Finset.univ_eq_empty]
    simp only [h1, ENNReal.ofReal_one, lintegral_const, one_mul]
    rw [volume_univ_pi, Fintype.card_eq_zero, pow_zero]
    exact ENNReal.one_lt_top
  · exact (lintegral_twoKindMajorant_le kind src tgt hne hUV hIR hA hε).trans_lt
      ENNReal.ofReal_lt_top

/-- The integral of the majorant is `≤ C log(1/ε)^{zmax₂}` for `0 < ε ≤ 1/2`. -/
theorem exists_lintegral_twoKindMajorant_le (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∫⁻ w, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w) ≤
        ENNReal.ofReal (C * Real.log (1 / ε) ^ zmax₂ kind src tgt) := by
  have hA0 : 0 < A := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨1, zero_le_one, fun ε hε hε2 => ?_⟩
    have hE : IsEmpty E := ⟨fun e => hV.false (src e)⟩
    have hz : zmax₂ kind src tgt = 0 := by
      have := zmax₂_le kind src tgt
      rw [Fintype.card_eq_zero] at this
      omega
    have h1 : ∀ w : V → T4, twoKindMajorant kind src tgt A ε w = 1 := fun w => by
      simp [twoKindMajorant, Finset.univ_eq_empty]
    calc ∫⁻ w, ENNReal.ofReal (twoKindMajorant kind src tgt A ε w) = ∫⁻ _ : V → T4, 1 := by
          simp only [h1, ENNReal.ofReal_one]
      _ = 1 := by rw [lintegral_const, one_mul, volume_univ_pi, Fintype.card_eq_zero, pow_zero]
      _ ≤ ENNReal.ofReal (1 * Real.log (1 / ε) ^ zmax₂ kind src tgt) := by
          rw [hz, pow_zero, mul_one, ENNReal.ofReal_one]
  · refine ⟨twoKindConst V E A * (5 / Real.log 2) ^ zmax₂ kind src tgt,
      mul_nonneg (twoKindConst_nonneg hA0) (by positivity), fun ε hε hε2 => ?_⟩
    refine (lintegral_twoKindMajorant_le kind src tgt hne hUV hIR hA0 hε).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hcut := etaCut_bound hA hε hε2
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcut _)
      (twoKindConst_nonneg hA0)

/-- **Two-kind multiscale power counting.**  For kernels with
`|K e x| ≤ A ‖x‖⁻²` (G-edges) and `|K e x| ≤ A ε⁻⁴ 1{‖x‖ ≤ A ε}` (η-edges) and `|Φ| ≤ 1`,
`|∫ ∏_e K_e(w (src e) - w (tgt e)) Φ(w) dw| ≤ C log(1/ε)^{zmax₂}` for `0 < ε ≤ 1/2`, with `C`
independent of `ε`, `K`, `Φ`. -/
theorem exists_abs_integral_twoKind_le (hne : ∀ e, src e ≠ tgt e)
    (hUV : ∀ S : Finset V, 2 ≤ #S → 2 * gEdgesIn kind src tgt S < 4 * (#S - 1))
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (K : E → T4 → ℝ) (Φ : (V → T4) → ℝ),
      (∀ e, kind e = false → ∀ x, |K e x| ≤ A * ‖x‖⁻¹ ^ 2) →
      (∀ e, kind e = true → ∀ x,
        |K e x| ≤ A * ε⁻¹ ^ 4 * Set.indicator {y : T4 | ‖y‖ ≤ A * ε} 1 x) →
      (∀ w, |Φ w| ≤ 1) →
      |∫ w : V → T4, (∏ e, K e (w (src e) - w (tgt e))) * Φ w| ≤
        C * Real.log (1 / ε) ^ zmax₂ kind src tgt := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_twoKindMajorant_le kind src tgt hne hUV hIR A hA
  have hA0 : 0 < A := by linarith
  refine ⟨C, fun ε hε hε2 K Φ hKG hKη hΦ => ?_⟩
  have hint := integrable_twoKindMajorant kind src tgt hne hUV hIR hA0 hε
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hmaj : ∫ w, twoKindMajorant kind src tgt A ε w ≤
      C * Real.log (1 / ε) ^ zmax₂ kind src tgt := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => twoKindMajorant_nonneg hA0.le w)
      (measurable_twoKindMajorant A ε).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (pow_nonneg hlog _)) (hC ε hε hε2)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun w => abs_nonneg _) hint
    (Filter.Eventually.of_forall fun w => ?_)).trans hmaj)
  show |(∏ e, K e (w (src e) - w (tgt e))) * Φ w| ≤ twoKindMajorant kind src tgt A ε w
  rw [abs_mul, Finset.abs_prod]
  calc (∏ e, |K e (w (src e) - w (tgt e))|) * |Φ w| ≤
        twoKindMajorant kind src tgt A ε w * 1 := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => ?_) (hΦ w)
          (abs_nonneg _) (twoKindMajorant_nonneg hA0.le w)
        cases hk : kind e
        · exact hKG e hk _
        · exact hKη e hk _
    _ = _ := mul_one _

/-! ### The combinatorial bridge to the η-quotient vertex graph -/

section Bridge

/-- `chainCl` only depends on the steps already performed. -/
theorem chainCl_congr {W : Type*} [DecidableEq W] {m m' : ℕ} (p : Fin m → W × W)
    (p' : Fin m' → W × W) :
    ∀ j, j ≤ m → j ≤ m' → (∀ i (h : i < m) (h' : i < m'), i < j → p ⟨i, h⟩ = p' ⟨i, h'⟩) →
      chainCl p j = chainCl p' j
  | 0, _, _, _ => rfl
  | j + 1, hj, hj', h => by
      rw [chainCl_succ p ⟨j, by omega⟩, chainCl_succ p' ⟨j, by omega⟩,
        chainCl_congr p p' j (by omega) (by omega) (fun i hi hi' hij => h i hi hi' (by omega)),
        h j (by omega) (by omega) (by omega)]

/-- Every partition of `W` with `r` blocks is reached from the singletons by a valid chain of
`|W| - r` merges. -/
theorem exists_chain_of_isBlockFn {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ (n : ℕ) (Q : W → Finset W), IsBlockFn Q → Fintype.card W = #(univ.image Q) + n →
      ∃ q : Fin n → W × W, ChainValid q ∧ chainCl q n = Q
  | 0, Q, hQ, hcard => by
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      funext x
      show ({x} : Finset W) = Q x
      by_contra hx
      have h2 : 2 ≤ #(Q x) := by
        obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Q x, y ≠ x := by
          by_contra h
          push Not at h
          exact hx ((Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ.mem_self x, h⟩).symm)
        exact Finset.one_lt_card.mpr ⟨x, hQ.mem_self x, y, hy, hyx.symm⟩
      have hsum := hQ.sum_card_image
      have h1 : ∑ B ∈ univ.image Q, #B = ∑ B ∈ univ.image Q, (#B - 1) + #(univ.image Q) := by
        rw [Finset.card_eq_sum_ones (univ.image Q), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
        have := (hQ.nonempty u).card_pos
        omega
      have h3 : #(Q x) - 1 ≤ ∑ B ∈ univ.image Q, (#B - 1) :=
        Finset.single_le_sum (f := fun B => #B - 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_image_of_mem Q (Finset.mem_univ x))
      omega
  | n + 1, Q, hQ, hcard => by
      obtain ⟨x, y, hy, hyx⟩ : ∃ x y, y ∈ Q x ∧ y ≠ x := by
        by_contra h
        push Not at h
        have hsing : ∀ z, Q z = {z} := fun z =>
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ.mem_self z, h z⟩
        have : #(univ.image Q) = Fintype.card W := by
          rw [show Q = fun z => ({z} : Finset W) from funext hsing,
            Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
        omega
      set Q' : W → Finset W := fun z => if z = x then {x} else (Q z).erase x with hQ'
      have hQ'x : Q' x = {x} := by simp [hQ']
      have hQ'z : ∀ z, z ≠ x → Q' z = (Q z).erase x := fun z hz => by simp [hQ', hz]
      have hQ'b : IsBlockFn Q' := by
        constructor
        · intro z
          by_cases hz : z = x
          · rw [hz, hQ'x]; exact Finset.mem_singleton_self x
          · rw [hQ'z z hz]; exact Finset.mem_erase.mpr ⟨hz, hQ.mem_self z⟩
        · intro u v huv
          by_cases hv : v = x
          · rw [hv, hQ'x] at huv ⊢; rw [Finset.mem_singleton.mp huv, hQ'x]
          · rw [hQ'z v hv] at huv
            obtain ⟨hux, hu⟩ := Finset.mem_erase.mp huv
            rw [hQ'z u hux, hQ'z v hv, hQ.eq_of_mem hu]
      have hmerge : mergeCl Q' x y = Q := by
        have hyQ : Q y = Q x := hQ.eq_of_mem hy
        have hunion : Q' x ∪ Q' y = Q x := by
          rw [hQ'x, hQ'z y hyx, hyQ, ← Finset.insert_eq, Finset.insert_erase (hQ.mem_self x)]
        funext z
        unfold mergeCl
        rw [hunion]
        by_cases hz : z ∈ Q x
        · rw [ite_eq_left hz, hQ.eq_of_mem hz]
        · rw [ite_eq_right hz]
          have hzx : z ≠ x := fun h => hz (h ▸ hQ.mem_self x)
          rw [hQ'z z hzx]
          refine Finset.erase_eq_of_notMem fun hxz => hz ?_
          rw [hQ.eq_of_mem hxz]; exact hQ.mem_self z
      have hcard' : Fintype.card W = #(univ.image Q') + n := by
        have hne' : Q' x ≠ Q' y := by
          rw [hQ'x, hQ'z y hyx]
          intro h
          have : y ∈ ({x} : Finset W) := by rw [h]; exact Finset.mem_erase.mpr ⟨hyx, hQ.mem_self y⟩
          exact hyx (Finset.mem_singleton.mp this)
        have h := hQ'b.card_image_merge hne'
        rw [hmerge] at h
        omega
      obtain ⟨q', hq', hq'Q⟩ := exists_chain_of_isBlockFn n Q' hQ'b hcard'
      let q : Fin (n + 1) → W × W := fun j => if h : (j : ℕ) < n then q' ⟨j, h⟩ else (x, y)
      have hcong : ∀ j, j ≤ n → chainCl q j = chainCl q' j := fun j hj =>
        chainCl_congr q q' j (by omega) hj fun i hi hi' _ => by
          show (if h : i < n then q' ⟨i, h⟩ else (x, y)) = q' ⟨i, hi'⟩
          exact dite_eq_left hi'
      have hlast : q ⟨n, by omega⟩ = (x, y) := by
        show (if h : n < n then q' ⟨n, h⟩ else (x, y)) = (x, y)
        exact dite_eq_right (lt_irrefl n)
      refine ⟨q, fun j => ?_, ?_⟩
      · by_cases hj : (j : ℕ) < n
        · have h1 : q j = q' ⟨j, hj⟩ := dite_eq_left hj
          rw [h1, hcong j hj.le]
          exact hq' ⟨j, hj⟩
        · have hjn : j = ⟨n, by omega⟩ := Fin.ext (by have := j.isLt; simp only; omega)
          rw [hjn, hlast]
          show y ∉ chainCl q n x
          rw [hcong n le_rfl, hq'Q, hQ'x]
          exact fun h => hyx (Finset.mem_singleton.mp h)
      · rw [chainCl_succ q ⟨n, by omega⟩, hcong n le_rfl, hq'Q, hlast]
        exact hmerge

variable [DecidableEq E] {kind src tgt} {π : V → EtaEdge kind}

variable (src) in
/-- The partition of the η-edges induced by a block function `c` on `V`. -/
def imgCl (π : V → EtaEdge kind) (c : V → Finset V) : EtaEdge kind → Finset (EtaEdge kind) :=
  fun x => (c (src x.1)).image π

section

variable (hπ : ∀ v (x : EtaEdge kind), π v = x ↔ (src x.1 = v ∨ tgt x.1 = v))
include hπ

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem eta_src_eq (x : EtaEdge kind) : π (src x.1) = x := (hπ _ x).mpr (Or.inl rfl)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem eta_tgt_eq (x : EtaEdge kind) : π (tgt x.1) = x := (hπ _ x).mpr (Or.inr rfl)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem blk_src_eq {c : V → Finset V} (hc : IsBlockFn c)
    (hcl : ∀ x : EtaEdge kind, tgt x.1 ∈ c (src x.1)) (v : V) : c (src (π v).1) = c v := by
  rcases (hπ v (π v)).mp rfl with h | h
  · rw [h]
  · calc c (src (π v).1) = c (tgt (π v).1) := (hc.eq_of_mem (hcl (π v))).symm
      _ = c v := by rw [h]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mem_image_eta_iff {c : V → Finset V} (hc : IsBlockFn c)
    (hcl : ∀ x : EtaEdge kind, tgt x.1 ∈ c (src x.1)) (v y : V) :
    π y ∈ (c v).image π ↔ y ∈ c v := by
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
    have h1 := blk_src_eq hπ hc hcl z
    have h2 := blk_src_eq hπ hc hcl y
    rw [hzy] at h1
    have : c y = c v := h2.symm.trans (h1.trans (hc.eq_of_mem hz))
    rw [← this]
    exact hc.mem_self y
  · exact fun h => Finset.mem_image_of_mem π h

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem isBlockFn_imgCl {c : V → Finset V} (hc : IsBlockFn c)
    (hcl : ∀ x : EtaEdge kind, tgt x.1 ∈ c (src x.1)) : IsBlockFn (imgCl src π c) := by
  constructor
  · intro x
    show x ∈ (c (src x.1)).image π
    have h := Finset.mem_image_of_mem π (hc.mem_self (src x.1))
    rwa [eta_src_eq hπ x] at h
  · intro x y hxy
    change x ∈ (c (src y.1)).image π at hxy
    rw [← eta_src_eq hπ x, mem_image_eta_iff hπ hc hcl] at hxy
    show (c (src x.1)).image π = (c (src y.1)).image π
    rw [hc.eq_of_mem hxy]

omit [Fintype V] [Fintype E] in
theorem imgCl_merge {c : V → Finset V} (hc : IsBlockFn c)
    (hcl : ∀ x : EtaEdge kind, tgt x.1 ∈ c (src x.1)) (a b : V) :
    imgCl src π (mergeCl c a b) = mergeCl (imgCl src π c) (π a) (π b) := by
  have hA : imgCl src π c (π a) = (c a).image π := by
    show (c (src (π a).1)).image π = _; rw [blk_src_eq hπ hc hcl a]
  have hB : imgCl src π c (π b) = (c b).image π := by
    show (c (src (π b).1)).image π = _; rw [blk_src_eq hπ hc hcl b]
  have hmem : ∀ (x : EtaEdge kind) (u : V), x ∈ (c u).image π ↔ src x.1 ∈ c u := fun x u => by
    have := mem_image_eta_iff hπ hc hcl u (src x.1)
    rwa [eta_src_eq hπ x] at this
  funext x
  show (mergeCl c a b (src x.1)).image π = mergeCl (imgCl src π c) (π a) (π b) x
  unfold mergeCl
  rw [hA, hB]
  by_cases h : src x.1 ∈ c a ∪ c b
  · have h' : x ∈ (c a).image π ∪ (c b).image π := by
      rw [Finset.mem_union, hmem, hmem]; exact Finset.mem_union.mp h
    rw [ite_eq_left h, ite_eq_left h', Finset.image_union]
  · have h' : x ∉ (c a).image π ∪ (c b).image π := by
      rw [Finset.mem_union, hmem, hmem]; exact fun h'' => h (Finset.mem_union.mpr h'')
    rw [ite_eq_right h, ite_eq_right h']
    rfl

omit [Fintype V] in
/-- The slot deficit of a union `B` of η-pairs equals the vertex deficit of its image:
`4 (2b - 1) - 2 G - 4 b = 4 (b - 1) - 2 G`. -/
theorem deficit_image_eq (hne : ∀ e, src e ≠ tgt e) {B : Finset V}
    (hB : ∀ y, π y ∈ B.image π → y ∈ B) :
    deficit (fun e : GEdge kind => π (src e.1)) (fun e : GEdge kind => π (tgt e.1))
      (B.image π) = deficit₂ kind src tgt B := by
  have h1 : #B = 2 * #(B.image π) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := B.image π)
      (fun y hy => Finset.mem_image_of_mem π hy), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs : src x.1 ∈ B := hB _ (by rw [eta_src_eq hπ x]; exact hx)
    have ht : tgt x.1 ∈ B := hB _ (by rw [eta_tgt_eq hπ x]; exact hx)
    have : B.filter (fun y => π y = x) = {src x.1, tgt x.1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hπ y x]
      constructor
      · rintro ⟨-, h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact ⟨h ▸ hs, Or.inl h.symm⟩
        · exact ⟨h ▸ ht, Or.inr h.symm⟩
    rw [this, Finset.card_pair (hne x.1)]
  have h2 : etaEdgesIn kind src tgt B = #(B.image π) := by
    unfold etaEdgesIn edgesIn
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, -⟩; rw [← eta_src_eq hπ x]; exact Finset.mem_image_of_mem π hs
    · intro hx
      exact ⟨hB _ (by rw [eta_src_eq hπ x]; exact hx), hB _ (by rw [eta_tgt_eq hπ x]; exact hx)⟩
  have h3 : edgesIn (fun e : GEdge kind => π (src e.1)) (fun e : GEdge kind => π (tgt e.1))
      (B.image π) = gEdgesIn kind src tgt B := by
    unfold gEdgesIn edgesIn
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hB _ h1, hB _ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_image_of_mem π h1, Finset.mem_image_of_mem π h2⟩
  unfold deficit deficit₂
  rw [h1, h2, h3]
  push_cast
  ring

/-- **Bridge** (per chain): the two-kind zero count of a valid slot chain is at most `zmax` of
the vertex graph whose vertices are the η-edges and whose edges are the images of the
G-edges. -/
theorem zeroCount₂_le_zmax_etaGraph (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1))
    {p : Fin (Fintype.card V - 1) → V × V} (hp : ChainValid p) :
    zeroCount₂ kind src tgt p ≤
      zmax (fun e : GEdge kind => π (src e.1)) (fun e : GEdge kind => π (tgt e.1)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 := zeroCount₂_le kind src tgt p
    have : Fintype.card V - 1 = 0 := by rw [Fintype.card_eq_zero]
    omega
  have hm : (Fintype.card V - 1) + 1 = Fintype.card V := card_sub_one_add_one
  have : Nonempty (EtaEdge kind) := ⟨π hV.some⟩
  have hη : ∃ e, kind e = true := ⟨(π hV.some).1, (π hV.some).2⟩
  set s := pinStep kind src tgt p with hs_def
  have hs : s < (Fintype.card V - 1) := pinStep_lt hne hp hm hη
  have hcl : ∀ k, s + 1 ≤ k → ∀ x : EtaEdge kind, tgt x.1 ∈ chainCl p k (src x.1) :=
    fun k hk x => chainCl_mono p hk _ ((joinStep_le_iff hp hm x.1 s).mp (joinStep_le_pinStep p x.2))
  have hcB : ∀ k, IsBlockFn (chainCl p k) := isBlockFn_chainCl p
  set X := #{k ∈ Ico (s + 1) (Fintype.card V - 1) | chainDeficit₂ kind src tgt p k = 0} with hX_def
  have hX : zeroCount₂ kind src tgt p ≤ X := by
    rw [zeroCount₂, ite_eq_left hη, ← hs_def]
    have hsub : {k ∈ Ico s (Fintype.card V - 1) | chainDeficit₂ kind src tgt p k = 0} ⊆
        insert s {k ∈ Ico (s + 1) (Fintype.card V - 1) | chainDeficit₂ kind src tgt p k = 0} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert] at hk ⊢
      by_cases hks : k = s
      · exact Or.inl hks
      · exact Or.inr ⟨⟨by omega, hk.1.2⟩, hk.2⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  suffices h : ∃ (L : ℕ) (q : Fin L → EtaEdge kind × EtaEdge kind), ChainValid q ∧
      L + 1 = Fintype.card (EtaEdge kind) ∧
      X ≤ zeroCount (fun e : GEdge kind => π (src e.1)) (fun e : GEdge kind => π (tgt e.1)) q by
    obtain ⟨L, q, hq, hL, hXq⟩ := h
    obtain rfl : L = Fintype.card (EtaEdge kind) - 1 := by omega
    exact hX.trans (hXq.trans (zeroCount_le_zmax _ _ hq))
  -- phase 1: from the singletons to the image of `P_{s+1}`
  set Q := imgCl src π (chainCl p (s + 1)) with hQ_def
  have hQ : IsBlockFn Q := isBlockFn_imgCl hπ (hcB _) (hcl _ le_rfl)
  set n₁ := Fintype.card (EtaEdge kind) - #(univ.image Q) with hn₁_def
  have hn₁ : Fintype.card (EtaEdge kind) = #(univ.image Q) + n₁ := by
    have : #(univ.image Q) ≤ Fintype.card (EtaEdge kind) :=
      Finset.card_image_le.trans Finset.card_univ.le
    omega
  obtain ⟨q₁, hq₁, hq₁Q⟩ := exists_chain_of_isBlockFn n₁ Q hQ hn₁
  -- phase 2: the images of the slot steps `s + 1, …, (Fintype.card V - 1) - 1`
  set T := (Fintype.card V - 1) - s - 1 with hT
  have hidx : ∀ j : ℕ, j < n₁ + T → ¬ j < n₁ → s + 1 + (j - n₁) < (Fintype.card V - 1) := fun j h1 h2 => by omega
  let q : Fin (n₁ + T) → EtaEdge kind × EtaEdge kind := fun j =>
    if h : (j : ℕ) < n₁ then q₁ ⟨j, h⟩ else
      (π (p ⟨s + 1 + (j - n₁), hidx j j.isLt h⟩).1, π (p ⟨s + 1 + (j - n₁), hidx j j.isLt h⟩).2)
  have hq_lo : ∀ (j : Fin (n₁ + T)) (h : (j : ℕ) < n₁), q j = q₁ ⟨j, h⟩ :=
    fun j h => dite_eq_left h
  have hq_hi : ∀ (j : Fin (n₁ + T)) (t : ℕ) (ht : (j : ℕ) = n₁ + t) (hlt : s + 1 + t < (Fintype.card V - 1)),
      q j = (π (p ⟨s + 1 + t, hlt⟩).1, π (p ⟨s + 1 + t, hlt⟩).2) := by
    intro j t ht hlt
    have h : ¬ (j : ℕ) < n₁ := by omega
    have e : (⟨s + 1 + ((j : ℕ) - n₁), hidx j j.isLt h⟩ : Fin (Fintype.card V - 1)) = ⟨s + 1 + t, hlt⟩ :=
      Fin.ext (by simp only; omega)
    show (if h : (j : ℕ) < n₁ then q₁ ⟨j, h⟩ else
      (π (p ⟨s + 1 + (j - n₁), hidx j j.isLt h⟩).1,
        π (p ⟨s + 1 + (j - n₁), hidx j j.isLt h⟩).2)) = _
    rw [dite_eq_right h, e]
  have hcong : ∀ j, j ≤ n₁ → chainCl q j = chainCl q₁ j := fun j hj =>
    chainCl_congr q q₁ j (by omega) hj fun i hi hi' _ => hq_lo ⟨i, hi⟩ hi'
  have hA : ∀ t, t ≤ T → chainCl q (n₁ + t) = imgCl src π (chainCl p (s + 1 + t)) := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.add_zero, Nat.add_zero, hcong n₁ le_rfl, hq₁Q]
    | succ t ih =>
      intro ht
      have hlt : n₁ + t < n₁ + T := by omega
      have hlt' : s + 1 + t < (Fintype.card V - 1) := by omega
      show chainCl q (n₁ + t + 1) = imgCl src π (chainCl p (s + 1 + t + 1))
      rw [chainCl_succ q ⟨n₁ + t, hlt⟩, chainCl_succ p ⟨s + 1 + t, hlt'⟩, ih (by omega),
        hq_hi ⟨n₁ + t, hlt⟩ t rfl hlt',
        imgCl_merge hπ (hcB _) (hcl _ (show s + 1 ≤ s + 1 + t by omega))]
  have hqv : ChainValid q := by
    intro j
    by_cases hj : (j : ℕ) < n₁
    · rw [hq_lo j hj, hcong j hj.le]
      exact hq₁ ⟨j, hj⟩
    · obtain ⟨t, ht⟩ : ∃ t, (j : ℕ) = n₁ + t := ⟨j - n₁, by omega⟩
      have htT : t ≤ T := by have := j.isLt; omega
      have hlt' : s + 1 + t < (Fintype.card V - 1) := by omega
      rw [hq_hi j t ht hlt', ht, hA t htT]
      show π (p ⟨s + 1 + t, hlt'⟩).2 ∉ (chainCl p (s + 1 + t)
        (src (π (p ⟨s + 1 + t, hlt'⟩).1).1)).image π
      rw [blk_src_eq hπ (hcB _) (hcl _ (by omega)), mem_image_eta_iff hπ (hcB _) (hcl _ (by omega))]
      exact hp ⟨s + 1 + t, hlt'⟩
  -- the final partition is `{univ}`
  have hfin : ∀ x y : EtaEdge kind, y ∈ chainCl q (n₁ + T) x := by
    intro x y
    rw [hA T le_rfl]
    have : src y.1 ∈ chainCl p (s + 1 + T) (src x.1) := mem_chainCl_last hp hm (by omega) _ _
    show y ∈ (chainCl p (s + 1 + T) (src x.1)).image π
    rw [← eta_src_eq hπ y]
    exact Finset.mem_image_of_mem π this
  have hL : n₁ + T + 1 = Fintype.card (EtaEdge kind) := by
    have h := card_chainCl hqv (n₁ + T) le_rfl
    have himg : univ.image (chainCl q (n₁ + T)) = {univ} := by
      have : chainCl q (n₁ + T) = fun _ => univ := funext fun x => Finset.eq_univ_of_forall (hfin x)
      rw [this]
      exact Finset.image_const Finset.univ_nonempty _
    rw [himg, Finset.card_singleton] at h
    omega
  refine ⟨n₁ + T, q, hqv, hL, ?_⟩
  -- the zero steps `k ∈ [s + 1, (Fintype.card V - 1))` of the slot chain are zero steps of `q`
  unfold zeroCount
  refine Finset.card_le_card_of_injOn (fun k => n₁ + (k - s - 1)) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, fun B hB => ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB
    have ht : n₁ + (k - s - 1) + 1 = n₁ + (k - s) := by omega
    rw [ht, hA (k - s) (by omega), show s + 1 + (k - s) = k + 1 by omega]
    show deficit _ _ ((chainCl p (k + 1) (src x.1)).image π) = 0
    rw [deficit_image_eq hπ hne fun y hy =>
      (mem_image_eta_iff hπ (hcB _) (hcl _ (by omega)) _ _).mp hy]
    have hsum := hk.2
    unfold chainDeficit₂ at hsum
    refine (Finset.sum_eq_zero_iff_of_nonneg (fun B hB => ?_)).mp hsum _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
    exact deficit₂_nonneg hne hIR ((hcB _).nonempty u)
  · simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hk hk'
    simp only at h
    omega

/-- **Bridge**: `zmax₂ ≤ zmax` of the η-quotient vertex graph.  Here the η-edges form a
perfect matching of `V` (`π v` is the unique η-edge containing `v`); the vertex graph has the
η-edges as vertices and the images of the G-edges as edges. -/
theorem zmax₂_le_zmax_etaGraph (hne : ∀ e, src e ≠ tgt e)
    (hIR : ∀ S : Finset V, 2 ≤ #S →
      2 * gEdgesIn kind src tgt S + 4 * etaEdgesIn kind src tgt S ≤ 4 * (#S - 1)) :
    zmax₂ kind src tgt ≤
      zmax (fun e : GEdge kind => π (src e.1)) (fun e : GEdge kind => π (tgt e.1)) :=
  Finset.sup_le fun _ hp => zeroCount₂_le_zmax_etaGraph hπ hne hIR (Finset.mem_filter.mp hp).2

end

end Bridge

end

end Anderson4D.Prop36
