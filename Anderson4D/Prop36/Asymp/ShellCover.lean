module

public import Anderson4D.Prop36.Asymp.ModelMass
public import Anderson4D.Prop36.Asymp.ClusterDiameter
public import Anderson4D.Prop36.Asymp.SectorReduction

@[expose] public section

/-!
# Coverage of the separated linkage data by merge shells

At each linkage step the two anchors belong to distinct old blocks and
the same new block. This bounds their distance above and below in terms
of the linkage scale, so only a fixed number of dyadic levels is lost.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

lemma scale_add (k j : ℕ) : scale (k + j) = scale k * (1 / 2) ^ j := by
  rw [scale, scale, pow_add, mul_assoc]

lemma exists_scale_shift {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k, C * scale (k + K) ≤ scale k := by
  obtain ⟨j, hj⟩ := exists_scale_succ_lt (div_pos Real.pi_pos hC)
  have hb : C * (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    rw [scale, lt_div_iff₀ hC] at hj
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith
  refine ⟨j + 1, fun k => ?_⟩
  rw [scale_add, mul_left_comm]
  exact mul_le_of_le_one_right (scale_pos _).le hb

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) [Nonempty (Slot m)]
  {d : ℕ} {p : Fin d → Slot m × Slot m} {n : Fin d → ℕ} {w : Slot m → T4}

lemma linkage_point (p : Fin d → Slot m × Slot m) (s k : ℕ)
    (hk : k + s ≤ d) (i : Fin s) (j : Fin d) (hj : j.val = k + i.val) :
    mergePoint (linkageMerges Γ p s k) i =
      mergeEnds s(chainCl p j (p j).1 ∩ Γ.vertices, chainCl p j (p j).2 ∩ Γ.vertices) := by
  induction s generalizing k with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    rw [linkageMerges, dite_eq_left (by omega : k < d)]
    cases i using Fin.cases with
    | zero =>
      have h : j = ⟨k, by omega⟩ := Fin.ext hj
      exact congrArg (fun i : Fin d => mergeEnds s(chainCl p i (p i).1 ∩ Γ.vertices,
        chainCl p i (p i).2 ∩ Γ.vertices)) h.symm
    | succ i => exact ih (k + 1) (by omega) i (by rw [hj, Fin.val_succ]; omega)

lemma linkage_ends (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m))
    (j : Fin d) (hj : slotPin Γ p < j.val) :
    let e := mergeEnds s(chainCl p j (p j).1 ∩ Γ.vertices, chainCl p j (p j).2 ∩ Γ.vertices)
    e.2 ∉ chainCl p j e.1 ∧ e.2 ∈ chainCl p (j.val + 1) e.1 := by
  let c := chainCl p j
  let a := (p j).1
  let b := (p j).2
  have hc : IsBlockFn c := isBlockFn_chainCl p j
  have hn (x : Slot m) : (c x ∩ Γ.vertices).Nonempty :=
    ⟨_, ((closed_of_pin Γ hp hd hj x).mem_project x).mpr (hc.mem_self _)⟩
  have aux {x y} (hx : x ∈ c a) (hy : y ∈ c b) :
      y ∉ c x ∧ y ∈ chainCl p (j.val + 1) x := by
    refine ⟨fun h => hp.ne j ((hc.eq_of_mem hx).symm.trans
      ((hc.eq_of_mem h).symm.trans (hc.eq_of_mem hy))), ?_⟩
    rw [chainCl_succ, mergeCl, ite_eq_left (mem_union_left _ hx)]
    exact mem_union_right _ hy
  let z := s(c a ∩ Γ.vertices, c b ∩ Γ.vertices)
  change (mergeEnds z).2 ∉ c (mergeEnds z).1 ∧
    (mergeEnds z).2 ∈ chainCl p (j.val + 1) (mergeEnds z).1
  unfold mergeEnds
  rcases Sym2.eq_iff.mp (orientMerge_spec z) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]
    exact aux (mem_inter.mp (blockAnchor_mem (hn a))).1 (mem_inter.mp (blockAnchor_mem (hn b))).1
  · simp only [h1, h2]
    rw [hc.mem_comm, (isBlockFn_chainCl p (j.val + 1)).mem_comm]
    exact aux (mem_inter.mp (blockAnchor_mem (hn a))).1 (mem_inter.mp (blockAnchor_mem (hn b))).1

theorem mergeVec_label (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m))
    (hw : w ∈ goodSet p n) {s k K : ℕ} (hk : slotPin Γ p < k) (hs : k + s ≤ d)
    (hK : ∀ t, 2 * 3 ^ d * scale (t + K) ≤ scale t)
    (i : Fin s) (j : Fin d) (hj : j.val = k + i.val) (hn : K ≤ n j) :
    let z := mergeVec s (linkageMerges Γ p s k) w i
    let b := exactLabel (radius z)
    b ≤ n j ∧ n j ≤ b + K ∧ z ∈ poleShell b := by
  let z := mergeVec s (linkageMerges Γ p s k) w i
  have hr : scale (n j + 1) < radius z ∧ radius z ≤ 2 * 3 ^ d * scale (n j) := by
    obtain ⟨hne, hin⟩ := linkage_ends Γ hp hd j (by omega)
    have hu := exactSet_diameter hw j _ _ hin
    rw [dist_eq_norm] at hu
    unfold z mergeVec
    rw [linkage_point Γ p s k hs i j hj]
    refine ⟨((hw.2 j).2 _ _ hne).trans_le (norm_le_radius _), ?_⟩
    rw [mul_assoc]
    exact (radius_le_two_norm _).trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt)
        (scale_pos _).le)) two_pos.le)
  have hz := (scale_pos _).trans hr.1
  let b := exactLabel (radius z)
  have hb : scale (b + 1) < radius z := scale_exactLabel_succ_lt hz
  have hle : n j ≤ b + K := by
    by_contra! h
    exact hb.not_ge (hr.2.trans ((mul_le_mul_of_nonneg_left
      (scale_anti (show b + 1 + K ≤ n j by omega)) (by positivity)).trans (hK _)))
  have hπ : radius z ≤ Real.pi := by
    have h0 := hK 0
    rw [Nat.zero_add, show scale 0 = Real.pi by simp [scale]] at h0
    exact hr.2.trans ((mul_le_mul_of_nonneg_left (scale_anti hn) (by positivity)).trans h0)
  exact ⟨exactLabel_le hr.1, hle, hb, le_scale_exactLabel hz hπ⟩

omit [Nonempty (Slot m)] in
lemma separated_labels (hw : w ∈ goodSet p n) {N Δ : ℕ} (hb : ¬ BadLabels Γ N Δ p n)
    (k : ℕ) (hk : slotPin Γ p ≤ k) (hkd : k < d) :
    Δ < lab n k ∧ ∀ j : Fin d, k < j.val →
      n j + Δ < lab n k ∧ (k = slotPin Γ p → n j + Δ < N) := by
  have hg : ¬ ShortGap N Δ (slotPin Γ p) k n :=
    fun h => hb (Or.inr ⟨k, mem_Ico.mpr ⟨hk, hkd⟩, h⟩)
  rw [ShortGap, gap] at hg
  refine ⟨by omega, fun j hj => ?_⟩
  have h := hw.1 ⟨k + 1, by omega⟩ j hj
  rw [← lab_coe n (⟨k + 1, by omega⟩ : Fin d)] at h
  change n j ≤ lab n (k + 1) at h
  constructor
  · omega
  · intro he
    rw [he] at hg h
    omega

theorem linkage_shell (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m))
    (hw : w ∈ goodSet p n) {N Δ K : ℕ}
    (hK : ∀ t, 2 * 3 ^ d * scale (t + K) ≤ scale t)
    (hb : ¬ BadLabels Γ N (Δ + K) p n) (hv : 2 ≤ Γ.vertices.card) :
    w ∈ mergeShell Γ (linkageMerges Γ p (Γ.vertices.card - 1) Γ.vertices.card) N Δ := by
  have hz : Γ.vertices.card - 1 ≤ slotZeros Γ p :=
    le_of_not_gt fun h => hb (Or.inl h)
  have he := (slotZeros_maximal Γ hp hd hv hz).1
  have := twice_card_vertices Γ
  let s := Γ.vertices.card - 1
  let k := Γ.vertices.card
  have hk : slotPin Γ p < k := by unfold k; omega
  have hs : k + s ≤ d := by unfold k s; omega
  let j : Fin s → Fin d := fun i => ⟨k + i.val, by omega⟩
  have hj (i : Fin s) : slotPin Γ p < (j i).val := hk.trans_le (Nat.le_add_right _ _)
  have hl (i : Fin s) := separated_labels Γ hw hb _ (hj i).le (j i).isLt
  simp only [lab_coe] at hl
  let z := mergeVec s (linkageMerges Γ p s k) w
  let b := fun i => exactLabel (radius (z i))
  have hh (i : Fin s) : b i ≤ n (j i) ∧ n (j i) ≤ b i + K ∧ z i ∈ poleShell (b i) :=
    mergeVec_label Γ hp hd hw hk hs hK i (j i) rfl (by have := (hl i).1; omega)
  apply mem_shellModel_iff.mpr
  refine ⟨b, fun i => ?_, fun i i' hii => ?_, fun i => (hh i).2.2⟩
  · have ht := ((separated_labels Γ hw hb _ le_rfl (slotPin_bounds Γ hp hd).2).2
      (j i) (hj i)).2 rfl
    have := (hl i).1
    have := hh i
    omega
  · have ht := ((hl i).2 (j i') (Nat.add_lt_add_left hii k)).1
    have := hh i
    have := hh i'
    omega

/-- For a fixed history we only need to cover points in its own region. -/
theorem coversCritical_mergeShell (hΓ : Γ.Admissible) (hv : 2 ≤ Γ.vertices.card) (ρ : SmoothCutoff)
    (Δ : ℕ) {l : List (BlockMerge m)} (hl : l ∈ rankedMerges Γ) :
    ∃ Δ' : ℕ, ∀ A ε : ℝ, CoversCritical Γ ρ A ε Δ'
      (mergeShell Γ l (etaCut A ε) Δ ∪ (historyRegion Γ Γ.singletonPartition l)ᶜ) := by
  let d := Fintype.card (Slot m) - 1
  obtain ⟨K, hK⟩ := exists_scale_shift (show 0 < (2 : ℝ) * 3 ^ d by positivity)
  refine ⟨Δ + K, fun A ε w hw _ hb => ?_⟩
  by_cases hr : w ∈ historyRegion Γ Γ.singletonPartition l
  · left
    let p := slChain (configDist w)
    let n := exLabels w
    have hd : d + 1 = Fintype.card (Slot m) := card_sub_one_add_one
    have hp : ChainValid p := slChain_valid _
    have hg : w ∈ goodSet p n := ⟨exLabels_anti hw, mem_exactSet_slChain hw⟩
    have hz : Γ.vertices.card - 1 ≤ slotZeros Γ p :=
      le_of_not_gt fun h => hb (Or.inl h)
    have he := (slotZeros_maximal Γ hp hd hv hz).1
    have := twice_card_vertices Γ
    have hgap (i j : Fin d) (hi : slotPin Γ p < i.val) (hj : j.val = i.val + 1) :
        n j < n i := by
      have h := ((separated_labels Γ hg hb _ hi.le i.isLt).2 j (by omega)).1
      rw [lab_coe] at h
      omega
    have hreg := mem_historyRegion_of_exactSet Γ hp hd hg.2 hgap (Γ.vertices.card - 1)
      Γ.vertices.card (by omega) (by omega)
    rw [← he, vertexPartition_at_pin Γ hp hd he, he] at hreg
    have heq := historyRegion_unique Γ (l := l) (t := linkageMerges Γ p
      (Γ.vertices.card - 1) Γ.vertices.card) (by
        rw [mergeLists_length Γ hl]
        exact (mergeLists_length Γ (linkageMerges_mem_rankedMerges Γ hΓ hp hd hz)).symm) hr hreg
    rw [heq]
    exact linkage_shell Γ hp hd hg hK hb hv
  · exact Or.inr hr

end Anderson4D.Prop36
