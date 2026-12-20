module

public import Anderson4D.Prop36.Asymp.BadLabels

@[expose] public section

/-!
# Power counting on the union of bad sectors

Take the countable union of the exact compatible sets with a low zero count
or a short gap. Single linkage need not be measurable. Every collision-free
configuration with bad single-linkage data lies in this measurable cover.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) {d : ℕ}
  {p : Fin d → Slot m × Slot m}

abbrev slotMajorant := twoKindMajorant (slotKind Γ) (slotSrc Γ) (slotTgt Γ)

/-- A cell of the bad-sector cover. -/
def badCell (N Δ : ℕ) (p : Fin d → Slot m × Slot m) (n : Fin d → ℕ) : Set (Slot m → T4) :=
  if BadLabels Γ N Δ p n then goodSet p n else ∅

lemma measurableSet_badCell (N Δ : ℕ) (p : Fin d → Slot m × Slot m) (n : Fin d → ℕ) :
    MeasurableSet (badCell Γ N Δ p n) := by
  rw [badCell]
  split
  · exact measurableSet_goodSet _ _
  · exact MeasurableSet.empty

theorem tsum_badCell_le (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hd : d + 1 = Fintype.card (Slot m)) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (Δ : ℕ) :
    ∑' n, ∫⁻ w in badCell Γ (etaCut A ε) Δ p n, ENNReal.ofReal (slotMajorant Γ A ε w) ≤
      ENNReal.ofReal (pcConst₂ d (Fintype.card (SlotEdge Γ)) A *
        (badLabelConst d Δ * ((etaCut A ε : ℝ) + 1) ^ (Γ.vertices.card - 2))) := by
  let N := etaCut A ε
  let C := pcConst₂ d (Fintype.card (SlotEdge Γ)) A
  have hC : 0 ≤ C := (pcConst₂_pos _ _ hA).le
  let F := fun n : Fin d → ℕ =>
    if ∀ i j : Fin d, i ≤ j → n j ≤ n i then
      C * (if BadLabels Γ N Δ p n then slotWeight Γ N p n else 0) else 0
  have hF (n : Fin d → ℕ) : 0 ≤ F n := by
    have hw : 0 ≤ slotWeight Γ N p n := twoKindWeight_nonneg _ _ _
    unfold F
    split_ifs <;> positivity
  refine le_trans (b := ∑' n, ENNReal.ofReal (F n)) (tsum_le_tsum fun n => ?_)
    (tsum_ofReal_le_of_labels hF (fun n hn => ?_) (fun L => ?_))
  · by_cases hb : BadLabels Γ N Δ p n
    · rw [badCell, ite_eq_left hb]
      by_cases ha : ∀ i j : Fin d, i ≤ j → n j ≤ n i
      · rw [show F n = C * slotWeight Γ N p n by
          unfold F
          rw [ite_eq_left ha, ite_eq_left hb]]
        exact (lintegral_mono_set Set.inter_subset_right).trans
          (setLIntegral_exactSet_twoKind_le (slot_ne Γ) (slotGraph_ir Γ hΓ) hp hd hA hε ha)
      · have hempty : goodSet p n = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hw => ha hw.1
        rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
        exact zero_le
    · rw [badCell, ite_eq_right hb, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  · by_contra h
    exact hn (by simp only [F, h, ite_false])
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (sum_slotWeight_bad_le Γ hΓ hp hd N Δ L) hC)
    rw [mul_sum]
    exact sum_congr rfl fun n hn => by
      unfold F C
      rw [ite_eq_left (mem_labels.mp hn).2]

abbrev slotChains (m : Fin r → ℕ) :=
  (univ : Finset (Fin (Fintype.card (Slot m) - 1) → Slot m × Slot m)).filter ChainValid

def badCover (N Δ : ℕ) : Set (Slot m → T4) :=
  ⋃ p ∈ slotChains m, ⋃ n, badCell Γ N Δ p n

lemma measurableSet_badCover (N Δ : ℕ) : MeasurableSet (badCover Γ N Δ) :=
  MeasurableSet.biUnion (slotChains m).countable_toSet fun p _ =>
    MeasurableSet.iUnion (measurableSet_badCell Γ N Δ p)

lemma mem_badCover [Nonempty (Slot m)] {N Δ : ℕ} {w : Slot m → T4}
    (hw : w ∉ collisionSet)
    (hb : BadLabels Γ N Δ (slChain (configDist w)) (exLabels w)) :
    w ∈ badCover Γ N Δ := by
  refine Set.mem_iUnion₂.mpr ⟨slChain (configDist w),
    mem_filter.mpr ⟨mem_univ _, slChain_valid _⟩, Set.mem_iUnion.mpr ⟨exLabels w, ?_⟩⟩
  rw [badCell, ite_eq_left hb]
  exact ⟨exLabels_anti hw, mem_exactSet_slChain hw⟩

def badSectorConst (A : ℝ) (Δ : ℕ) : ℝ :=
  (slotChains m).card * pcConst₂ (Fintype.card (Slot m) - 1) (Fintype.card (SlotEdge Γ)) A *
    badLabelConst (Fintype.card (Slot m) - 1) Δ

lemma badSectorConst_nonneg {A : ℝ} (hA : 0 < A) (Δ : ℕ) :
    0 ≤ badSectorConst Γ A Δ :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pcConst₂_pos _ _ hA).le) (badLabelConst_nonneg _ _)

theorem lintegral_badCover_le [Nonempty (Slot m)] (hΓ : Γ.Admissible)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (Δ : ℕ) :
    ∫⁻ w in badCover Γ (etaCut A ε) Δ, ENNReal.ofReal (slotMajorant Γ A ε w) ≤
      ENNReal.ofReal (badSectorConst Γ A Δ *
        ((etaCut A ε : ℝ) + 1) ^ (Γ.vertices.card - 2)) := by
  let d := Fintype.card (Slot m) - 1
  let B := pcConst₂ d (Fintype.card (SlotEdge Γ)) A *
    (badLabelConst d Δ * ((etaCut A ε : ℝ) + 1) ^ (Γ.vertices.card - 2))
  have hB : 0 ≤ B := mul_nonneg (pcConst₂_pos _ _ hA).le
    (mul_nonneg (badLabelConst_nonneg _ _) (by positivity))
  simp only [badCover, ← Finset.mem_coe, Set.biUnion_eq_iUnion]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine le_trans (b := ∑ _p : ↥(slotChains m), ENNReal.ofReal B)
    (sum_le_sum fun p _ => (lintegral_iUnion_le _ _).trans
      (tsum_badCell_le Γ hΓ (mem_filter.mp p.property).2 card_sub_one_add_one hA hε Δ)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB), sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_coe]
  unfold B d badSectorConst
  simp only [mul_assoc, le_refl]

end

end Anderson4D.Prop36
