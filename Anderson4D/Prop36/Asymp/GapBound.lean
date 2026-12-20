module

public import Anderson4D.Prop36.Asymp.SlotChains

@[expose] public section

/-!
# A lost logarithm from one short scale gap

Before the first covariance join, UV strictness pays for every gap. The
first covariance edge then pays for the remaining gaps up to pinning and
for at least two copies of the excess over the cutoff label. Thus we can
charge one more geometric factor at any short gap, including the distance
from the cutoff to the first free label and from the last label to zero.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)
  {d : ℕ} {p : Fin d → Slot m × Slot m} {n : Fin d → ℕ}

private lemma prefix_gap_add_lab (hn : ∀ i j : Fin d, i ≤ j → n j ≤ n i)
    {s : ℕ} (hs : s ≤ d) : (∑ k ∈ range s, gap n k) + lab n s = lab n 0 := by
  rw [lab_eq_sum_gap hn s, sum_range_add_sum_Ico _ hs, lab_eq_sum_gap hn 0, Nat.Ico_zero_eq_range]

theorem prePin_le_exp (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m))
    (hn : ∀ i j : Fin d, i ≤ j → n j ≤ n i) {N : ℕ}
    (hpin : IsPinned (slotKind Γ) (slotSrc Γ) (slotTgt Γ) N p n) :
    (∑ k ∈ range (slotPin Γ p), gap n k) + 2 * (lab n (slotPin Γ p) - N) ≤
      twoKindExp (slotKind Γ) (slotSrc Γ) (slotTgt Γ) N p n := by
  let E := univ.filter fun e => slotKind Γ e = true
  let j := joinStep (slotSrc Γ) (slotTgt Γ) p
  obtain ⟨e₀, he₀⟩ := slot_has_eta Γ hd
  obtain ⟨e, he, hmin⟩ := E.exists_min_image j ⟨e₀, mem_filter.mpr ⟨mem_univ _, he₀⟩⟩
  have hj : j e ≤ slotPin Γ p := joinStep_le_pinStep p (mem_filter.mp he).2
  have hs := (slotPin_bounds Γ hp hd).2
  have hu (k : ℕ) (hk : k < j e) : 1 ≤ (slotDeficit Γ p k).toNat := by
    have h0 : (univ.filter fun f => slotKind Γ f = true ∧ j f ≤ k) = ∅ :=
      filter_eq_empty_iff.mpr fun f hf h =>
        hk.not_ge ((hmin f (mem_filter.mpr ⟨hf, h.1⟩)).trans h.2)
    have h1 := one_le_chainDeficitUV (slot_ne Γ) (slotGraph_uv Γ) hp (by omega : k < d)
    rw [slotDeficit, chainDeficit₂_eq hp hd (by omega : k < d), h0, card_empty]
    rw [chainDeficitUV_eq hp hd (by omega : k < d)] at h1
    omega
  have hpre : ∑ k ∈ range (j e), gap n k ≤
      ∑ k ∈ range d, gap n k * (slotDeficit Γ p k).toNat := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : j e ≤ d)) (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun k hk => Nat.le_mul_of_pos_right _ (hu k (mem_range.mp hk))
  have hη : lab n (j e) - N ≤ ∑ f ∈ E, (lab n (j f) - N) :=
    single_le_sum (f := fun f => lab n (j f) - N) (fun _ _ => Nat.zero_le _) he
  have hle : lab n (slotPin Γ p) ≤ lab n (j e) := by
    simpa only [lab, hs, hj.trans_lt hs, dite_true] using
      hn ⟨j e, hj.trans_lt hs⟩ ⟨slotPin Γ p, hs⟩ hj
  have hN : N ≤ lab n (j e) := hpin e (mem_filter.mp he).2
  have hNs : N ≤ lab n (slotPin Γ p) := by
    obtain ⟨f, hf, hjf⟩ := exists_joinStep_eq_pinStep
      (src := slotSrc Γ) (tgt := slotTgt Γ) p (slot_has_eta Γ hd)
    have h := hpin f hf
    rw [hjf] at h
    exact h
  have h0 := prefix_gap_add_lab hn (hj.trans hs.le)
  have h1 := prefix_gap_add_lab hn hs.le
  change _ ≤ (∑ k ∈ range d, gap n k * (slotDeficit Γ p k).toNat) +
    4 * ∑ f ∈ E, (lab n (j f) - N)
  omega

/-- A gap is short if its size is bounded by Δ plus the excess at pinning. -/
def ShortGap (N Δ s k : ℕ) (n : Fin d → ℕ) : Prop :=
  gap n k ≤ Δ + (lab n s - N)

instance (N Δ s k : ℕ) (n : Fin d → ℕ) : Decidable (ShortGap N Δ s k n) :=
  by unfold ShortGap; infer_instance

abbrev slotWeight (N : ℕ) (p : Fin d → Slot m × Slot m) :=
  twoKindWeight (slotKind Γ) (slotSrc Γ) (slotTgt Γ) N p

/-- Imposing a short gap at any chosen tail rank removes one power of N. -/
theorem sum_slotWeight_short_le (hp : ChainValid p) (hd : d + 1 = Fintype.card (Slot m))
    (N Δ L k : ℕ) (hk : k ∈ Ico (slotPin Γ p) d) :
    ∑ n ∈ labels d L, (if ShortGap N Δ (slotPin Γ p) k n then slotWeight Γ N p n else 0) ≤
      2 ^ Δ * (2 ^ d * polyGeomSum d * ((N : ℝ) + 1) ^ (d - slotPin Γ p - 2)) := by
  let s := slotPin Γ p
  have hs : s < d := (slotPin_bounds Γ hp hd).2
  let D := fun j : ℕ => if j = k then 1 else 0
  have hcount : (Ico s d).filter (fun j => D j = 0) = (Ico s d).erase k := by
    ext i
    simp [D, and_comm]
  have hmain := sum_labels_pinned_le d L N s hs.le (fun _ => 1) D
    (fun _ _ => le_rfl)
  rw [hcount, card_erase_of_mem hk, Nat.card_Ico, Nat.sub_sub] at hmain
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 ^ Δ))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hanti := (mem_labels.mp hn).2
  by_cases hgap : ShortGap N Δ s k n
  · rw [ite_eq_left hgap, slotWeight, twoKindWeight]
    split_ifs with hpin hN
    · have he : ∑ j ∈ Ico s d, gap n j * D j = gap n k := by
        simp [D, mul_ite, hk, s]
      rw [he]
      simp only [mul_one]
      have hpre := prePin_le_exp Γ hp hd hanti hpin
      change (∑ j ∈ range s, gap n j) + 2 * (lab n s - N) ≤ _ at hpre
      unfold ShortGap at hgap
      have hle : (∑ j ∈ range s, gap n j) + gap n k + (lab n s - N) ≤
          Δ + twoKindExp (slotKind Γ) (slotSrc Γ) (slotTgt Γ) N p n := by omega
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 ≤ 1) hle
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ Δ))
      rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_pow, one_mul]
    · obtain ⟨e, he, hj⟩ := exists_joinStep_eq_pinStep
        (src := slotSrc Γ) (tgt := slotTgt Γ) p (slot_has_eta Γ hd)
      have := hpin e he
      rw [hj] at this
      exact (hN this).elim
    · positivity
    · simp
  · rw [ite_eq_right hgap]
    split <;> positivity

end

end Anderson4D.Prop36
