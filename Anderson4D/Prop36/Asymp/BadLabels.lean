module

public import Anderson4D.Prop36.Asymp.GapBound

@[expose] public section

/-!
# Label sum outside the separated critical sectors

A chain loses a logarithm unless its zero count is maximal. On a maximal
chain, the union of the short-gap events still loses a logarithm. The
estimate is uniform in the truncation of the exact dyadic labels.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) {d : ℕ}
  {p : Fin d → Slot m × Slot m}

def BadLabels (N Δ : ℕ) (p : Fin d → Slot m × Slot m) (n : Fin d → ℕ) : Prop :=
  slotZeros Γ p < Γ.vertices.card - 1 ∨
    ∃ k ∈ Ico (slotPin Γ p) d, ShortGap N Δ (slotPin Γ p) k n

instance (N Δ : ℕ) (p : Fin d → Slot m × Slot m) (n : Fin d → ℕ) :
    Decidable (BadLabels Γ N Δ p n) := by unfold BadLabels; infer_instance

def badLabelConst (d Δ : ℕ) : ℝ :=
  (1 + (d : ℝ) * 2 ^ Δ) * (2 ^ d * polyGeomSum d)

lemma badLabelConst_nonneg (d Δ : ℕ) : 0 ≤ badLabelConst d Δ := by
  unfold badLabelConst
  have := one_le_polyGeomSum d
  positivity

theorem sum_slotWeight_bad_le (hΓ : Γ.Admissible) (hp : ChainValid p)
    (hd : d + 1 = Fintype.card (Slot m)) (N Δ L : ℕ) :
    ∑ n ∈ labels d L, (if BadLabels Γ N Δ p n then slotWeight Γ N p n else 0) ≤
      badLabelConst d Δ * ((N : ℝ) + 1) ^ (Γ.vertices.card - 2) := by
  have hpoly : 0 ≤ 2 ^ d * polyGeomSum d :=
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_polyGeomSum _))
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  rw [badLabelConst, mul_assoc]
  by_cases hlow : slotZeros Γ p < Γ.vertices.card - 1
  · have hall (n : Fin d → ℕ) : BadLabels Γ N Δ p n := Or.inl hlow
    simp only [hall, ite_true]
    have hw := sum_labels_twoKindWeight_le (slot_ne Γ) (slotGraph_uv Γ)
      (slotGraph_ir Γ hΓ) hp hd N L
    apply hw.trans
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN
      (show slotZeros Γ p ≤ Γ.vertices.card - 2 by omega)) hpoly
  let S := Ico (slotPin Γ p) d
  let F (k : ℕ) (n : Fin d → ℕ) :=
    if ShortGap N Δ (slotPin Γ p) k n then slotWeight Γ N p n else 0
  have hF (k : ℕ) (n : Fin d → ℕ) : 0 ≤ F k n := by
    unfold F
    split
    · exact twoKindWeight_nonneg _ _ _
    · exact le_rfl
  have hcard : (S.card : ℝ) ≤ d := by
    exact_mod_cast (show S.card ≤ d from (Nat.card_Ico _ _).le.trans (Nat.sub_le _ _))
  have hpow : d - slotPin Γ p - 2 ≤ Γ.vertices.card - 2 := by
    have := (slotPin_bounds Γ hp hd).1
    have := twice_card_vertices Γ
    omega
  calc
    _ ≤ ∑ n ∈ labels d L, ∑ k ∈ S, F k n := by
      refine sum_le_sum fun n _ => ?_
      split
      · rename_i hn
        obtain ⟨k, hk, hgap⟩ := hn.resolve_left hlow
        have hh : F k n ≤ ∑ j ∈ S, F j n := single_le_sum (fun j _ => hF j n) hk
        simpa only [F, ite_eq_left hgap] using hh
      · exact sum_nonneg fun k _ => hF k n
    _ = ∑ k ∈ S, ∑ n ∈ labels d L, F k n := sum_comm
    _ ≤ ∑ _k ∈ S, (2 : ℝ) ^ Δ *
        (2 ^ d * polyGeomSum d * ((N : ℝ) + 1) ^ (Γ.vertices.card - 2)) := by
      exact sum_le_sum fun k hk => (sum_slotWeight_short_le Γ hp hd N Δ L k hk).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hN hpow) hpoly) (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_add_of_nonneg_left zero_le_one))
        (by positivity)

end

end Anderson4D.Prop36
