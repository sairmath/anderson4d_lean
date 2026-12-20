module

public import Anderson4D.Prop36.Asymp.BadSectors

@[expose] public section

/-!
# Spatial concentration outside the bad-sector cover

A large last gap bounds the longest linkage edge. A crude diameter
estimate depending only on the number of slots suffices to localize
any continuous test function to the full diagonal.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Finset

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- A diameter bound after the first `k` merges, with a uniform upper
bound for the length of each of the first `k` links. -/
theorem chainCl_dist_le (p : Fin d → V × V) (w : V → T4) {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} (hk : k ≤ d)
    (hl : ∀ i : Fin d, i.val < k → dist (w (p i).1) (w (p i).2) ≤ R)
    {x y : V} (hy : y ∈ chainCl p k x) :
    dist (w x) (w y) ≤ 3 ^ k * R := by
  induction k generalizing x y with
  | zero =>
    rw [chainCl_zero, mem_singleton] at hy
    simpa only [hy, dist_self, pow_zero, one_mul] using hR
  | succ k ih =>
    let i : Fin d := ⟨k, hk⟩
    let c := chainCl p k
    have hc : IsBlockFn c := isBlockFn_chainCl p k
    have hsm {u v : V} (hv : v ∈ c u) : dist (w u) (w v) ≤ 3 ^ k * R :=
      ih (by omega) (fun j hj => hl j (by omega)) hv
    have hr : R ≤ 3 ^ k * R :=
      le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
    have same {u v a : V} (hu : u ∈ c a) (hv : v ∈ c a) :
        dist (w u) (w v) ≤ 3 ^ (k + 1) * R := by
      have h := hsm (show v ∈ c u by rw [hc.eq_of_mem hu]; exact hv)
      rw [pow_succ]
      nlinarith [dist_nonneg (x := w u) (y := w v)]
    have cross {u v : V} (hu : u ∈ c (p i).1) (hv : v ∈ c (p i).2) :
        dist (w u) (w v) ≤ 3 ^ (k + 1) * R := by
      have h1 := hsm (hc.mem_comm.mp hu)
      have h2 := hsm hv
      have h3 := hl i (Nat.lt_succ_self _)
      rw [pow_succ]
      linarith [dist_triangle (w u) (w (p i).1) (w v),
        dist_triangle (w (p i).1) (w (p i).2) (w v)]
    change y ∈ chainCl p (i.val + 1) x at hy
    rw [chainCl_succ] at hy
    change y ∈ mergeCl c (p i).1 (p i).2 x at hy
    rw [mergeCl] at hy
    split at hy
    · rename_i hx
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact same hx hy
      · exact cross hx hy
      · rw [dist_comm]; exact cross hy hx
      · exact same hx hy
    · exact same (hc.mem_self x) hy

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

/-- At a separated rank every earlier link is small on that rank's scale. -/
lemma exactSet_diameter {p : Fin d → Slot m × Slot m} {n : Fin d → ℕ}
    {w : Slot m → T4} (hw : w ∈ goodSet p n) (i : Fin d)
    (x y : Slot m) (hy : y ∈ chainCl p (i.val + 1) x) :
    dist (w x) (w y) ≤ 3 ^ (i.val + 1) * scale (n i) := by
  refine chainCl_dist_le p w (scale_pos _).le i.isLt (fun j hj => ?_) hy
  rw [dist_eq_norm]
  exact (hw.2 j).1.trans (scale_anti (hw.1 j i (Nat.le_of_lt_succ hj)))

theorem dist_le_of_not_bad [Nonempty (Slot m)] {N Δ : ℕ} {w : Slot m → T4}
    (hw : w ∉ collisionSet) (hb : w ∉ badCover Γ N Δ) (x y : Slot m) :
    dist (w x) (w y) ≤ 3 ^ (Fintype.card (Slot m) - 1) * scale Δ := by
  let d := Fintype.card (Slot m) - 1
  let p := slChain (configDist w)
  let n := exLabels w
  have hgood : w ∈ goodSet p n := ⟨exLabels_anti hw, mem_exactSet_slChain hw⟩
  have hd : d + 1 = Fintype.card (Slot m) := card_sub_one_add_one
  have hp : ChainValid p := slChain_valid _
  have hpin : slotPin Γ p < d := (slotPin_bounds Γ hp hd).2
  let i : Fin d := ⟨d - 1, by omega⟩
  have hgap : ¬ ShortGap N Δ (slotPin Γ p) i.val n := fun h =>
    hb (mem_badCover Γ hw (Or.inr ⟨i.val, mem_Ico.mpr
      ⟨show slotPin Γ p ≤ d - 1 by omega, i.isLt⟩, h⟩))
  rw [ShortGap, gap, lab_coe] at hgap
  have he : i.val + 1 = d := by change d - 1 + 1 = d; omega
  have h := exactSet_diameter hgood i x y (mem_chainCl_last hp hd he.ge x y)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scale_anti (by omega : Δ ≤ n i)) (by positivity))

end Anderson4D.Prop36
