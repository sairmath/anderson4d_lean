module

public import Anderson4D.Prop36.Extract.Live
public import Anderson4D.Prop36.Extract.SparseWeight

@[expose] public section

/-!
# The partially integrated chain

Only the live slots are used. A list of omitted edge targets is kept
separate from the remaining differences so that the factor common to
the two sides of a contraction can also be expressed as a weight.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset

variable {m : ℕ} {κ : PartialPairing (Fin m)} {A R : Finset (Fin m)}
    {l : List (Fin m × Fin m)} {p : Fin m × Fin m}

def Closed (κ : PartialPairing (Fin m)) (A : Finset (Fin m)) :=
  ∀ i ∈ A, κ i ∈ A

theorem Closed.remove (hc : Closed κ A) (hp : Piece κ A p) :
    Closed κ (A \ trace A p) := by
  intro i hi
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hc i ha, hp.valid.isFullyPairedOn.apply_notMem hn⟩

theorem Plan.mem (h : Plan κ A l R) (p) (hp : p ∈ l) : p.1 ∈ A ∧ p.2 ∈ A := by
  induction h with
  | nil => simp at hp
  | step h _ ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨h.valid.left_mem, h.valid.right_mem⟩
    · exact ⟨sdiff_subset (ih hp).1, sdiff_subset (ih hp).2⟩

def Ready (A : Finset (Fin m)) (l : List (Fin m × Fin m)) : Prop :=
  ∀ q ∈ l, q.2.succ ∈ live A

theorem stays {q : Fin m × Fin m} (h : p.2 ≤ q.2) (hq : q.2.succ ∈ live A) :
    q.2.succ ∈ live (A \ trace A p) := by
  rw [live_split (relIcc_subset_active A p.1 p.2)] at hq
  rcases mem_union.mp hq with ha|ha
  · obtain ⟨i, hi, he⟩ := mem_image.mp ha
    have ht := (mem_relIcc.mp hi).2.2.trans h
    have hn : i.val = q.2.val + 1 := congrArg Fin.val he
    omega
  exact ha

theorem Ready.tail (h : Ready A (p :: l)) (hi : Increasing (p :: l)) :
    Ready (A \ trace A p) l :=
  fun q hq => stays ((List.pairwise_cons.mp hi).1 q hq).le (h q (List.mem_cons_of_mem _ hq))

def mask (l : List (Fin m × Fin m)) := l.map (fun p => p.2.val + 1)

def edge (A : Finset (Fin m)) (H : Fin (m + 1) → Kernel) (ε : ℝ)
    (x y : T4) (v : Fin m → T4) (k : Fin (m + 1)) : ℂ :=
  H k ε (prev A x v k - target y v k)

def jump (y : T4) (v : Fin m → T4) (p : Fin m × Fin m) : ℂ :=
  (greenFn (target y v p.2.succ - v p.2) : ℂ) - greenFn (target y v p.2.succ - v p.1)

def weight (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin m))
    (A : Finset (Fin m)) (H : Fin (m + 1) → Kernel)
    (holes diffs : List (Fin m × Fin m)) (x y : T4) (v : Fin m → T4) : ℂ :=
  (∏ k ∈ live A, if k.val ∈ mask holes then 1 else edge A H ε x y v k) *
    (diffs.map (jump y v)).prod * ∏ i ∈ A, cov ρ ε κ v i

variable (ρ : SmoothCutoff) (ε : ℝ) (x y : T4) (v : Fin m → T4)

theorem initial (h : (extract κ).Perm l) :
    (detIntegrand ρ ε m κ (assemble x y v) : ℂ) =
      weight ρ ε κ univ (fun _ => free) l l x y v := by
  have hj (p : Fin m × Fin m) :
      (diffFactor (assemble x y v) p : ℂ) = jump y v p := by
    rw [diffFactor, assemble_varIdx, assemble_varIdx, jump, target_eq x y v,
      green_symm _ (v p.2), green_symm _ (v p.1), Complex.ofReal_sub]
    rfl
  have hd : (((extract κ).map (diffFactor (assemble x y v))).prod : ℂ) =
      (l.map (jump y v)).prod := by
    change Complex.ofRealHom _ = _
    rw [map_list_prod, List.map_map]
    refine Eq.trans ?_ ((h.map (jump y v)).prod_eq)
    exact congrArg List.prod (List.map_congr_left fun p _ => hj p)
  rw [detIntegrand, Complex.ofReal_mul, Complex.ofReal_mul, hd, weight, live_univ, cov_prod,
    Complex.ofReal_prod, Complex.ofReal_prod]
  simp only [assemble_varIdx]
  congr 2
  apply prod_congr rfl
  intro k _
  have hm : k.val ∈ mask (extract κ) ↔ k.val ∈ mask l :=
    (h.map (fun p => p.2.val + 1)).mem_iff
  simp only [mask] at hm
  simp only [apply_ite Complex.ofReal, hm, Complex.ofReal_one, edge, prev_univ x y v,
    target_eq x y v, free, mask]

theorem prev_congr {w : Fin m → T4} (h : ∀ i ∈ A, v i = w i) (k : Fin (m + 1)) :
    prev A x v k = prev A x w k := by
  unfold prev
  split
  · exact h _ (mem_filter.mp (max'_mem _ _)).1
  rfl

theorem target_congr {w : Fin m → T4} (h : ∀ i ∈ A, v i = w i)
    {k : Fin (m + 1)} (hk : k ∈ live A) : target y v k = target y w k := by
  rcases mem_insert.mp hk with rfl|hk
  · simp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  simp [h i hi]

theorem weight_congr {w : Fin m → T4} (h : ∀ i ∈ A, v i = w i)
    (hc : Closed κ A) (ht : Plan κ A l R) (hr : Ready A l)
    (H : Fin (m + 1) → Kernel) (holes) :
    weight ρ ε κ A H holes l x y v = weight ρ ε κ A H holes l x y w := by
  unfold weight
  congr 1
  · congr 1
    · apply prod_congr rfl
      intro k hk
      rw [edge, edge, prev_congr x v h, target_congr y v h hk]
    · apply congrArg List.prod
      apply List.map_congr_left
      intro q hq
      rw [jump, jump, h _ (ht.mem q hq).1, h _ (ht.mem q hq).2, target_congr y v h (hr q hq)]
  · apply prod_congr rfl
    intro i hi
    rw [cov, cov, h i hi, h _ (hc i hi)]

end

end Anderson4D.Prop36.Extract
