module

public import Mathlib

@[expose] public section

/-!
# Multiscale power counting: the combinatorial layer (blueprint nodes V2–V3)

This file contains the purely combinatorial part of the Weinberg-type power-counting bound
for logarithmically divergent integrals in four dimensions (the analytic part is in
`Anderson4D.Prop36.PowerCountingVolume` and `Anderson4D.Prop36.PowerCounting`).

## Graph data

A finite multigraph is given by a vertex type `V` (a `Fintype` with decidable equality), an
edge type `E` (a `Fintype`) and endpoint maps `src tgt : E → V`.

* `edgesIn src tgt S`: the number of edges with both endpoints in `S`;
* `deficit src tgt S = 4 (|S| - 1) - 2 edgesIn S` (an integer);
* `deficit_nonneg`: under the no-quadratic-subdivergence hypothesis every nonempty vertex set
  has nonnegative deficit (singletons have deficit `0` since there are no loops).

## Merge chains

A partition of `V` is encoded by its *block function* `c : V → Finset V` (`c v` is the block
of `v`; predicate `IsBlockFn`).  `mergeCl c a b` merges the blocks of `a` and `b`.

A *merge chain* of length `m` is encoded by a sequence of pairs `p : Fin m → V × V`: the
partitions are `P₀ = singletons` and `P_{k+1} = P_k` with the blocks of `(p k).1` and
`(p k).2` merged (`chainCl p k` is the block function of `P_k`).  It is *valid*
(`ChainValid`) if every step merges two distinct blocks.  For `m + 1 = |V|` the last
partition is `{univ}` (`mem_chainCl_last`), and every merge chain in the usual sense
(`P₀ = singletons, …, P_{n-1} = {univ}`, two blocks merged at each step) arises in this way.

* `chainDeficit src tgt p k = ∑_{B ∈ P_{k+1}} deficit B`;
* `zeroCount src tgt p = #{k < m : every block of P_{k+1} has deficit 0}`;
* `zmax src tgt`: the maximum of `zeroCount` over all valid merge chains of length `|V| - 1`.
* `joinStep src tgt p e`: the step at which the endpoints of `e` are first in a common block;
  `chainDeficit_eq`: `chainDeficit p k = 4 (k + 1) - 2 #{e : joinStep e ≤ k}`.

## Labels

Dyadic labels are antitone sequences `n : Fin m → ℕ` bounded by `N` (`labels m N`); `lab n`
extends `n` by zero to `ℕ`, and `gap n k = lab n k - lab n (k + 1)`.

* `sum_lab_comp` (Abel summation): `∑_x lab n (g x) = ∑_k gap n k · #{x : g x ≤ k}`;
* `sum_labels_prod_le`, `sum_labels_geom_le` (**label-sum lemma**):
  `∑_{n ∈ labels m N} ∏_{k < m} 2^{-gap n k · D k} ≤ 2^m (N + 1)^{#{k < m : D k = 0}}`.

## Single linkage

For any "distance" `d : V → V → ℝ`, `slChain d` is the single-linkage (Kruskal) merge chain:
at each step the two current blocks at minimal cross distance are merged (ties are broken by
a fixed choice).  `slRadius d k` is the cross distance at step `k`.

* `slChain_valid`: the chain is valid;
* `slRadius_le` (fact (a)): pairs in different blocks of `P_k` are at distance `≥ slRadius d k`;
* `slRadius_mono` (fact (b)): the radii are nondecreasing.
-/

namespace Anderson4D.Prop36

open Finset

/-! ### Graph data -/

section Graph

variable {V : Type*} [DecidableEq V] {E : Type*} [Fintype E] (src tgt : E → V)

/-- The number of edges with both endpoints in `S`. -/
def edgesIn (S : Finset V) : ℕ := #{e | src e ∈ S ∧ tgt e ∈ S}

/-- The deficit (superficial degree of convergence) `4 (|S| - 1) - 2 e(S)` of a vertex set. -/
def deficit (S : Finset V) : ℤ := 4 * ((#S : ℤ) - 1) - 2 * (edgesIn src tgt S : ℤ)

theorem edgesIn_singleton (hne : ∀ e, src e ≠ tgt e) (v : V) : edgesIn src tgt {v} = 0 := by
  simp only [edgesIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
  rintro e - ⟨h1, h2⟩
  exact hne e (h1.trans h2.symm)

/-- Under the no-quadratic-subdivergence hypothesis, every nonempty set has nonnegative
deficit. -/
theorem deficit_nonneg (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1))
    {S : Finset V} (hS : S.Nonempty) : 0 ≤ deficit src tgt S := by
  rcases Nat.lt_or_ge (#S) 2 with h | h
  · obtain ⟨v, rfl⟩ : ∃ v, S = {v} := Finset.card_eq_one.mp (by have := hS.card_pos; omega)
    simp [deficit, edgesIn_singleton src tgt hne]
  · have := hdef S h
    unfold deficit
    omega

end Graph

/-! ### Block functions -/

section Blocks

variable {V : Type*} [DecidableEq V]

/-- Merge the blocks of `a` and `b` of the partition with block function `c`. -/
def mergeCl (c : V → Finset V) (a b : V) : V → Finset V :=
  fun v => if v ∈ c a ∪ c b then c a ∪ c b else c v

/-- `c` is the block function of a partition: `v ∈ c v`, and `c` is constant on blocks. -/
structure IsBlockFn (c : V → Finset V) : Prop where
  mem_self : ∀ v, v ∈ c v
  eq_of_mem : ∀ {u v}, u ∈ c v → c u = c v

omit [DecidableEq V] in
theorem isBlockFn_singleton : IsBlockFn (fun v : V => ({v} : Finset V)) where
  mem_self v := Finset.mem_singleton_self v
  eq_of_mem h := by rw [Finset.mem_singleton.mp h]

namespace IsBlockFn

variable {c : V → Finset V}

omit [DecidableEq V] in
theorem mem_iff (hc : IsBlockFn c) {u v : V} : u ∈ c v ↔ c u = c v :=
  ⟨hc.eq_of_mem, fun h => h ▸ hc.mem_self u⟩

omit [DecidableEq V] in
theorem mem_comm (hc : IsBlockFn c) {u v : V} : u ∈ c v ↔ v ∈ c u := by
  rw [hc.mem_iff, hc.mem_iff, eq_comm]

omit [DecidableEq V] in
theorem nonempty (hc : IsBlockFn c) (v : V) : (c v).Nonempty := ⟨v, hc.mem_self v⟩

theorem merge (hc : IsBlockFn c) (a b : V) : IsBlockFn (mergeCl c a b) := by
  constructor
  · intro v
    unfold mergeCl
    split_ifs with h
    · exact h
    · exact hc.mem_self v
  · intro u v huv
    unfold mergeCl at huv ⊢
    by_cases hv : v ∈ c a ∪ c b
    · rw [ite_eq_left hv] at huv
      rw [ite_eq_left huv, ite_eq_left hv]
    · rw [ite_eq_right hv] at huv
      have h1 := hc.eq_of_mem huv
      have hu : u ∉ c a ∪ c b := by
        intro hu
        apply hv
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ (hc.mem_iff.mpr (h1.symm.trans (hc.eq_of_mem h)))
        · exact Finset.mem_union_right _ (hc.mem_iff.mpr (h1.symm.trans (hc.eq_of_mem h)))
      rw [ite_eq_right hu, ite_eq_right hv, h1]

theorem subset_merge (hc : IsBlockFn c) (a b v : V) : c v ⊆ mergeCl c a b v := by
  unfold mergeCl
  split_ifs with h
  · rcases Finset.mem_union.mp h with h | h
    · rw [hc.eq_of_mem h]; exact Finset.subset_union_left
    · rw [hc.eq_of_mem h]; exact Finset.subset_union_right
  · exact Finset.Subset.refl _

theorem merge_self (hc : IsBlockFn c) (a b : V) : mergeCl c a b a = c a ∪ c b := by
  unfold mergeCl
  rw [ite_eq_left (Finset.mem_union_left _ (hc.mem_self a))]

theorem image_merge [Fintype V] (hc : IsBlockFn c) {a b : V} :
    univ.image (mergeCl c a b) = insert (c a ∪ c b) (((univ.image c).erase (c a)).erase (c b)) := by
  ext X
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨v, rfl⟩
    unfold mergeCl
    split_ifs with h
    · exact Or.inl rfl
    · right
      refine ⟨?_, ?_, v, rfl⟩
      · intro hvb; apply h; exact Finset.mem_union_right _ (by rw [← hvb]; exact hc.mem_self v)
      · intro hva; apply h; exact Finset.mem_union_left _ (by rw [← hva]; exact hc.mem_self v)
  · rintro (rfl | ⟨hXb, hXa, v, rfl⟩)
    · exact ⟨a, hc.merge_self a b⟩
    · refine ⟨v, ?_⟩
      unfold mergeCl
      rw [ite_eq_right]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hXa (hc.eq_of_mem h)
      · exact hXb (hc.eq_of_mem h)

/-- Merging two distinct blocks decreases the number of blocks by one. -/
theorem card_image_merge [Fintype V] (hc : IsBlockFn c) {a b : V} (hab : c a ≠ c b) :
    #(univ.image (mergeCl c a b)) + 1 = #(univ.image c) := by
  have ha : c a ∈ univ.image c := Finset.mem_image_of_mem c (Finset.mem_univ a)
  have hb : c b ∈ (univ.image c).erase (c a) :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_image_of_mem c (Finset.mem_univ b)⟩
  have hnot : c a ∪ c b ∉ ((univ.image c).erase (c a)).erase (c b) := by
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, not_and]
    rintro - h2 ⟨v, hv⟩
    apply h2
    rw [← hv]
    refine (hc.eq_of_mem ?_).symm
    rw [hv]
    exact Finset.mem_union_left _ (hc.mem_self a)
  have h2 : 2 ≤ #(univ.image c) :=
    Finset.one_lt_card.mpr ⟨c a, ha, c b, Finset.mem_of_mem_erase hb, hab⟩
  rw [hc.image_merge, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hb,
    Finset.card_erase_of_mem ha]
  omega

theorem sum_card_image [Fintype V] (hc : IsBlockFn c) :
    ∑ B ∈ univ.image c, #B = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c) (t := univ.image c)
    (fun v _ => Finset.mem_image_of_mem c (Finset.mem_univ v))]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  congr 1
  ext v
  simp [hc.mem_iff]

theorem sum_edgesIn_image [Fintype V] (hc : IsBlockFn c) {E : Type*} [Fintype E]
    (src tgt : E → V) :
    ∑ B ∈ univ.image c, edgesIn src tgt B = #{e | tgt e ∈ c (src e)} := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => c (src e)) (t := univ.image c)
    (fun e _ => Finset.mem_image_of_mem c (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  unfold edgesIn
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hc.mem_iff.mpr h2, h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩
    have := hc.eq_of_mem h1
    exact ⟨this ▸ h2, this⟩

theorem exists_not_mem_of_two_le [Fintype V] (hc : IsBlockFn c) (h : 2 ≤ #(univ.image c)) :
    ∃ u v, v ∉ c u := by
  by_contra hcon
  push Not at hcon
  have : #(univ.image c) ≤ 1 := by
    rw [Finset.card_le_one]
    intro X hX Y hY
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hY
    exact hc.eq_of_mem (hcon v u)
  omega

end IsBlockFn

end Blocks

/-! ### Merge chains -/

section Chains

variable {V : Type*} [DecidableEq V]

/-- The block function of the partition `P_k` of the merge chain `p`: `P₀` consists of
singletons and `P_{k+1}` merges the blocks of `(p k).1` and `(p k).2` (for `k < m`). -/
def chainCl {m : ℕ} (p : Fin m → V × V) : ℕ → V → Finset V
  | 0 => fun v => {v}
  | k + 1 => if h : k < m then mergeCl (chainCl p k) (p ⟨k, h⟩).1 (p ⟨k, h⟩).2 else chainCl p k

/-- A merge chain is valid if every step merges two distinct blocks. -/
def ChainValid {m : ℕ} (p : Fin m → V × V) : Prop :=
  ∀ i : Fin m, (p i).2 ∉ chainCl p i (p i).1

instance [Fintype V] {m : ℕ} : DecidablePred (ChainValid (V := V) (m := m)) := fun p => by
  unfold ChainValid; infer_instance

variable {m : ℕ} (p : Fin m → V × V)

@[simp] theorem chainCl_zero : chainCl p 0 = fun v => {v} := rfl

theorem chainCl_succ (i : Fin m) :
    chainCl p (i + 1) = mergeCl (chainCl p i) (p i).1 (p i).2 := by
  rw [chainCl, dite_eq_left i.isLt]

theorem chainCl_succ_of_le {k : ℕ} (hk : m ≤ k) : chainCl p (k + 1) = chainCl p k := by
  rw [chainCl, dite_eq_right (by omega)]

theorem chainCl_of_le {k : ℕ} (hk : m ≤ k) : chainCl p k = chainCl p m := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [chainCl_succ_of_le p hk, ih]

theorem isBlockFn_chainCl : ∀ k, IsBlockFn (chainCl p k)
  | 0 => isBlockFn_singleton
  | k + 1 => by
      unfold chainCl
      split_ifs
      · exact (isBlockFn_chainCl k).merge _ _
      · exact isBlockFn_chainCl k

theorem chainCl_subset_succ (k : ℕ) (v : V) : chainCl p k v ⊆ chainCl p (k + 1) v := by
  conv_rhs => unfold chainCl
  split_ifs
  · exact (isBlockFn_chainCl p k).subset_merge _ _ v
  · exact Finset.Subset.refl _

theorem chainCl_mono {k l : ℕ} (hkl : k ≤ l) (v : V) : chainCl p k v ⊆ chainCl p l v := by
  induction l, hkl using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ l _ ih => exact ih.trans (chainCl_subset_succ p l v)

/-- The pair merged at step `i` lies in one block of `P_{i+1}`. -/
theorem mem_chainCl_succ (i : Fin m) : (p i).2 ∈ chainCl p (i + 1) (p i).1 := by
  rw [chainCl_succ, (isBlockFn_chainCl p i).merge_self]
  exact Finset.mem_union_right _ ((isBlockFn_chainCl p i).mem_self _)

theorem mem_chainCl_of_lt {i : Fin m} {k : ℕ} (hik : (i : ℕ) < k) :
    (p i).2 ∈ chainCl p k (p i).1 :=
  chainCl_mono p (by omega : (i : ℕ) + 1 ≤ k) _ (mem_chainCl_succ p i)

theorem chainCl_ne_of_not_mem {i : Fin m} (h : (p i).2 ∉ chainCl p i (p i).1) :
    chainCl p i (p i).1 ≠ chainCl p i (p i).2 := by
  intro h'
  apply h
  rw [h']
  exact (isBlockFn_chainCl p i).mem_self _

/-- The number of blocks of `P_k` is `|V| - k`, as soon as the first `k` steps are valid. -/
theorem card_chainCl_of_lt [Fintype V] :
    ∀ k, k ≤ m → (∀ i : Fin m, (i : ℕ) < k → (p i).2 ∉ chainCl p i (p i).1) →
      #(univ.image (chainCl p k)) + k = Fintype.card V
  | 0, _, _ => by
      simp only [chainCl_zero, add_zero]
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  | k + 1, hk, hp => by
      have ih := card_chainCl_of_lt k (by omega) (fun i hi => hp i (by omega))
      have hne := chainCl_ne_of_not_mem p (i := ⟨k, by omega⟩) (hp ⟨k, by omega⟩ (by simp))
      have h1 := (isBlockFn_chainCl p k).card_image_merge hne
      have h2 : chainCl p (k + 1) = mergeCl (chainCl p k) (p ⟨k, by omega⟩).1
          (p ⟨k, by omega⟩).2 := chainCl_succ p ⟨k, by omega⟩
      rw [h2]
      omega

variable {p}

theorem ChainValid.ne (hp : ChainValid p) (i : Fin m) :
    chainCl p i (p i).1 ≠ chainCl p i (p i).2 :=
  chainCl_ne_of_not_mem p (hp i)

theorem ChainValid.not_mem_symm (hp : ChainValid p) (i : Fin m) :
    (p i).1 ∉ chainCl p i (p i).2 := by
  rw [(isBlockFn_chainCl p i).mem_comm]
  exact hp i

/-- The number of blocks of `P_k` is `|V| - k`. -/
theorem card_chainCl [Fintype V] (hp : ChainValid p) (k : ℕ) (hk : k ≤ m) :
    #(univ.image (chainCl p k)) + k = Fintype.card V :=
  card_chainCl_of_lt p k hk fun i _ => hp i

/-- For a valid chain of length `|V| - 1`, the last partition is `{univ}`. -/
theorem mem_chainCl_last [Fintype V] (hp : ChainValid p) (hm : m + 1 = Fintype.card V)
    {k : ℕ} (hk : m ≤ k) (u v : V) : v ∈ chainCl p k u := by
  rw [chainCl_of_le p hk]
  have h1 := card_chainCl hp m le_rfl
  have h2 : #(univ.image (chainCl p m)) ≤ 1 := by omega
  rw [Finset.card_le_one] at h2
  have : chainCl p m v = chainCl p m u :=
    h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  rw [← this]
  exact (isBlockFn_chainCl p m).mem_self v

end Chains

/-! ### Deficits along a merge chain -/

section ChainDeficit

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E] (src tgt : E → V)
variable {m : ℕ}

/-- The step at which the endpoints of `e` first lie in a common block: the least `k` with
`tgt e ∈ P_{k+1}`-block of `src e`. -/
noncomputable def joinStep (p : Fin m → V × V) (e : E) : ℕ :=
  sInf {k | tgt e ∈ chainCl p (k + 1) (src e)}

/-- The deficit sum `D_k = ∑_{B ∈ P_{k+1}} deficit B` of the partition after `k + 1`
merges. -/
def chainDeficit (p : Fin m → V × V) (k : ℕ) : ℤ :=
  ∑ B ∈ univ.image (chainCl p (k + 1)), deficit src tgt B

/-- The zero count of a merge chain: the number of steps `i ∈ [1, m]` such that every block
of `P_i` has deficit zero. -/
def zeroCount (p : Fin m → V × V) : ℕ :=
  #{k ∈ range m | ∀ B ∈ univ.image (chainCl p (k + 1)), deficit src tgt B = 0}

/-- `zmax`: the maximal zero count over all valid merge chains of length `|V| - 1`. -/
def zmax : ℕ :=
  (univ.filter fun p : Fin (Fintype.card V - 1) → V × V => ChainValid p).sup (zeroCount src tgt)

theorem zeroCount_le (p : Fin m → V × V) : zeroCount src tgt p ≤ m :=
  (Finset.card_filter_le _ _).trans (Finset.card_range m).le

theorem zmax_le : zmax src tgt ≤ Fintype.card V - 1 :=
  Finset.sup_le fun p _ => zeroCount_le src tgt p

theorem zeroCount_le_zmax {p : Fin (Fintype.card V - 1) → V × V} (hp : ChainValid p) :
    zeroCount src tgt p ≤ zmax src tgt :=
  Finset.le_sup (f := zeroCount src tgt) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)

variable {src tgt} {p : Fin m → V × V}

omit [Fintype E] in
theorem joinStep_le_iff (hp : ChainValid p) (hm : m + 1 = Fintype.card V) (e : E) (k : ℕ) :
    joinStep src tgt p e ≤ k ↔ tgt e ∈ chainCl p (k + 1) (src e) := by
  have hmem : m ∈ {k | tgt e ∈ chainCl p (k + 1) (src e)} :=
    mem_chainCl_last hp hm (by omega) _ _
  unfold joinStep
  constructor
  · intro h
    exact chainCl_mono p (by omega) _ (Nat.sInf_mem ⟨m, hmem⟩)
  · intro h
    exact Nat.sInf_le h

omit [Fintype E] in
theorem joinStep_lt (hp : ChainValid p) (hm : m + 1 = Fintype.card V)
    (hne : ∀ e, src e ≠ tgt e) (e : E) : joinStep src tgt p e < m := by
  have hm1 : 1 ≤ m := by
    by_contra h
    have : Fintype.card V ≤ 1 := by omega
    exact hne e (Fintype.card_le_one_iff.mp this _ _)
  have := (joinStep_le_iff (src := src) (tgt := tgt) hp hm e (m - 1)).mpr
    (mem_chainCl_last hp hm (by omega) (src e) (tgt e))
  omega

omit [Fintype E] in
/-- The endpoints of `e` are in different blocks of `P_{joinStep e}`. -/
theorem not_mem_chainCl_joinStep (hp : ChainValid p) (hm : m + 1 = Fintype.card V)
    (hne : ∀ e, src e ≠ tgt e) (e : E) :
    tgt e ∉ chainCl p (joinStep src tgt p e) (src e) := by
  intro h
  rcases hj : joinStep src tgt p e with _ | j
  · rw [hj, chainCl_zero, Finset.mem_singleton] at h
    exact hne e h.symm
  · rw [hj] at h
    have := (joinStep_le_iff hp hm e j).mpr h
    omega

theorem card_joinStep_le (hp : ChainValid p) (hm : m + 1 = Fintype.card V) (k : ℕ) :
    #{e | joinStep src tgt p e ≤ k} = #{e | tgt e ∈ chainCl p (k + 1) (src e)} := by
  congr 1
  exact Finset.filter_congr fun e _ => joinStep_le_iff hp hm e k

variable (src tgt) in
theorem chainDeficit_eq (hp : ChainValid p) (hm : m + 1 = Fintype.card V) {k : ℕ}
    (hk : k < m) :
    chainDeficit src tgt p k = 4 * ((k : ℤ) + 1) - 2 * (#{e | joinStep src tgt p e ≤ k} : ℤ) := by
  have hc := isBlockFn_chainCl p (k + 1)
  have h1 : ∑ B ∈ univ.image (chainCl p (k + 1)), (#B : ℤ) = Fintype.card V := by
    exact_mod_cast hc.sum_card_image
  have h2 : ∑ B ∈ univ.image (chainCl p (k + 1)), (edgesIn src tgt B : ℤ) =
      #{e | tgt e ∈ chainCl p (k + 1) (src e)} := by
    exact_mod_cast hc.sum_edgesIn_image src tgt
  have h3 := card_chainCl hp (k + 1) (by omega)
  have h3' : (#(univ.image (chainCl p (k + 1))) : ℤ) + ((k : ℤ) + 1) = Fintype.card V := by
    exact_mod_cast h3
  simp only [chainDeficit, deficit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, h1, h2, card_joinStep_le hp hm]
  linarith

variable (src tgt) in
theorem chainDeficit_nonneg (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1)) (k : ℕ) :
    0 ≤ chainDeficit src tgt p k := by
  refine Finset.sum_nonneg fun B hB => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  exact deficit_nonneg src tgt hne hdef ((isBlockFn_chainCl p (k + 1)).nonempty u)

variable (src tgt) in
theorem chainDeficit_eq_zero_iff (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1)) (k : ℕ) :
    chainDeficit src tgt p k = 0 ↔
      ∀ B ∈ univ.image (chainCl p (k + 1)), deficit src tgt B = 0 := by
  refine Finset.sum_eq_zero_iff_of_nonneg fun B hB => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hB
  exact deficit_nonneg src tgt hne hdef ((isBlockFn_chainCl p (k + 1)).nonempty u)

variable (src tgt) in
/-- The zero count is the number of `k < m` with vanishing deficit sum `D_k`. -/
theorem zeroCount_eq (hne : ∀ e, src e ≠ tgt e)
    (hdef : ∀ S : Finset V, 2 ≤ #S → 2 * edgesIn src tgt S ≤ 4 * (#S - 1)) :
    zeroCount src tgt p = #{k ∈ range m | (chainDeficit src tgt p k).toNat = 0} := by
  unfold zeroCount
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  rw [← chainDeficit_eq_zero_iff src tgt hne hdef k]
  have := chainDeficit_nonneg src tgt (p := p) hne hdef k
  omega

end ChainDeficit

/-! ### Labels and Abel summation -/

section Labels

variable {m : ℕ}

/-- Extension of a label sequence `n : Fin m → ℕ` by zero. -/
def lab (n : Fin m → ℕ) (k : ℕ) : ℕ := if h : k < m then n ⟨k, h⟩ else 0

/-- The label gaps `n_k - n_{k+1}` (with `n_m = 0`). -/
def gap (n : Fin m → ℕ) (k : ℕ) : ℕ := lab n k - lab n (k + 1)

/-- Antitone label sequences `N ≥ n₀ ≥ n₁ ≥ ⋯ ≥ n_{m-1} ≥ 0`. -/
def labels (m N : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ => range (N + 1)).filter fun n => ∀ i j : Fin m, i ≤ j → n j ≤ n i

theorem lab_coe (n : Fin m → ℕ) (i : Fin m) : lab n i = n i := by
  simp [lab, i.isLt]

theorem lab_of_le (n : Fin m → ℕ) {k : ℕ} (hk : m ≤ k) : lab n k = 0 := by
  simp [lab, Nat.not_lt.mpr hk]

theorem mem_labels {N : ℕ} {n : Fin m → ℕ} :
    n ∈ labels m N ↔ (∀ i, n i ≤ N) ∧ ∀ i j : Fin m, i ≤ j → n j ≤ n i := by
  simp [labels, Fintype.mem_piFinset]

variable {n : Fin m → ℕ}

theorem lab_succ_le (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) (k : ℕ) :
    lab n (k + 1) ≤ lab n k := by
  unfold lab
  split_ifs with h1 h2
  · exact hn ⟨k, h2⟩ ⟨k + 1, h1⟩ (by simp [Fin.le_def])
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem lab_eq_sum_gap (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) (j : ℕ) :
    lab n j = ∑ k ∈ Ico j m, gap n k := by
  induction h : m - j generalizing j with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, lab_of_le n (by omega)]
  | succ d ih =>
    have hj : j < m := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hj, ← ih (j + 1) (by omega), gap]
    have := lab_succ_le hn j
    omega

theorem lab_le_of_mem_labels {N : ℕ} (hn : n ∈ labels m N) (k : ℕ) : lab n k ≤ N := by
  unfold lab
  split_ifs
  · exact (mem_labels.mp hn).1 _
  · exact Nat.zero_le _

/-- **Abel summation** for labels: `∑_x n_{g x} = ∑_k (n_k - n_{k+1}) #{x : g x ≤ k}`. -/
theorem sum_lab_comp (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) {X : Type*} (s : Finset X)
    (g : X → ℕ) :
    ∑ x ∈ s, lab n (g x) = ∑ k ∈ range m, gap n k * #{x ∈ s | g x ≤ k} := by
  calc ∑ x ∈ s, lab n (g x)
      = ∑ x ∈ s, ∑ k ∈ range m, if g x ≤ k then gap n k else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lab_eq_sum_gap hn, ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        omega
    _ = ∑ k ∈ range m, ∑ x ∈ s, if g x ≤ k then gap n k else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_lab_range (hn : ∀ i j : Fin m, i ≤ j → n j ≤ n i) :
    ∑ k ∈ range m, lab n k = ∑ k ∈ range m, gap n k * (k + 1) := by
  have h := sum_lab_comp hn (range m) id
  simp only [id] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  have : (range m).filter (fun x => x ≤ k) = range (k + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.mp hk
    omega
  rw [this, Finset.card_range]

theorem gap_injOn (N : ℕ) :
    Set.InjOn (fun n : Fin m → ℕ => fun i : Fin m => gap n i) (labels m N) := by
  intro n hn n' hn' h
  have hn1 := (mem_labels.mp hn).2
  have hn1' := (mem_labels.mp hn').2
  funext i
  rw [← lab_coe n i, ← lab_coe n' i, lab_eq_sum_gap hn1, lab_eq_sum_gap hn1']
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < m := (Finset.mem_Ico.mp hk).2
  exact congrFun h ⟨k, hk'⟩

/-- The label sum, general form: summing products of powers `q_k ^ (n_k - n_{k+1})` over
antitone labels bounded by `N` is at most the product of the truncated geometric sums. -/
theorem sum_labels_prod_le (m N : ℕ) (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) :
    ∑ n ∈ labels m N, ∏ k ∈ range m, q k ^ gap n k ≤
      ∏ k ∈ range m, ∑ d ∈ range (N + 1), q k ^ d := by
  classical
  have hsub : (labels m N).image (fun n : Fin m → ℕ => fun i : Fin m => gap n i) ⊆
      Fintype.piFinset fun _ : Fin m => range (N + 1) := by
    intro δ hδ
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hδ
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.sub_le _ _).trans (lab_le_of_mem_labels hn i)
  calc ∑ n ∈ labels m N, ∏ k ∈ range m, q k ^ gap n k
      = ∑ n ∈ labels m N, (fun δ : Fin m → ℕ => ∏ i : Fin m, q i ^ δ i)
          (fun i : Fin m => gap n i) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.prod_range]
    _ = ∑ δ ∈ (labels m N).image (fun n : Fin m → ℕ => fun i : Fin m => gap n i),
          ∏ i : Fin m, q i ^ δ i :=
        (Finset.sum_image (f := fun δ : Fin m → ℕ => ∏ i : Fin m, q i ^ δ i)
          (gap_injOn N)).symm
    _ ≤ ∑ δ ∈ Fintype.piFinset (fun _ : Fin m => range (N + 1)), ∏ i : Fin m, q i ^ δ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hq _) _)
    _ = ∏ i : Fin m, ∑ d ∈ range (N + 1), q i ^ d :=
        (Finset.prod_univ_sum (fun _ : Fin m => range (N + 1)) (fun i d => q i ^ d)).symm
    _ = _ := (Finset.prod_range (fun k => ∑ d ∈ range (N + 1), q k ^ d)).symm

/-- **Label-sum lemma.**  For `D : ℕ → ℕ`,
`∑_{N ≥ n₀ ≥ ⋯ ≥ n_{m-1} ≥ 0} ∏_{k < m} 2^{-(n_k - n_{k+1}) D_k} ≤ 2^m (N + 1)^{#{k < m : D_k = 0}}`. -/
theorem sum_labels_geom_le (m N : ℕ) (D : ℕ → ℕ) :
    ∑ n ∈ labels m N, ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * D k) ≤
      2 ^ m * ((N : ℝ) + 1) ^ #{k ∈ range m | D k = 0} := by
  have h1 : ∀ n : Fin m → ℕ, ∏ k ∈ range m, (1 / 2 : ℝ) ^ (gap n k * D k) =
      ∏ k ∈ range m, ((1 / 2 : ℝ) ^ D k) ^ gap n k := fun n =>
    Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
  simp_rw [h1]
  refine (sum_labels_prod_le m N (fun k => (1 / 2 : ℝ) ^ D k) (fun k => by positivity)).trans ?_
  have h2 : ∀ k ∈ range m, ∑ d ∈ range (N + 1), ((1 / 2 : ℝ) ^ D k) ^ d ≤
      if D k = 0 then (N : ℝ) + 1 else 2 := by
    intro k _
    split_ifs with hD
    · simp [hD]
    · have hq : (1 / 2 : ℝ) ^ D k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hD
      calc ∑ d ∈ range (N + 1), ((1 / 2 : ℝ) ^ D k) ^ d
          ≤ ∑ d ∈ range (N + 1), (1 / 2 : ℝ) ^ d :=
            Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) hq d
        _ ≤ 2 := sum_geometric_two_le _
  refine (Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun d _ => by positivity) h2).trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  gcongr
  all_goals first | exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le | norm_num

end Labels

/-! ### Single linkage (Kruskal) -/

section SingleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (d : V → V → ℝ)

/-- Pairs of vertices in different blocks. -/
def crossPairs (c : V → Finset V) : Finset (V × V) := univ.filter fun q => q.2 ∉ c q.1

/-- A cross pair at minimal distance (a fixed choice; an arbitrary pair if there is none). -/
noncomputable def closestPair (c : V → Finset V) : V × V :=
  if h : (crossPairs c).Nonempty then
    ((crossPairs c).exists_min_image (fun q => d q.1 q.2) h).choose
  else Classical.arbitrary _

theorem closestPair_spec {c : V → Finset V} (h : ∃ u v, v ∉ c u) :
    (closestPair d c).2 ∉ c (closestPair d c).1 ∧
      ∀ u v, v ∉ c u → d (closestPair d c).1 (closestPair d c).2 ≤ d u v := by
  obtain ⟨u, v, huv⟩ := h
  have hne : (crossPairs c).Nonempty := ⟨(u, v), by simp [crossPairs, huv]⟩
  have hspec := ((crossPairs c).exists_min_image (fun q => d q.1 q.2) hne).choose_spec
  unfold closestPair
  rw [dite_eq_left hne]
  refine ⟨by simpa [crossPairs] using hspec.1, fun u' v' h' => hspec.2 (u', v') ?_⟩
  simp [crossPairs, h']

/-- The partitions of the single-linkage history (block functions). -/
noncomputable def slState : ℕ → V → Finset V
  | 0 => fun v => {v}
  | k + 1 => mergeCl (slState k) (closestPair d (slState k)).1 (closestPair d (slState k)).2

/-- The closest cross pair at step `k` of single linkage. -/
noncomputable def slPair (k : ℕ) : V × V := closestPair d (slState d k)

/-- **The single-linkage history**: the merge chain of length `|V| - 1` obtained by merging,
at each step, two current blocks at minimal cross distance. -/
noncomputable def slChain : Fin (Fintype.card V - 1) → V × V := fun i => slPair d i

/-- The radius `r_k = d(a_k, b_k)` of step `k` of the single-linkage history. -/
noncomputable def slRadius (k : ℕ) : ℝ := d (slPair d k).1 (slPair d k).2

theorem slChain_apply (i : Fin (Fintype.card V - 1)) : slChain d i = slPair d i := rfl

omit [DecidableEq V] in
theorem card_sub_one_add_one : Fintype.card V - 1 + 1 = Fintype.card V := by
  have := Fintype.card_pos (α := V)
  omega

theorem chainCl_slChain : ∀ k, k ≤ Fintype.card V - 1 → chainCl (slChain d) k = slState d k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [chainCl_succ (slChain d) ⟨k, by omega⟩]
      simp only [slChain_apply, slPair]
      rw [chainCl_slChain k (by omega)]
      rfl

theorem slChain_valid : ChainValid (slChain d) := by
  have key : ∀ k, ∀ i : Fin (Fintype.card V - 1), (i : ℕ) = k →
      (slChain d i).2 ∉ chainCl (slChain d) i (slChain d i).1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hik' : k ≤ Fintype.card V - 1 := by have := i.isLt; omega
      have hcard := card_chainCl_of_lt (slChain d) k hik' (fun j hj => ih j hj j rfl)
      have h2 : 2 ≤ #(univ.image (chainCl (slChain d) k)) := by
        have := i.isLt; have := card_sub_one_add_one (V := V); omega
      obtain ⟨u, v, huv⟩ := (isBlockFn_chainCl _ k).exists_not_mem_of_two_le h2
      rw [chainCl_slChain d k hik'] at huv
      have := (closestPair_spec d ⟨u, v, huv⟩).1
      rw [slChain_apply, slPair, chainCl_slChain d i (by omega), hik]
      exact this
  exact fun i => key i i rfl

/-- **Fact (a)**: two vertices in different blocks of `P_i` are at distance at least the
radius `r_i` of step `i`. -/
theorem slRadius_le (i : Fin (Fintype.card V - 1)) {u v : V}
    (huv : v ∉ chainCl (slChain d) i u) : slRadius d i ≤ d u v := by
  rw [chainCl_slChain d i i.isLt.le] at huv
  exact (closestPair_spec d ⟨u, v, huv⟩).2 u v huv

theorem slRadius_succ_le {k : ℕ} (hk : k + 1 < Fintype.card V - 1) :
    slRadius d k ≤ slRadius d (k + 1) := by
  have hv := slChain_valid d ⟨k + 1, hk⟩
  simp only [slChain_apply] at hv
  have hv' : (slPair d (k + 1)).2 ∉ chainCl (slChain d) k (slPair d (k + 1)).1 :=
    fun h => hv (chainCl_subset_succ _ k _ h)
  exact slRadius_le d ⟨k, by omega⟩ hv'

/-- **Fact (b)**: the single-linkage radii are nondecreasing. -/
theorem slRadius_mono {i j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card V - 1) :
    slRadius d i ≤ slRadius d j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (slRadius_succ_le d hj)

end SingleLinkage

end Anderson4D.Prop36
