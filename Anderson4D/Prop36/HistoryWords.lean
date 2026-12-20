module

public import Anderson4D.Prop36.Diagram
public import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Merge histories: an abstract layer and a word model of two-chain diagrams

This file prepares the counting of `twoChainHistorySum` (blueprint node D6).

* `Prop36.hist` is the merge-history count of `ChainDiagram.histories`, abstracted over
  the edge-count function `e : Finset α → Finset α → ℕ`; `hist_transfer` transports
  history counts along a map of blocks which preserves merges and edge counts.
* `Prop36.TD n` is a two-chain diagram on `n` slots in *word form*: the slots are the
  natural numbers `0, …, n - 1`, chain one is `0, …, s - 1`, chain two is `s, …, n - 1`,
  and the matching is an involution `f : ℕ → ℕ` (normalised to the identity off `[0, n)`).
  It carries the admissibility predicate `TD.Adm` and the history count `TD.h`.
* `twoChainHistorySum_eq_sum_TD`: `twoChainHistorySum a b` is the sum of `h` over the
  admissible word diagrams on `a + b` slots with split `a`.
-/

namespace Anderson4D

namespace Prop36

open Finset

/-! ### Abstract merge histories -/

section Abstract

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Merge two blocks of a partition (generic version of `ChainDiagram.mergeBlocks`). -/
def mergeB (P : Finset (Finset α)) (A B : Finset α) : Finset (Finset α) :=
  insert (A ∪ B) ((P.erase A).erase B)

theorem mergeB_comm (P : Finset (Finset α)) (A B : Finset α) :
    mergeB P A B = mergeB P B A := by
  unfold mergeB
  rw [Finset.union_comm, Finset.erase_right_comm]

/-- Number of merge histories of length `k` from the partition `P`, for an abstract
symmetric edge count `e`. -/
def hist (e : Finset α → Finset α → ℕ) (he : ∀ A B, e A B = e B A) :
    ℕ → Finset (Finset α) → ℕ
  | 0, _ => 1
  | k + 1, P =>
      ∑ z ∈ P.sym2.filter (fun z => ¬ z.IsDiag),
        Sym2.lift
          ⟨fun A B => if e A B = 2 then hist e he k (mergeB P A B) else 0,
           fun A B => by dsimp only; rw [he, mergeB_comm]⟩ z

theorem hist_zero (e : Finset α → Finset α → ℕ) (he) (P : Finset (Finset α)) :
    hist e he 0 P = 1 := rfl

theorem hist_succ (e : Finset α → Finset α → ℕ) (he) (k : ℕ) (P : Finset (Finset α)) :
    hist e he (k + 1) P = ∑ z ∈ P.sym2.filter (fun z => ¬ z.IsDiag),
        Sym2.lift
          ⟨fun A B => if e A B = 2 then hist e he k (mergeB P A B) else 0,
           fun A B => by dsimp only; rw [he, mergeB_comm]⟩ z := rfl

theorem ChainDiagram.histories_eq_hist {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) :
    ∀ (k : ℕ) (P : Finset (Finset (Slot m))),
      Γ.histories k P = hist Γ.edgesBetween Γ.edgesBetween_comm k P
  | 0, _ => rfl
  | k + 1, P => by
      rw [ChainDiagram.histories, hist_succ]
      refine Finset.sum_congr rfl fun z _ => ?_
      induction z using Sym2.ind with
      | _ A B =>
        simp only [Sym2.lift_mk]
        rw [ChainDiagram.histories_eq_hist Γ k]
        rfl

/-- Image of a finset of blocks under a map which is injective on the blocks, with one
block erased. -/
theorem image_erase_of_injOn (Φ : Finset β → Finset α) (P : Finset (Finset β))
    (A : Finset β) (hinj : ∀ B ∈ P, Φ B = Φ A → B = A) :
    (P.image Φ).erase (Φ A) = (P.erase A).image Φ := by
  ext X
  simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hX, C, hC, rfl⟩
    exact ⟨C, ⟨fun h => hX (h ▸ rfl), hC⟩, rfl⟩
  · rintro ⟨C, ⟨hCA, hC⟩, rfl⟩
    exact ⟨fun h => hCA (hinj C hC h), C, hC, rfl⟩

/-- **Transfer of merge histories.**  If `Φ` maps the blocks of `β` injectively to blocks of
`α`, commutes with unions and carries the edge count `e'` to `e` on disjoint blocks, then
it carries histories from any partition into good, pairwise disjoint blocks. -/
theorem hist_transfer (e : Finset α → Finset α → ℕ) (he : ∀ A B, e A B = e B A)
    (e' : Finset β → Finset β → ℕ) (he' : ∀ A B, e' A B = e' B A)
    (Φ : Finset β → Finset α) (G : Finset β → Prop)
    (hG : ∀ A B, G A → G B → G (A ∪ B))
    (hinj : ∀ A B, G A → G B → Φ A = Φ B → A = B)
    (hunion : ∀ A B, G A → G B → Φ (A ∪ B) = Φ A ∪ Φ B)
    (hedge : ∀ A B, G A → G B → Disjoint A B → e (Φ A) (Φ B) = e' A B) :
    ∀ (k : ℕ) (P : Finset (Finset β)), (∀ A ∈ P, G A) →
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
      hist e he k (P.image Φ) = hist e' he' k P := by
  intro k
  induction k with
  | zero => intro P _ _; rfl
  | succ k ih =>
    intro P hPG hPd
    rw [hist_succ, hist_succ]
    symm
    refine Finset.sum_nbij (Sym2.map Φ) ?_ ?_ ?_ ?_
    · intro z hz
      induction z using Sym2.ind with
      | _ A B =>
        simp only [mem_filter, mem_sym2_iff, Sym2.mem_iff, Sym2.mk_isDiag_iff,
          forall_eq_or_imp, forall_eq] at hz
        simp only [Sym2.map_mk, mem_filter, mem_sym2_iff, Sym2.mem_iff,
          Sym2.mk_isDiag_iff, forall_eq_or_imp, forall_eq, mem_image]
        exact ⟨⟨⟨A, hz.1.1, rfl⟩, ⟨B, hz.1.2, rfl⟩⟩,
          fun h => hz.2 (hinj A B (hPG A hz.1.1) (hPG B hz.1.2) h)⟩
    · intro z hz w hw hzw
      simp only [coe_filter, mem_sym2_iff, Set.mem_ofPred_eq] at hz hw
      have hinjP : ∀ a ∈ P, ∀ b ∈ P, Φ a = Φ b → a = b :=
        fun a ha b hb => hinj a b (hPG a ha) (hPG b hb)
      induction z using Sym2.ind with
      | _ A B =>
      induction w using Sym2.ind with
      | _ C D =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hzw
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hz hw
        rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinjP A hz.1.1 C hw.1.1 h1, hinjP B hz.1.2 D hw.1.2 h2]
        · rw [hinjP A hz.1.1 D hw.1.2 h1, hinjP B hz.1.2 C hw.1.1 h2, Sym2.eq_swap]
    · intro z hz
      simp only [coe_filter, mem_sym2_iff, Set.mem_ofPred_eq] at hz
      induction z using Sym2.ind with
      | _ X Y =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_image,
          Sym2.mk_isDiag_iff] at hz
        obtain ⟨⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩, hne⟩ := hz
        refine ⟨s(A, B), ?_, by simp⟩
        simp only [coe_filter, mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          Sym2.mk_isDiag_iff, Set.mem_ofPred_eq]
        exact ⟨⟨hA, hB⟩, fun h => hne (h ▸ rfl)⟩
    · intro z hz
      induction z using Sym2.ind with
      | _ A B =>
        simp only [mem_filter, mem_sym2_iff, Sym2.mem_iff, Sym2.mk_isDiag_iff,
          forall_eq_or_imp, forall_eq] at hz
        obtain ⟨⟨hA, hB⟩, hAB⟩ := hz
        simp only [Sym2.lift_mk, Sym2.map_mk]
        have hd : Disjoint A B := hPd A hA B hB hAB
        rw [hedge A B (hPG A hA) (hPG B hB) hd]
        split_ifs with h2
        · have hinjP : ∀ a ∈ P, ∀ b ∈ P, Φ a = Φ b → a = b :=
            fun a ha b hb => hinj a b (hPG a ha) (hPG b hb)
          have hmerge : mergeB (P.image Φ) (Φ A) (Φ B) = (mergeB P A B).image Φ := by
            unfold mergeB
            rw [Finset.image_insert, hunion A B (hPG A hA) (hPG B hB),
              image_erase_of_injOn Φ P A (fun C hC h => hinjP C hC A hA h),
              image_erase_of_injOn Φ (P.erase A) B
                (fun C hC h => hinjP C (mem_of_mem_erase hC) B hB h)]
          rw [hmerge, ih]
          · intro C hC
            unfold mergeB at hC
            rcases mem_insert.1 hC with rfl | hC
            · exact hG A B (hPG A hA) (hPG B hB)
            · exact hPG C (mem_of_mem_erase (mem_of_mem_erase hC))
          · intro C hC D hD hCD
            unfold mergeB at hC hD
            rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
            · exact absurd rfl hCD
            · have hDA : D ≠ A := (ne_of_mem_erase (mem_of_mem_erase hD))
              have hDB : D ≠ B := ne_of_mem_erase hD
              have hD' := mem_of_mem_erase (mem_of_mem_erase hD)
              exact Finset.disjoint_union_left.2
                ⟨hPd A hA D hD' (Ne.symm hDA), hPd B hB D hD' (Ne.symm hDB)⟩
            · have hCA : C ≠ A := (ne_of_mem_erase (mem_of_mem_erase hC))
              have hCB : C ≠ B := ne_of_mem_erase hC
              have hC' := mem_of_mem_erase (mem_of_mem_erase hC)
              exact Finset.disjoint_union_right.2
                ⟨hPd C hC' A hA hCA, hPd C hC' B hB hCB⟩
            · exact hPd C (mem_of_mem_erase (mem_of_mem_erase hC))
                D (mem_of_mem_erase (mem_of_mem_erase hD)) hCD
        · rfl

end Abstract

/-! ### Word diagrams -/

/-- A two-chain diagram on `n` slots in *word form*: slots `0, …, n - 1`, the first chain is
`0, …, s - 1`, and the matching is the involution `f` (the identity off `[0, n)`). -/
@[ext]
structure TD (n : ℕ) where
  /-- Length of the first chain. -/
  s : ℕ
  /-- The matching. -/
  f : ℕ → ℕ
  s_le : s ≤ n
  f_lt : ∀ i < n, f i < n
  f_f : ∀ i < n, f (f i) = i
  f_ne : ∀ i < n, f i ≠ i
  f_ge : ∀ i, n ≤ i → f i = i

namespace TD

variable {n : ℕ}

theorem f_inj (D : TD n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : D.f i = D.f j) :
    i = j := by
  rw [← D.f_f i hi, h, D.f_f j hj]

noncomputable instance : Fintype (TD n) :=
  Fintype.ofInjective
    (fun D : TD n => ((⟨D.s, Nat.lt_succ_of_le D.s_le⟩ : Fin (n + 1)),
      fun i : Fin n => (⟨D.f i, D.f_lt i i.2⟩ : Fin n)))
    (by
      intro D D' h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      ext1
      · exact h1
      · funext i
        by_cases hi : i < n
        · have := congrFun h2 ⟨i, hi⟩
          simpa using this
        · rw [D.f_ge i (by omega), D'.f_ge i (by omega)])

/-- The effective vertex of a slot: the smaller slot of its pair. -/
def vtx (D : TD n) (i : ℕ) : ℕ := min i (D.f i)

/-- The effective vertices (smaller slots of the pairs). -/
def verts (D : TD n) : Finset ℕ := (range n).filter fun i => i < D.f i

/-- Green edges `(i, i + 1)`, indexed by `i`. -/
def green (D : TD n) : Finset ℕ := (range n).filter fun i => i + 1 < n ∧ i + 1 ≠ D.s

/-- Number of Green edges between the vertex sets `A` and `B`. -/
def edges (D : TD n) (A B : Finset ℕ) : ℕ :=
  (D.green.filter fun i =>
    (D.vtx i ∈ A ∧ D.vtx (i + 1) ∈ B) ∨ (D.vtx i ∈ B ∧ D.vtx (i + 1) ∈ A)).card

theorem edges_comm (D : TD n) (A B : Finset ℕ) : D.edges A B = D.edges B A := by
  unfold edges
  congr 1
  exact Finset.filter_congr fun _ _ => or_comm

/-- The partition of the vertices into singletons. -/
def sing (D : TD n) : Finset (Finset ℕ) := D.verts.image fun v => {v}

/-- The number of ranked double-edge merge histories. -/
def h (D : TD n) : ℕ := hist D.edges D.edges_comm (D.verts.card - 1) D.sing

/-- `[a, b]` is a closed run of consecutive slots inside one chain. -/
def Closed (D : TD n) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < n ∧ (b < D.s ∨ D.s ≤ a) ∧ ∀ i < b + 1, a ≤ i → a ≤ D.f i ∧ D.f i ≤ b

/-- No closed run. -/
def Adm (D : TD n) : Prop := ∀ a < n, ∀ b < n, ¬ D.Closed a b

instance (D : TD n) (a b : ℕ) : Decidable (D.Closed a b) := by
  unfold Closed; infer_instance

instance (D : TD n) : Decidable D.Adm := by
  unfold Adm; infer_instance

theorem adm_iff (D : TD n) : D.Adm ↔ ∀ a b, ¬ D.Closed a b := by
  constructor
  · intro h a b hc
    exact h a (by have := hc.1; have := hc.2.1; omega) b hc.2.1 hc
  · intro h a _ b _
    exact h a b

theorem mem_verts (D : TD n) {i : ℕ} : i ∈ D.verts ↔ i < n ∧ i < D.f i := by
  simp [verts]

theorem mem_green (D : TD n) {i : ℕ} : i ∈ D.green ↔ i + 1 < n ∧ i + 1 ≠ D.s := by
  simp only [green, mem_filter, mem_range]
  omega

theorem vtx_eq_iff (D : TD n) {r i : ℕ} (hr : r ∈ D.verts) (hi : i < n) :
    D.vtx i = r ↔ i = r ∨ i = D.f r := by
  rw [mem_verts] at hr
  unfold vtx
  constructor
  · intro h
    rcases le_total i (D.f i) with h' | h'
    · left; rw [min_eq_left h'] at h; exact h
    · right; rw [min_eq_right h'] at h; rw [← h, D.f_f i hi]
  · rintro (rfl | rfl)
    · exact min_eq_left hr.2.le
    · rw [D.f_f r hr.1]; exact min_eq_right hr.2.le

theorem vtx_mem (D : TD n) {i : ℕ} (hi : i < n) : D.vtx i ∈ D.verts := by
  rw [mem_verts]; unfold vtx
  rcases lt_or_gt_of_ne (D.f_ne i hi) with h | h
  · rw [min_eq_right h.le]; exact ⟨D.f_lt i hi, by rw [D.f_f i hi]; exact h⟩
  · rw [min_eq_left h.le]; exact ⟨hi, h⟩

theorem vtx_of_mem (D : TD n) {r : ℕ} (hr : r ∈ D.verts) : D.vtx r = r :=
  (D.vtx_eq_iff hr ((D.mem_verts).1 hr).1).2 (Or.inl rfl)

theorem vtx_f (D : TD n) {i : ℕ} (hi : i < n) : D.vtx (D.f i) = D.vtx i := by
  unfold vtx; rw [D.f_f i hi, min_comm]

theorem vtx_lt (D : TD n) {i : ℕ} (hi : i < n) : D.vtx i < n :=
  ((D.mem_verts).1 (D.vtx_mem hi)).1

theorem verts_eq_image (D : TD n) : D.verts = (range n).image D.vtx := by
  ext r; constructor
  · intro hr; exact mem_image.2 ⟨r, mem_range.2 ((D.mem_verts).1 hr).1, D.vtx_of_mem hr⟩
  · intro hr; obtain ⟨i, hi, rfl⟩ := mem_image.1 hr; exact D.vtx_mem (mem_range.1 hi)

theorem two_mul_card_verts (D : TD n) : 2 * D.verts.card = n := by
  have h1 : ((range n).filter fun i => ¬ i < D.f i).card = D.verts.card := by
    apply Finset.card_nbij' D.f D.f
    · intro i hi
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [verts, coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨D.f_lt i hi.1, ?_⟩
      rw [D.f_f i hi.1]
      have := D.f_ne i hi.1
      omega
    · intro i hi
      simp only [verts, coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨D.f_lt i hi.1, ?_⟩
      rw [D.f_f i hi.1]
      omega
    · intro i hi
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      exact D.f_f i hi.1
    · intro i hi
      simp only [verts, coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      exact D.f_f i hi.1
  have h2 : ((range n).filter fun i => i < D.f i).card +
      ((range n).filter fun i => ¬ i < D.f i).card = n := by
    rw [Finset.card_filter_add_card_filter_not, card_range]
  rw [h1] at h2
  unfold verts at h2 ⊢
  omega

theorem card_verts (D : TD n) : D.verts.card = n / 2 := by
  have := D.two_mul_card_verts
  omega

end TD

/-! ### From chain diagrams to word diagrams -/

section Transport

variable {a b : ℕ}

/-- Position of a slot in the concatenation of the two chains. -/
def toNat (x : Slot (twoChains a b)) : ℕ := if x.1 = 0 then x.2.val else a + x.2.val

/-- The slot at a position of the concatenation. -/
def fromNat (a b k : ℕ) (hk : k < a + b) : Slot (twoChains a b) :=
  if h : k < a then ⟨0, ⟨k, h⟩⟩ else ⟨1, ⟨k - a, by simp [twoChains]; omega⟩⟩

theorem toNat_zero (i : Fin (twoChains a b 0)) : toNat (⟨0, i⟩ : Slot (twoChains a b)) = i.val :=
  rfl

theorem toNat_one (i : Fin (twoChains a b 1)) :
    toNat (⟨1, i⟩ : Slot (twoChains a b)) = a + i.val := rfl

theorem toNat_lt (x : Slot (twoChains a b)) : toNat x < a + b := by
  match x with
  | ⟨⟨0, _⟩, i⟩ => have := i.2; simp [toNat, twoChains] at this ⊢; omega
  | ⟨⟨1, _⟩, i⟩ => have := i.2; simp [toNat, twoChains] at this ⊢; omega

theorem toNat_lt_iff (x : Slot (twoChains a b)) : toNat x < a ↔ x.1 = 0 := by
  match x with
  | ⟨⟨0, _⟩, i⟩ => have := i.2; simp [toNat, twoChains] at this ⊢; omega
  | ⟨⟨1, _⟩, i⟩ => simp [toNat]

theorem toNat_fromNat (k : ℕ) (hk : k < a + b) : toNat (fromNat a b k hk) = k := by
  unfold fromNat
  split_ifs with h
  · rfl
  · show a + (k - a) = k; omega

theorem toNat_injective : Function.Injective (toNat : Slot (twoChains a b) → ℕ) := by
  intro x y hxy
  match x, y with
  | ⟨⟨0, _⟩, i⟩, ⟨⟨0, _⟩, i'⟩ =>
    have : i.val = i'.val := by simp [toNat] at hxy; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
  | ⟨⟨1, _⟩, i⟩, ⟨⟨1, _⟩, i'⟩ =>
    have : i.val = i'.val := by simp [toNat] at hxy; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
  | ⟨⟨0, _⟩, i⟩, ⟨⟨1, _⟩, i'⟩ =>
    have := i.2; simp [toNat, twoChains] at hxy this; omega
  | ⟨⟨1, _⟩, i⟩, ⟨⟨0, _⟩, i'⟩ =>
    have := i'.2; simp [toNat, twoChains] at hxy this; omega

theorem fromNat_eq_iff (k : ℕ) (hk : k < a + b) (x : Slot (twoChains a b)) :
    fromNat a b k hk = x ↔ k = toNat x := by
  constructor
  · rintro rfl; rw [toNat_fromNat]
  · intro h; apply toNat_injective; rw [toNat_fromNat, h]

theorem fromNat_toNat (x : Slot (twoChains a b)) (hk : toNat x < a + b) :
    fromNat a b (toNat x) hk = x := (fromNat_eq_iff _ _ _).2 rfl

theorem slotKey_le_iff (x y : Slot (twoChains a b)) :
    ChainDiagram.slotKey x ≤ ChainDiagram.slotKey y ↔ toNat x ≤ toNat y := by
  unfold ChainDiagram.slotKey
  rw [Prod.Lex.toLex_le_toLex]
  match x, y with
  | ⟨⟨0, _⟩, i⟩, ⟨⟨0, _⟩, i'⟩ => simp [toNat]
  | ⟨⟨1, _⟩, i⟩, ⟨⟨1, _⟩, i'⟩ => simp [toNat]
  | ⟨⟨0, _⟩, i⟩, ⟨⟨1, _⟩, i'⟩ =>
    have := i.2; simp [toNat, twoChains] at this ⊢; omega
  | ⟨⟨1, _⟩, i⟩, ⟨⟨0, _⟩, i'⟩ =>
    have := i'.2; simp [toNat, twoChains] at this ⊢; omega

theorem mem_greenEdges_iff (Γ : ChainDiagram (twoChains a b)) (x : Slot (twoChains a b)) :
    x ∈ Γ.greenEdges ↔ toNat x + 1 < a + b ∧ toNat x + 1 ≠ a := by
  unfold ChainDiagram.greenEdges
  simp only [mem_filter, mem_univ, true_and]
  match x with
  | ⟨⟨0, _⟩, i⟩ => have := i.2; simp [toNat, twoChains] at this ⊢; omega
  | ⟨⟨1, _⟩, i⟩ => have := i.2; simp [toNat, twoChains] at this ⊢; omega

theorem toNat_nextSlot (x : Slot (twoChains a b)) (h : x.2.val + 1 < twoChains a b x.1) :
    toNat (ChainDiagram.nextSlot x) = toNat x + 1 := by
  unfold ChainDiagram.nextSlot
  rw [dite_eq_left h]
  match x with
  | ⟨⟨0, _⟩, i⟩ => simp [toNat]
  | ⟨⟨1, _⟩, i⟩ => simp [toNat]; omega

/-- The word form of a chain diagram. -/
def toTD (Γ : ChainDiagram (twoChains a b)) : TD (a + b) where
  s := a
  f k := if hk : k < a + b then toNat (Γ.partner (fromNat a b k hk)) else k
  s_le := Nat.le_add_right a b
  f_lt k hk := by rw [dite_eq_left hk]; exact toNat_lt _
  f_f k hk := by
    rw [dite_eq_left hk, dite_eq_left (toNat_lt _), fromNat_toNat, Γ.partner_partner, toNat_fromNat]
  f_ne k hk := by
    rw [dite_eq_left hk]
    intro h
    apply Γ.partner_ne (fromNat a b k hk)
    apply toNat_injective
    rw [h, toNat_fromNat]
  f_ge k hk := by rw [dite_eq_right (by omega)]

theorem toTD_f_toNat (Γ : ChainDiagram (twoChains a b)) (x : Slot (twoChains a b)) :
    (toTD Γ).f (toNat x) = toNat (Γ.partner x) := by
  show (if hk : toNat x < a + b then _ else _) = _
  rw [dite_eq_left (toNat_lt x), fromNat_toNat]

/-- The chain diagram of a word diagram. -/
def ofTD (D : TD (a + b)) : ChainDiagram (twoChains a b) where
  partner x := fromNat a b (D.f (toNat x)) (D.f_lt _ (toNat_lt x))
  partner_partner x := by
    apply toNat_injective
    rw [toNat_fromNat, toNat_fromNat, D.f_f _ (toNat_lt x)]
  partner_ne x := by
    intro h
    have := congrArg toNat h
    rw [toNat_fromNat] at this
    exact D.f_ne _ (toNat_lt x) this

theorem toNat_ofTD_partner (D : TD (a + b)) (x : Slot (twoChains a b)) :
    toNat ((ofTD D).partner x) = D.f (toNat x) :=
  toNat_fromNat (D.f (toNat x)) (D.f_lt _ (toNat_lt x))

theorem ofTD_toTD (Γ : ChainDiagram (twoChains a b)) : ofTD (toTD Γ) = Γ := by
  ext1; funext x
  apply toNat_injective
  rw [toNat_ofTD_partner, toTD_f_toNat]

theorem toTD_ofTD (D : TD (a + b)) (hD : D.s = a) : toTD (ofTD D) = D := by
  ext1
  · exact hD.symm
  · funext k
    show (if hk : k < a + b then _ else _) = _
    split_ifs with hk
    · rw [toNat_ofTD_partner, toNat_fromNat]
    · rw [D.f_ge k (by omega)]

/-- Chain diagrams on `(a, b)` are the word diagrams on `a + b` slots with split `a`. -/
def tdEquiv : ChainDiagram (twoChains a b) ≃ {D : TD (a + b) // D.s = a} where
  toFun Γ := ⟨toTD Γ, rfl⟩
  invFun D := ofTD D.1
  left_inv Γ := ofTD_toTD Γ
  right_inv D := Subtype.ext (toTD_ofTD D.1 D.2)

theorem toNat_vertex (Γ : ChainDiagram (twoChains a b)) (x : Slot (twoChains a b)) :
    toNat (Γ.vertex x) = (toTD Γ).vtx (toNat x) := by
  unfold ChainDiagram.vertex TD.vtx
  rw [toTD_f_toNat]
  by_cases h : ChainDiagram.slotKey x ≤ ChainDiagram.slotKey (Γ.partner x)
  · rw [ite_eq_left h]
    rw [slotKey_le_iff] at h
    exact (min_eq_left h).symm
  · rw [ite_eq_right h]
    rw [slotKey_le_iff] at h
    exact (min_eq_right (by omega)).symm

theorem vertices_image (Γ : ChainDiagram (twoChains a b)) :
    Γ.vertices.image toNat = (toTD Γ).verts := by
  rw [TD.verts_eq_image]
  unfold ChainDiagram.vertices
  rw [Finset.image_image]
  ext k
  simp only [mem_image, mem_univ, true_and, Function.comp, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨toNat x, toNat_lt x, (toNat_vertex Γ x).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨fromNat a b i hi, ?_⟩
    rw [toNat_vertex, toNat_fromNat]

theorem edgesBetween_eq (Γ : ChainDiagram (twoChains a b)) (A B : Finset (Slot (twoChains a b))) :
    Γ.edgesBetween A B = (toTD Γ).edges (A.image toNat) (B.image toNat) := by
  unfold ChainDiagram.edgesBetween TD.edges
  have hmem : ∀ (X : Finset (Slot (twoChains a b))) (x : Slot (twoChains a b)),
      toNat x ∈ X.image toNat ↔ x ∈ X := fun X x =>
    toNat_injective.mem_finset_image
  refine Finset.card_bij' (fun x _ => toNat x)
    (fun k hk => fromNat a b k (by
      simp only [mem_filter] at hk; have := (TD.mem_green _).1 hk.1; omega)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨hg, hx⟩ := hx
    have hg' := (mem_greenEdges_iff Γ x).1 hg
    refine ⟨(TD.mem_green _).2 ⟨hg'.1, hg'.2⟩, ?_⟩
    have hnext : x.2.val + 1 < twoChains a b x.1 := by
      unfold ChainDiagram.greenEdges at hg; simpa using hg
    rw [← toNat_vertex, ← toNat_nextSlot x hnext, ← toNat_vertex, hmem, hmem, hmem, hmem]
    exact hx
  · intro k hk
    simp only [mem_filter] at hk ⊢
    obtain ⟨hg, hk⟩ := hk
    have hg' := (TD.mem_green _).1 hg
    have hka : k < a + b := by omega
    have hgx : fromNat a b k hka ∈ Γ.greenEdges := by
      rw [mem_greenEdges_iff, toNat_fromNat]; exact ⟨hg'.1, hg'.2⟩
    have hnext : (fromNat a b k hka).2.val + 1 < twoChains a b (fromNat a b k hka).1 := by
      unfold ChainDiagram.greenEdges at hgx; simpa using hgx
    refine ⟨hgx, ?_⟩
    rw [← hmem, ← hmem B, ← hmem B, ← hmem A, toNat_vertex, toNat_vertex,
      toNat_nextSlot _ hnext, toNat_fromNat]
    exact hk
  · intro x _
    exact fromNat_toNat x _
  · intro k _
    exact toNat_fromNat k _

theorem bubbleHistories_eq (Γ : ChainDiagram (twoChains a b)) :
    Γ.bubbleHistories = (toTD Γ).h := by
  unfold ChainDiagram.bubbleHistories TD.h
  rw [ChainDiagram.histories_eq_hist]
  have hcard : Γ.vertices.card = (toTD Γ).verts.card := by
    rw [← vertices_image, card_image_of_injective _ toNat_injective]
  have hsing : (toTD Γ).sing = Γ.singletonPartition.image (Finset.image toNat) := by
    unfold TD.sing ChainDiagram.singletonPartition
    rw [← vertices_image, Finset.image_image, Finset.image_image]
    rfl
  rw [hcard, hsing]
  symm
  refine hist_transfer _ _ _ _ (Finset.image toNat) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun A B _ _ h => Finset.image_injective toNat_injective h)
    (fun A B _ _ => Finset.image_union A B)
    (fun A B _ _ _ => (edgesBetween_eq Γ A B).symm) _ _ (fun _ _ => trivial) ?_
  intro A hA B hB hAB
  unfold ChainDiagram.singletonPartition at hA hB
  obtain ⟨u, -, rfl⟩ := mem_image.1 hA
  obtain ⟨w, -, rfl⟩ := mem_image.1 hB
  rw [Finset.disjoint_singleton]
  exact fun h => hAB (h ▸ rfl)

theorem admissible_iff (Γ : ChainDiagram (twoChains a b)) :
    Γ.Admissible ↔ (toTD Γ).Adm := by
  rw [TD.adm_iff]
  constructor
  · intro hΓ lo hi hc
    obtain ⟨hlohi, hhi, hch, hcl⟩ := hc
    have hs : (toTD Γ).s = a := rfl
    rw [hs] at hch
    rcases hch with hch | hch
    · -- the run lies in the first chain
      refine hΓ 0 ⟨lo, by simp [twoChains]; omega⟩ ⟨hi, by simp [twoChains]; omega⟩
        ⟨Fin.mk_le_mk.2 hlohi, ?_⟩
      intro i hlo hhi'
      have hi1 : i.val < twoChains a b 0 := i.2
      simp only [twoChains] at hi1
      have hcl' := hcl i.val (by rw [Fin.le_def] at hhi'; simp at hhi'; omega)
        (by rw [Fin.le_def] at hlo; simpa using hlo)
      have hx : toNat (⟨0, i⟩ : Slot (twoChains a b)) = i.val := rfl
      rw [← hx, toTD_f_toNat] at hcl'
      generalize Γ.partner ⟨0, i⟩ = p at hcl' ⊢
      obtain ⟨j, i'⟩ := p
      have hj : j = 0 := (toNat_lt_iff ⟨j, i'⟩).1 (by omega)
      subst hj
      simp only [toNat_zero] at hcl'
      refine ⟨i', rfl, ?_, ?_⟩ <;> simp only [Fin.le_def] <;> omega
    · refine hΓ 1 ⟨lo - a, by simp [twoChains]; omega⟩ ⟨hi - a, by simp [twoChains]; omega⟩
        ⟨Fin.mk_le_mk.2 (by omega), ?_⟩
      intro i hlo hhi'
      rw [Fin.le_def] at hlo hhi'
      simp only at hlo hhi'
      have hcl' := hcl (a + i.val) (by omega) (by omega)
      have hx : toNat (⟨1, i⟩ : Slot (twoChains a b)) = a + i.val := rfl
      rw [← hx, toTD_f_toNat] at hcl'
      generalize Γ.partner ⟨1, i⟩ = p at hcl' ⊢
      obtain ⟨j, i'⟩ := p
      have hj : j ≠ 0 := fun h => by
        have := (toNat_lt_iff ⟨j, i'⟩).2 h
        omega
      have hj1 : j = 1 := by omega
      subst hj1
      simp only [toNat_one] at hcl'
      refine ⟨i', rfl, ?_, ?_⟩ <;> simp only [Fin.le_def] <;> omega
  · intro hD j lo hi hc
    obtain ⟨hlohi, hcl⟩ := hc
    apply hD (toNat ⟨j, lo⟩) (toNat ⟨j, hi⟩)
    have hs : (toTD Γ).s = a := rfl
    refine ⟨?_, toNat_lt _, ?_, ?_⟩
    · rw [← slotKey_le_iff]
      unfold ChainDiagram.slotKey
      rw [Prod.Lex.toLex_le_toLex]
      exact Or.inr ⟨rfl, hlohi⟩
    · rw [hs]
      match j, lo, hi with
      | ⟨0, _⟩, lo, hi => left; have := hi.2; simp [toNat, twoChains] at this ⊢; omega
      | ⟨1, _⟩, lo, hi => right; simp [toNat]
    · intro k hk hlok
      have hka : k < a + b := lt_of_lt_of_le hk (toNat_lt _)
      have hkx := toNat_fromNat k hka
      set x := fromNat a b k hka with hxdef
      -- `x` lies in the run
      have hxrun : ∃ i : Fin (twoChains a b j), x = ⟨j, i⟩ ∧ lo ≤ i ∧ i ≤ hi := by
        obtain ⟨jx, ix⟩ := x
        match j, lo, hi, jx, ix with
        | ⟨0, _⟩, lo, hi, ⟨0, _⟩, ix =>
          refine ⟨ix, rfl, ?_, ?_⟩ <;> rw [Fin.le_def] <;>
            simp [toNat] at hkx hk hlok <;> omega
        | ⟨1, _⟩, lo, hi, ⟨1, _⟩, ix =>
          refine ⟨ix, rfl, ?_, ?_⟩ <;> rw [Fin.le_def] <;>
            simp [toNat] at hkx hk hlok <;> omega
        | ⟨0, _⟩, lo, hi, ⟨1, _⟩, ix =>
          have := hi.2; simp [toNat, twoChains] at hkx hk this; omega
        | ⟨1, _⟩, lo, hi, ⟨0, _⟩, ix =>
          have := ix.2; simp [toNat, twoChains] at hkx hlok this; omega
      obtain ⟨i, hxi, hloi, hihi⟩ := hxrun
      obtain ⟨i', hi', hloi', hihi'⟩ := hcl i hloi hihi
      rw [← hkx, toTD_f_toNat, hxi, hi']
      have h1 : ChainDiagram.slotKey (⟨j, lo⟩ : Slot (twoChains a b)) ≤
          ChainDiagram.slotKey (⟨j, i'⟩ : Slot (twoChains a b)) := by
        unfold ChainDiagram.slotKey; rw [Prod.Lex.toLex_le_toLex]; exact Or.inr ⟨rfl, hloi'⟩
      have h2 : ChainDiagram.slotKey (⟨j, i'⟩ : Slot (twoChains a b)) ≤
          ChainDiagram.slotKey (⟨j, hi⟩ : Slot (twoChains a b)) := by
        unfold ChainDiagram.slotKey; rw [Prod.Lex.toLex_le_toLex]; exact Or.inr ⟨rfl, hihi'⟩
      rw [slotKey_le_iff] at h1 h2
      exact ⟨h1, h2⟩

/-- `twoChainHistorySum a b` as a sum over word diagrams. -/
theorem twoChainHistorySum_eq_sum_TD (a b : ℕ) :
    twoChainHistorySum a b =
      ∑ D : TD (a + b), if D.s = a ∧ D.Adm then D.h else 0 := by
  unfold twoChainHistorySum
  rw [← Fintype.sum_equiv (tdEquiv (a := a) (b := b)).symm
    (fun D : {D : TD (a + b) // D.s = a} => if D.1.Adm then D.1.h else 0)]
  · rw [← Finset.sum_subtype (s := Finset.univ.filter fun D : TD (a + b) => D.s = a)
      (p := fun D : TD (a + b) => D.s = a) (by simp)
      (f := fun D : TD (a + b) => if D.Adm then D.h else 0)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases h1 : D.s = a <;> by_cases h2 : D.Adm <;> simp [h1, h2]
  · intro D
    show _ = if (ofTD D.1).Admissible then (ofTD D.1).bubbleHistories else 0
    have h1 := admissible_iff (ofTD D.1)
    rw [toTD_ofTD D.1 D.2] at h1
    rw [bubbleHistories_eq, toTD_ofTD D.1 D.2]
    by_cases h2 : D.1.Adm
    · rw [ite_eq_left h2, ite_eq_left (h1.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (h1.1 h))]

end Transport

end Prop36

end Anderson4D
