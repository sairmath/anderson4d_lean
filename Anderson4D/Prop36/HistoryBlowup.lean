module

public import Anderson4D.Prop36.HistoryWords
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Bubble contraction and blow-up of word diagrams

For a word diagram `D' : TD n`, a vertex `c` of `D'` and a type `t : BT`, the blow-up
`blowup D' c t : TD (n + 2)` replaces the two occurrences of the letter `c` by runs over two
letters `x, y`, of type `x | yxy`, `yxy | x`, `xy | xy` or `xy | yx`.  This is the insertion
of a new matched pair (the letter `y`) next to the slots of `c`.

Conversely, a *bubble* of `D : TD (n + 2)` is a pair of vertices `x < y` joined by exactly two
Green edges; `contract D x y` deletes one of the two letters.

Main results:
* `TD.collapse_hist`, `TD.collapse_adm`: the history count and admissibility of a blow-up are
  controlled by the collapse map `col` (the merge histories of `blowup D' c t` starting with
  the bubble are the histories of `D'`).
* `TD.adm_blowup`, `TD.blowup_edges`: blow-ups of admissible diagrams are admissible and have
  the new bubble.
* `TD.structure_of_bubble`: every bubble of a word diagram is of one of the four types, and
  `TD.blowup_contract`, `TD.contract_blowup` show that blow-up and contraction are inverse.
-/

namespace Anderson4D

namespace Prop36

open Finset

/-! ### Index arithmetic -/

/-- New position of the old slot `i` when two new slots are inserted at positions
`d₁ < d₂` of the new word. -/
def sk (d₁ d₂ i : ℕ) : ℕ := if i < d₁ then i else if i + 1 < d₂ then i + 1 else i + 2

/-- Old position of a surviving slot `j` of the new word. -/
def un (d₁ d₂ j : ℕ) : ℕ := if j < d₁ then j else if j < d₂ then j - 1 else j - 2

/-- Number of surviving slots before position `j` of the new word. -/
def cnt (d₁ d₂ j : ℕ) : ℕ := j - (if d₁ < j then 1 else 0) - (if d₂ < j then 1 else 0)

/-- The collapse map: a run `[a, a+1]` and a run `[b, b+1]` are each collapsed. -/
def col (a b j : ℕ) : ℕ := if j ≤ a then j else if j ≤ b then j - 1 else j - 2

/-- The least `j` with `a' ≤ col a b j`. -/
def lo (a b a' : ℕ) : ℕ := if a' ≤ a then a' else if a' + 1 ≤ b then a' + 1 else a' + 2

section Arith

variable {d₁ d₂ a b : ℕ}

theorem un_sk (_h : d₁ < d₂) (i : ℕ) : un d₁ d₂ (sk d₁ d₂ i) = i := by
  unfold un sk; split_ifs <;> omega

theorem sk_un (h : d₁ < d₂) {j : ℕ} (h1 : j ≠ d₁) (h2 : j ≠ d₂) : sk d₁ d₂ (un d₁ d₂ j) = j := by
  unfold un sk; split_ifs <;> omega

theorem sk_ne_left (_h : d₁ < d₂) (i : ℕ) : sk d₁ d₂ i ≠ d₁ := by
  unfold sk; split_ifs <;> omega

theorem sk_ne_right (h : d₁ < d₂) (i : ℕ) : sk d₁ d₂ i ≠ d₂ := by
  unfold sk; split_ifs <;> omega

theorem sk_lt {n : ℕ} {i : ℕ} (hi : i < n) : sk d₁ d₂ i < n + 2 := by
  unfold sk; split_ifs <;> omega

theorem un_lt {n : ℕ} (h : d₁ < d₂) (hd : d₂ < n + 2) {j : ℕ} (hj : j < n + 2) (h1 : j ≠ d₁)
    (h2 : j ≠ d₂) : un d₁ d₂ j < n := by
  unfold un; split_ifs <;> omega

theorem sk_lt_sk_iff (_h : d₁ < d₂) {i i' : ℕ} : sk d₁ d₂ i < sk d₁ d₂ i' ↔ i < i' := by
  unfold sk; split_ifs <;> omega

theorem sk_injective (h : d₁ < d₂) {i i' : ℕ} (he : sk d₁ d₂ i = sk d₁ d₂ i') : i = i' := by
  have := un_sk h i; rw [he, un_sk h] at this; exact this.symm

theorem sk_lt_iff (h : d₁ < d₂) {k m : ℕ} : sk d₁ d₂ k < m ↔ k < cnt d₁ d₂ m := by
  unfold sk cnt; split_ifs <;> omega

theorem cnt_mono (hd : d₁ < d₂) {j j' : ℕ} (h : j ≤ j') : cnt d₁ d₂ j ≤ cnt d₁ d₂ j' := by
  unfold cnt; split_ifs <;> omega

theorem cnt_le {n : ℕ} (hd : d₁ < d₂) (hd2 : d₂ < n + 2) {j : ℕ} (hj : j ≤ n + 2) :
    cnt d₁ d₂ j ≤ n := by
  unfold cnt; split_ifs <;> omega

theorem col_lt_iff (h : a < b) {j a' : ℕ} : col a b j < a' ↔ j < lo a b a' := by
  unfold col lo; split_ifs <;> omega

theorem col_succ (h : a < b) (j : ℕ) : col a b (j + 1) = col a b j ∨
    col a b (j + 1) = col a b j + 1 := by
  unfold col; split_ifs <;> omega

theorem col_le_succ (h : a < b) (j : ℕ) : col a b j ≤ col a b (j + 1) := by
  unfold col; split_ifs <;> omega

theorem col_lt {n : ℕ} (hab : a < b) (hb : b ≤ n) {j : ℕ} (hj : j < n + 2) : col a b j < n := by
  unfold col; split_ifs <;> omega

theorem col_lo_sub (_h : a < b) (i' : ℕ) : col a b (lo a b (i' + 1) - 1) = i' := by
  unfold col lo; split_ifs <;> omega

theorem col_lo_sub_succ (h : a < b) (i' : ℕ) :
    col a b (lo a b (i' + 1) - 1 + 1) = i' + 1 := by
  unfold col lo; split_ifs <;> omega

theorem lo_succ_le (_h : a < b) (i' : ℕ) : lo a b (i' + 1) ≤ i' + 3 := by
  unfold lo; split_ifs <;> omega

theorem one_le_lo_succ (i' : ℕ) : 1 ≤ lo a b (i' + 1) := by
  unfold lo; split_ifs <;> omega

theorem lo_col_succ (h : a < b) {i : ℕ} (hi : col a b (i + 1) = col a b i + 1) :
    lo a b (col a b i + 1) - 1 = i := by
  unfold col lo at *; split_ifs at * <;> omega

end Arith

namespace TD

variable {n : ℕ}

theorem f_f_eq (D : TD n) {i j : ℕ} (hi : i < n) (h : D.f i = j) : D.f j = i := by
  rw [← h, D.f_f i hi]

/-! ### Deleting and inserting a matched pair -/

/-- Delete the matched pair `{d₁, d₂}` of `D`. -/
def del (D : TD (n + 2)) (d₁ d₂ : ℕ) (h : d₁ < d₂ ∧ d₂ < n + 2 ∧ D.f d₁ = d₂) : TD n where
  s := D.s - (if d₁ < D.s then 1 else 0) - (if d₂ < D.s then 1 else 0)
  f i := if i < n then un d₁ d₂ (D.f (sk d₁ d₂ i)) else i
  s_le := by have := D.s_le; split_ifs <;> omega
  f_lt i hi := by
    rw [ite_eq_left hi]
    have h2 : D.f d₂ = d₁ := D.f_f_eq (by omega) h.2.2
    have hsk := sk_lt (d₁ := d₁) (d₂ := d₂) hi
    refine un_lt h.1 h.2.1 (D.f_lt _ hsk) ?_ ?_
    · intro he
      exact sk_ne_right h.1 i (D.f_inj hsk (by omega) (by rw [he, h2]))
    · intro he
      exact sk_ne_left h.1 i (D.f_inj hsk (by omega) (by rw [he, h.2.2]))
  f_f i hi := by
    have h2 : D.f d₂ = d₁ := D.f_f_eq (by omega) h.2.2
    have hsk := sk_lt (d₁ := d₁) (d₂ := d₂) hi
    have hne1 : D.f (sk d₁ d₂ i) ≠ d₁ := fun he =>
      sk_ne_right h.1 i (D.f_inj hsk (by omega) (by rw [he, h2]))
    have hne2 : D.f (sk d₁ d₂ i) ≠ d₂ := fun he =>
      sk_ne_left h.1 i (D.f_inj hsk (by omega) (by rw [he, h.2.2]))
    have hlt := un_lt h.1 h.2.1 (D.f_lt _ hsk) hne1 hne2
    rw [ite_eq_left hi, ite_eq_left hlt, sk_un h.1 hne1 hne2, D.f_f _ hsk, un_sk h.1]
  f_ne i hi := by
    rw [ite_eq_left hi]
    intro he
    have hsk := sk_lt (d₁ := d₁) (d₂ := d₂) hi
    have h2 : D.f d₂ = d₁ := D.f_f_eq (by omega) h.2.2
    have hne1 : D.f (sk d₁ d₂ i) ≠ d₁ := fun he =>
      sk_ne_right h.1 i (D.f_inj hsk (by omega) (by rw [he, h2]))
    have hne2 : D.f (sk d₁ d₂ i) ≠ d₂ := fun he =>
      sk_ne_left h.1 i (D.f_inj hsk (by omega) (by rw [he, h.2.2]))
    apply D.f_ne _ hsk
    rw [← sk_un h.1 hne1 hne2, he]
  f_ge i hi := by rw [ite_eq_right (by omega)]

theorem del_s (D : TD (n + 2)) (d₁ d₂ : ℕ) (h) :
    (D.del d₁ d₂ h).s = D.s - (if d₁ < D.s then 1 else 0) - (if d₂ < D.s then 1 else 0) := rfl

theorem del_f (D : TD (n + 2)) (d₁ d₂ : ℕ) (h) {i : ℕ} (hi : i < n) :
    (D.del d₁ d₂ h).f i = un d₁ d₂ (D.f (sk d₁ d₂ i)) := by
  show (if i < n then _ else _) = _
  rw [ite_eq_left hi]

theorem del_congr (D : TD (n + 2)) {d₁ d₂ e₁ e₂ : ℕ} (h) (h') (h1 : d₁ = e₁) (h2 : d₂ = e₂) :
    D.del d₁ d₂ h = D.del e₁ e₂ h' := by
  subst h1 h2; rfl

/-- Insert a new matched pair at positions `d₁ < d₂` of the new word, with new split `s`. -/
def ins (D : TD n) (d₁ d₂ s : ℕ) (h : d₁ < d₂ ∧ d₂ < n + 2 ∧ s ≤ n + 2) : TD (n + 2) where
  s := s
  f j := if j = d₁ then d₂ else if j = d₂ then d₁ else
    if j < n + 2 then sk d₁ d₂ (D.f (un d₁ d₂ j)) else j
  s_le := h.2.2
  f_lt j hj := by
    split_ifs with h1 h2
    · exact h.2.1
    · omega
    · exact sk_lt (D.f_lt _ (un_lt h.1 h.2.1 hj h1 h2))
  f_f j hj := by
    by_cases h1 : j = d₁
    · subst h1; simp [h.1.ne']
    by_cases h2 : j = d₂
    · subst h2; simp
    have hu := un_lt h.1 h.2.1 hj h1 h2
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hj,
      ite_eq_right (sk_ne_left h.1 _), ite_eq_right (sk_ne_right h.1 _),
      ite_eq_left (sk_lt (D.f_lt _ hu)), un_sk h.1, D.f_f _ hu, sk_un h.1 h1 h2]
  f_ne j hj := by
    split_ifs with h1 h2
    · omega
    · omega
    · intro he
      have hu := un_lt h.1 h.2.1 hj h1 h2
      apply D.f_ne _ hu
      rw [← un_sk h.1 (D.f _), he]
  f_ge j hj := by
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ins_s (D : TD n) (d₁ d₂ s : ℕ) (h) : (D.ins d₁ d₂ s h).s = s := rfl

theorem ins_f_left (D : TD n) (d₁ d₂ s : ℕ) (h) : (D.ins d₁ d₂ s h).f d₁ = d₂ := by
  show (if d₁ = d₁ then _ else _) = _; simp

theorem ins_f_right (D : TD n) (d₁ d₂ s : ℕ) (h) : (D.ins d₁ d₂ s h).f d₂ = d₁ := by
  show (if d₂ = d₁ then _ else _) = _; simp [h.1.ne']

theorem ins_f_sk (D : TD n) (d₁ d₂ s : ℕ) (h) {i : ℕ} (hi : i < n) :
    (D.ins d₁ d₂ s h).f (sk d₁ d₂ i) = sk d₁ d₂ (D.f i) := by
  show (if _ = d₁ then _ else _) = _
  rw [ite_eq_right (sk_ne_left h.1 _), ite_eq_right (sk_ne_right h.1 _),
    ite_eq_left (sk_lt hi), un_sk h.1]

theorem ins_congr (D : TD n) {d₁ d₂ s e₁ e₂ s' : ℕ} (h) (h') (h1 : d₁ = e₁) (h2 : d₂ = e₂)
    (h3 : s = s') : D.ins d₁ d₂ s h = D.ins e₁ e₂ s' h' := by
  subst h1 h2 h3; rfl

/-- Every slot of `D.ins d₁ d₂ s` is `d₁`, `d₂` or a surviving old slot. -/
theorem ins_cases {d₁ d₂ : ℕ} (h : d₁ < d₂) (hd : d₂ < n + 2) {j : ℕ} (hj : j < n + 2) :
    j = d₁ ∨ j = d₂ ∨ (un d₁ d₂ j < n ∧ sk d₁ d₂ (un d₁ d₂ j) = j) := by
  by_cases h1 : j = d₁
  · exact Or.inl h1
  by_cases h2 : j = d₂
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨un_lt h hd hj h1 h2, sk_un h h1 h2⟩)

theorem ins_del (D : TD (n + 2)) (d₁ d₂ : ℕ) (h) (h') :
    (D.del d₁ d₂ h).ins d₁ d₂ D.s h' = D := by
  have h2 : D.f d₂ = d₁ := D.f_f_eq (by omega) h.2.2
  ext1
  · rfl
  · funext j
    show (if j = d₁ then _ else _) = _
    split_ifs with h1 h3 hj
    · rw [h1, h.2.2]
    · rw [h3, h2]
    · rw [del_f _ _ _ _ (un_lt h.1 h.2.1 hj h1 h3), sk_un h.1 h1 h3]
      have hne1 : D.f j ≠ d₁ := fun he => h3 (D.f_inj hj (by omega) (by rw [he, h2]))
      have hne2 : D.f j ≠ d₂ := fun he => h1 (D.f_inj hj (by omega) (by rw [he, h.2.2]))
      exact sk_un h.1 hne1 hne2
    · rw [D.f_ge j (by omega)]

theorem del_ins (D : TD n) (d₁ d₂ s : ℕ) (h) (h')
    (hs : s - (if d₁ < s then 1 else 0) - (if d₂ < s then 1 else 0) = D.s) :
    (D.ins d₁ d₂ s h).del d₁ d₂ h' = D := by
  ext1
  · rw [del_s, ins_s]; exact hs
  · funext i
    by_cases hi : i < n
    · rw [del_f _ _ _ _ hi, ins_f_sk _ _ _ _ _ hi, un_sk h.1]
    · show (if i < n then _ else _) = _
      rw [ite_eq_right hi, D.f_ge i (by omega)]

/-! ### Admissibility of an insertion -/

theorem ins_adm (D : TD n) (hD : D.Adm) (d₁ d₂ s : ℕ) (h)
    (hs : s - (if d₁ < s then 1 else 0) - (if d₂ < s then 1 else 0) = D.s)
    (hgap : ¬ (d₂ = d₁ + 1 ∧ (d₂ < s ∨ s ≤ d₁))) : (D.ins d₁ d₂ s h).Adm := by
  rw [adm_iff] at hD ⊢
  intro l r hc
  obtain ⟨hlr, hr, hch, hcl⟩ := hc
  rw [ins_s] at hch
  -- some surviving slot lies in `[l, r]`
  have hne : cnt d₁ d₂ l < cnt d₁ d₂ (r + 1) := by
    by_contra hcon
    have hcases : (l = r ∧ (l = d₁ ∨ l = d₂)) ∨ (l = d₁ ∧ r = d₂ ∧ d₂ = d₁ + 1) := by
      unfold cnt at hcon; split_ifs at hcon <;> omega
    rcases hcases with ⟨rfl, hl⟩ | ⟨rfl, rfl, hd⟩
    · have := hcl l (by omega) le_rfl
      exact (D.ins d₁ d₂ s h).f_ne l hr (by omega)
    · exact hgap ⟨hd, hch⟩
  apply hD (cnt d₁ d₂ l) (cnt d₁ d₂ (r + 1) - 1)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := cnt_le h.1 h.2.1 (show r + 1 ≤ n + 2 by omega)
    omega
  · have hs' : cnt d₁ d₂ s = D.s := hs
    rcases hch with hch | hch
    · left
      have := cnt_mono h.1 (show r + 1 ≤ s by omega)
      omega
    · right
      have := cnt_mono h.1 hch
      omega
  · intro i hi1 hi2
    have hil : l ≤ sk d₁ d₂ i := by
      by_contra hcon; push Not at hcon; rw [sk_lt_iff h.1] at hcon; omega
    have hir : sk d₁ d₂ i < r + 1 := by rw [sk_lt_iff h.1]; omega
    have hin : i < n := by
      have := (sk_lt_iff h.1).1 (show sk d₁ d₂ i < n + 2 by omega)
      have h2 := h.2.1
      unfold cnt at this; split_ifs at this <;> omega
    have := hcl (sk d₁ d₂ i) hir hil
    rw [ins_f_sk _ _ _ _ _ hin] at this
    constructor
    · by_contra hcon; push Not at hcon
      rw [← sk_lt_iff h.1] at hcon; omega
    · have := (sk_lt_iff h.1).1 (show sk d₁ d₂ (D.f i) < r + 1 by omega)
      omega

/-! ### The collapse map -/

/-- Blocks of vertices of `D'` pulled back along the collapse map `col a b`. -/
def pull (D : TD (n + 2)) (D' : TD n) (a b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  D.verts.filter fun u => D'.vtx (col a b u) ∈ A

/-- `col a b` collapses `D` onto `D'`: it respects the chains and the matching. -/
structure IsCollapse (D : TD (n + 2)) (D' : TD n) (a b : ℕ) : Prop where
  hab : a < b
  hb : b ≤ n
  chain : ∀ j < n + 2, (j < D.s ↔ col a b j < D'.s)
  part : ∀ j < n + 2, col a b (D.f j) = col a b j ∨ col a b (D.f j) = D'.f (col a b j)

namespace IsCollapse

variable {D : TD (n + 2)} {D' : TD n} {a b : ℕ}

theorem vtx_col_f (hC : IsCollapse D D' a b) {j : ℕ} (hj : j < n + 2) :
    D'.vtx (col a b (D.f j)) = D'.vtx (col a b j) := by
  rcases hC.part j hj with h | h
  · rw [h]
  · rw [h, D'.vtx_f (col_lt hC.hab hC.hb hj)]

theorem vtx_col_vtx (hC : IsCollapse D D' a b) {j : ℕ} (hj : j < n + 2) :
    D'.vtx (col a b (D.vtx j)) = D'.vtx (col a b j) := by
  have : D.vtx j = j ∨ D.vtx j = D.f j := min_choice _ _
  rcases this with h | h
  · rw [h]
  · rw [h, hC.vtx_col_f hj]

theorem mem_pull (hC : IsCollapse D D' a b) {j : ℕ} (hj : j < n + 2) (A : Finset ℕ) :
    D.vtx j ∈ pull D D' a b A ↔ D'.vtx (col a b j) ∈ A := by
  unfold pull
  rw [mem_filter, hC.vtx_col_vtx hj]
  exact ⟨fun h => h.2, fun h => ⟨D.vtx_mem hj, h⟩⟩

theorem edges_pull (hC : IsCollapse D D' a b) (A B : Finset ℕ) (hAB : Disjoint A B) :
    D.edges (pull D D' a b A) (pull D D' a b B) = D'.edges A B := by
  unfold TD.edges
  have hab := hC.hab
  -- membership in the source filter
  have hsrc : ∀ i, i ∈ D.green.filter (fun i =>
      (D.vtx i ∈ pull D D' a b A ∧ D.vtx (i + 1) ∈ pull D D' a b B) ∨
        (D.vtx i ∈ pull D D' a b B ∧ D.vtx (i + 1) ∈ pull D D' a b A)) ↔
      (i + 1 < n + 2 ∧ i + 1 ≠ D.s) ∧
        ((D'.vtx (col a b i) ∈ A ∧ D'.vtx (col a b (i + 1)) ∈ B) ∨
          (D'.vtx (col a b i) ∈ B ∧ D'.vtx (col a b (i + 1)) ∈ A)) := by
    intro i
    rw [mem_filter, TD.mem_green]
    constructor
    · rintro ⟨hg, hq⟩
      refine ⟨hg, ?_⟩
      rwa [hC.mem_pull (by omega), hC.mem_pull (by omega), hC.mem_pull (by omega),
        hC.mem_pull (by omega)] at hq
    · rintro ⟨hg, hq⟩
      refine ⟨hg, ?_⟩
      rwa [hC.mem_pull (by omega), hC.mem_pull (by omega), hC.mem_pull (by omega),
        hC.mem_pull (by omega)]
  have htgt : ∀ i', i' ∈ D'.green.filter (fun i =>
      (D'.vtx i ∈ A ∧ D'.vtx (i + 1) ∈ B) ∨ (D'.vtx i ∈ B ∧ D'.vtx (i + 1) ∈ A)) ↔
      (i' + 1 < n ∧ i' + 1 ≠ D'.s) ∧
        ((D'.vtx i' ∈ A ∧ D'.vtx (i' + 1) ∈ B) ∨ (D'.vtx i' ∈ B ∧ D'.vtx (i' + 1) ∈ A)) := by
    intro i'
    rw [mem_filter, TD.mem_green]
  -- across a counted edge the collapse map steps up
  have hstep : ∀ i, (D'.vtx (col a b i) ∈ A ∧ D'.vtx (col a b (i + 1)) ∈ B) ∨
      (D'.vtx (col a b i) ∈ B ∧ D'.vtx (col a b (i + 1)) ∈ A) →
      col a b (i + 1) = col a b i + 1 := by
    intro i hq
    rcases col_succ hab i with h | h
    · exfalso
      rw [h] at hq
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.disjoint_left.1 hAB h1 h2
      · exact Finset.disjoint_left.1 hAB h2 h1
    · exact h
  apply Finset.card_nbij' (col a b) (fun i' => lo a b (i' + 1) - 1)
  · intro i hi
    rw [Finset.mem_coe, hsrc] at hi
    rw [Finset.mem_coe, htgt]
    obtain ⟨⟨hg1, hg2⟩, hq⟩ := hi
    have hs := hstep i hq
    have hlt := col_lt hab hC.hb hg1
    refine ⟨⟨by omega, ?_⟩, by rwa [← hs]⟩
    intro he
    have h1 := (hC.chain i (by omega)).2 (by omega)
    have h2 : ¬ i + 1 < D.s := fun h => by
      have := (hC.chain (i + 1) hg1).1 h; omega
    omega
  · intro i' hi'
    rw [Finset.mem_coe, htgt] at hi'
    rw [Finset.mem_coe, hsrc]
    dsimp only
    obtain ⟨⟨hg1, hg2⟩, hq⟩ := hi'
    have e1 := col_lo_sub hab i'
    have e2 := col_lo_sub_succ hab i'
    have e3 := lo_succ_le hab i'
    have e4 := one_le_lo_succ (a := a) (b := b) i'
    refine ⟨⟨by omega, ?_⟩, by rwa [e1, e2]⟩
    intro he
    have h1 := (hC.chain (lo a b (i' + 1) - 1) (by omega)).1 (by omega)
    have h2 : ¬ col a b (lo a b (i' + 1) - 1 + 1) < D'.s := fun h => by
      have := (hC.chain _ (by omega)).2 h; omega
    rw [e1] at h1
    rw [e2] at h2
    omega
  · intro i hi
    rw [Finset.mem_coe, hsrc] at hi
    exact lo_col_succ hab (hstep i hi.2)
  · intro i' _
    exact col_lo_sub hab i'

theorem adm (hC : IsCollapse D D' a b) (hD : D.Adm) : D'.Adm := by
  have hab := hC.hab
  rw [TD.adm_iff] at hD ⊢
  intro a' b' hc
  obtain ⟨hab', hb', hch, hcl⟩ := hc
  have e3 := lo_succ_le hab b'
  have e4 := one_le_lo_succ (a := a) (b := b) b'
  have hlo : lo a b a' ≤ lo a b (b' + 1) - 1 := by unfold lo; split_ifs <;> omega
  apply hD (lo a b a') (lo a b (b' + 1) - 1)
  refine ⟨hlo, by omega, ?_, ?_⟩
  · rcases hch with hch | hch
    · left
      have := col_lo_sub hab b'
      exact (hC.chain _ (by omega)).2 (by omega)
    · right
      have h1 : ¬ col a b (lo a b a') < a' := fun h => by
        rw [col_lt_iff hab] at h; omega
      by_contra h2
      push Not at h2
      have := (hC.chain _ (by omega)).1 h2
      omega
  · intro j hj1 hj2
    have hjn : j < n + 2 := by omega
    have hcj1 : a' ≤ col a b j := by
      by_contra h; push Not at h; rw [col_lt_iff hab] at h; omega
    have hcj2 : col a b j < b' + 1 := by rw [col_lt_iff hab]; omega
    have hf := hcl (col a b j) hcj2 hcj1
    have hfj : col a b (D.f j) < b' + 1 ∧ a' ≤ col a b (D.f j) := by
      rcases hC.part j hjn with h | h <;> rw [h] <;> omega
    have hfn := D.f_lt j hjn
    constructor
    · by_contra h; push Not at h; rw [← col_lt_iff hab] at h; omega
    · have := (col_lt_iff hab).1 hfj.1; omega

end IsCollapse

/-- The insertion picture: `D` is `D'` with a new pair at `d₁ < d₂`, and `col a b` sends
the new slots to the two slots of the vertex `q₁` of `D'`. -/
structure IsBlow (D : TD (n + 2)) (D' : TD n) (a b d₁ d₂ q₁ : ℕ) : Prop where
  hq : q₁ ∈ D'.verts
  hd : d₁ < d₂
  hd2 : d₂ < n + 2
  f1 : D.f d₁ = d₂
  fsk : ∀ i < n, D.f (sk d₁ d₂ i) = sk d₁ d₂ (D'.f i)
  colsk : ∀ i < n, col a b (sk d₁ d₂ i) = i
  cold1 : col a b d₁ = q₁ ∨ col a b d₁ = D'.f q₁
  cold2 : col a b d₂ = q₁ ∨ col a b d₂ = D'.f q₁

namespace IsBlow

variable {D : TD (n + 2)} {D' : TD n} {a b d₁ d₂ q₁ : ℕ}

theorem f2 (hB : IsBlow D D' a b d₁ d₂ q₁) : D.f d₂ = d₁ :=
  D.f_f_eq (by have := hB.hd; have := hB.hd2; omega) hB.f1

theorem part (hB : IsBlow D D' a b d₁ d₂ q₁) :
    ∀ j < n + 2, col a b (D.f j) = col a b j ∨ col a b (D.f j) = D'.f (col a b j) := by
  have hq := (D'.mem_verts).1 hB.hq
  have hff := D'.f_f q₁ hq.1
  intro j hj
  rcases ins_cases hB.hd hB.hd2 hj with rfl | rfl | ⟨hu, hsk⟩
  · rw [hB.f1]
    rcases hB.cold1 with h1 | h1 <;> rcases hB.cold2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2, hff]
    · left; rw [h1, h2]
  · rw [hB.f2]
    rcases hB.cold1 with h1 | h1 <;> rcases hB.cold2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2, hff]
    · right; rw [h1, h2]
    · left; rw [h1, h2]
  · rw [← hsk, hB.fsk _ hu, hB.colsk _ (D'.f_lt _ hu), hB.colsk _ hu]
    right; rfl

theorem sk_mem_verts_iff (hB : IsBlow D D' a b d₁ d₂ q₁) {i : ℕ} (hi : i < n) :
    sk d₁ d₂ i ∈ D.verts ↔ i ∈ D'.verts := by
  rw [TD.mem_verts, TD.mem_verts, hB.fsk i hi, sk_lt_sk_iff hB.hd]
  exact ⟨fun h => ⟨hi, h.2⟩, fun h => ⟨sk_lt hi, h.2⟩⟩

theorem d1_mem (hB : IsBlow D D' a b d₁ d₂ q₁) : d₁ ∈ D.verts := by
  rw [TD.mem_verts, hB.f1]; exact ⟨by have := hB.hd2; have := hB.hd; omega, hB.hd⟩

theorem d2_not_mem (hB : IsBlow D D' a b d₁ d₂ q₁) : d₂ ∉ D.verts := by
  rw [TD.mem_verts, hB.f2]; have := hB.hd; omega

theorem vtx_col_d1 (hB : IsBlow D D' a b d₁ d₂ q₁) : D'.vtx (col a b d₁) = q₁ := by
  have hq := (D'.mem_verts).1 hB.hq
  rcases hB.cold1 with h | h <;> rw [h]
  · exact D'.vtx_of_mem hB.hq
  · rw [D'.vtx_f hq.1, D'.vtx_of_mem hB.hq]

theorem sing_image (hB : IsBlow D D' a b d₁ d₂ q₁) (x y : ℕ)
    (hxy : (x = d₁ ∧ y = sk d₁ d₂ q₁) ∨ (x = sk d₁ d₂ q₁ ∧ y = d₁)) :
    D'.sing.image (pull D D' a b) = mergeB D.sing {x} {y} := by
  have hq := (D'.mem_verts).1 hB.hq
  have hq2n := D'.f_lt q₁ hq.1
  have hq2 : D'.f q₁ ∉ D'.verts := by
    rw [TD.mem_verts, D'.f_f q₁ hq.1]; omega
  have hd := hB.hd
  have hpull : ∀ c' u, u ∈ pull D D' a b {c'} ↔ u ∈ D.verts ∧ D'.vtx (col a b u) = c' := by
    intro c' u; unfold pull; rw [mem_filter, mem_singleton]
  have hsk1 : sk d₁ d₂ q₁ ∈ D.verts := (hB.sk_mem_verts_iff hq.1).2 hB.hq
  have hxyv : x ∈ D.verts ∧ y ∈ D.verts := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hB.d1_mem, hsk1⟩
    · exact ⟨hsk1, hB.d1_mem⟩
  -- the block of `q₁`
  have C1 : pull D D' a b {q₁} = {x} ∪ {y} := by
    ext u
    rw [hpull, mem_union, mem_singleton, mem_singleton]
    constructor
    · rintro ⟨hu, hκ⟩
      have hun := ((D.mem_verts).1 hu).1
      rcases ins_cases hd hB.hd2 hun with rfl | rfl | ⟨hi, hsk⟩
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rfl
        · right; rfl
      · exact absurd hu hB.d2_not_mem
      · rw [← hsk, hB.colsk _ hi] at hκ
        rcases (D'.vtx_eq_iff hB.hq hi).1 hκ with h | h
        · rw [← hsk, h]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; rfl
          · left; rfl
        · exfalso; rw [← hsk, h, hB.sk_mem_verts_iff hq2n] at hu; exact hq2 hu
    · have h1 : D'.vtx (col a b d₁) = q₁ := hB.vtx_col_d1
      have h2 : D'.vtx (col a b (sk d₁ d₂ q₁)) = q₁ := by
        rw [hB.colsk _ hq.1, D'.vtx_of_mem hB.hq]
      rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
      · exact hxyv.1
      · rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      · exact hxyv.2
      · rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  -- the other blocks
  have C2 : ∀ c' ∈ D'.verts, c' ≠ q₁ → pull D D' a b {c'} = {sk d₁ d₂ c'} := by
    intro c' hc' hne
    have hcn := ((D'.mem_verts).1 hc').1
    ext u
    rw [hpull, mem_singleton]
    constructor
    · rintro ⟨hu, hκ⟩
      have hun := ((D.mem_verts).1 hu).1
      rcases ins_cases hd hB.hd2 hun with rfl | rfl | ⟨hi, hsk⟩
      · exact absurd (hB.vtx_col_d1.symm.trans hκ) (Ne.symm hne)
      · exact absurd hu hB.d2_not_mem
      · rw [← hsk] at hu ⊢
        rw [← hsk, hB.colsk _ hi] at hκ
        rw [hB.sk_mem_verts_iff hi] at hu
        rw [← hκ, D'.vtx_of_mem hu]
    · rintro rfl
      exact ⟨(hB.sk_mem_verts_iff hcn).2 hc', by rw [hB.colsk _ hcn, D'.vtx_of_mem hc']⟩
  have C3 : ∀ c' ∈ D'.verts, c' ≠ q₁ → sk d₁ d₂ c' ≠ x ∧ sk d₁ d₂ c' ≠ y := by
    intro c' _ hne
    have h1 := sk_ne_left hd c'
    have h2 : sk d₁ d₂ c' ≠ sk d₁ d₂ q₁ := fun h => hne (sk_injective hd h)
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  have C4 : ∀ u ∈ D.verts, u ≠ x → u ≠ y →
      ∃ c' ∈ D'.verts, c' ≠ q₁ ∧ u = sk d₁ d₂ c' := by
    intro u hu hux huy
    have hun := ((D.mem_verts).1 hu).1
    rcases ins_cases hd hB.hd2 hun with rfl | rfl | ⟨hi, hsk⟩
    · exfalso
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux rfl
      · exact huy rfl
    · exact absurd hu hB.d2_not_mem
    · refine ⟨un d₁ d₂ u, ?_, ?_, hsk.symm⟩
      · rw [← hB.sk_mem_verts_iff hi, hsk]; exact hu
      · intro h
        rw [h] at hsk
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huy hsk.symm
        · exact hux hsk.symm
  ext B
  unfold TD.sing mergeB
  simp only [mem_image, mem_insert, mem_erase]
  constructor
  · rintro ⟨A, ⟨c', hc', rfl⟩, rfl⟩
    by_cases hcq : c' = q₁
    · left; rw [hcq, C1]
    · right
      rw [C2 c' hc' hcq]
      obtain ⟨h1, h2⟩ := C3 c' hc' hcq
      refine ⟨fun h => h2 (singleton_injective h), fun h => h1 (singleton_injective h),
        sk d₁ d₂ c', (hB.sk_mem_verts_iff ((D'.mem_verts).1 hc').1).2 hc', rfl⟩
  · rintro (rfl | ⟨hBy, hBx, u, hu, rfl⟩)
    · exact ⟨{q₁}, ⟨q₁, hB.hq, rfl⟩, C1⟩
    · have hux : u ≠ x := fun h => hBx (h ▸ rfl)
      have huy : u ≠ y := fun h => hBy (h ▸ rfl)
      obtain ⟨c', hc', hne, rfl⟩ := C4 u hu hux huy
      exact ⟨{c'}, ⟨c', hc', rfl⟩, C2 c' hc' hne⟩

/-- **Bubble histories of an insertion.**  The histories of `D` starting from the partition
in which the bubble `{x, y}` is merged are the histories of `D'`. -/
theorem hist_eq (hB : IsBlow D D' a b d₁ d₂ q₁) (hC : IsCollapse D D' a b) (x y : ℕ)
    (hxy : (x = d₁ ∧ y = sk d₁ d₂ q₁) ∨ (x = sk d₁ d₂ q₁ ∧ y = d₁)) (k : ℕ) :
    hist D.edges D.edges_comm k (mergeB D.sing {x} {y}) =
      hist D'.edges D'.edges_comm k D'.sing := by
  rw [← hB.sing_image x y hxy]
  apply hist_transfer _ _ _ _ (pull D D' a b) (fun A => A ⊆ D'.verts)
  · intro A B hA hB'; exact union_subset hA hB'
  · intro A B hA hB' hAB
    have key : ∀ A B : Finset ℕ, A ⊆ D'.verts → pull D D' a b A = pull D D' a b B →
        A ⊆ B := by
      intro A B hA hAB c' hc
      have hc' := hA hc
      have hcn := ((D'.mem_verts).1 hc').1
      have h1 : D.vtx (sk d₁ d₂ c') ∈ pull D D' a b A := by
        rw [hC.mem_pull (sk_lt hcn), hB.colsk c' hcn, D'.vtx_of_mem hc']; exact hc
      rw [hAB, hC.mem_pull (sk_lt hcn), hB.colsk c' hcn, D'.vtx_of_mem hc'] at h1
      exact h1
    exact Finset.Subset.antisymm (key A B hA hAB) (key B A hB' hAB.symm)
  · intro A B _ _
    unfold pull
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun _ _ => mem_union
  · intro A B _ _ hAB
    exact hC.edges_pull A B hAB
  · intro A hA
    unfold TD.sing at hA
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    exact singleton_subset_iff.2 hv
  · intro A hA B hB hAB
    unfold TD.sing at hA hB
    obtain ⟨u, -, rfl⟩ := mem_image.1 hA
    obtain ⟨w, -, rfl⟩ := mem_image.1 hB
    rw [Finset.disjoint_singleton]
    exact fun h => hAB (h ▸ rfl)

end IsBlow

end TD

/-! ### The four blow-up types -/

/-- The four ways to blow up a letter `c` (occurring at `q₁ < q₂`) into a bubble `{x, y}`:
`t0 = x | yxy`, `t1 = yxy | x`, `t2 = xy | xy`, `t3 = xy | yx`. -/
inductive BT
  | t0
  | t1
  | t2
  | t3
  deriving DecidableEq, Fintype

namespace BT

/-- Position of the first new slot. -/
def d1 : BT → ℕ → ℕ → ℕ
  | t0, _, q₂ => q₂
  | t1, q₁, _ => q₁
  | t2, q₁, _ => q₁ + 1
  | t3, q₁, _ => q₁ + 1

/-- Position of the second new slot. -/
def d2 : BT → ℕ → ℕ → ℕ
  | t0, _, q₂ => q₂ + 2
  | t1, q₁, _ => q₁ + 2
  | t2, _, q₂ => q₂ + 2
  | t3, _, q₂ => q₂ + 1

/-- The new split. -/
def sp : BT → ℕ → ℕ → ℕ → ℕ
  | t0, _, q₂, s' => if q₂ < s' then s' + 2 else s'
  | t1, q₁, _, s' => if q₁ < s' then s' + 2 else s'
  | t2, q₁, q₂, s' => s' + (if q₁ < s' then 1 else 0) + (if q₂ < s' then 1 else 0)
  | t3, q₁, q₂, s' => s' + (if q₁ < s' then 1 else 0) + (if q₂ < s' then 1 else 0)

/-- Left end of the first collapsed edge. -/
def ca : BT → ℕ → ℕ → ℕ
  | t0, _, q₂ => q₂
  | _, q₁, _ => q₁

/-- Left end of the second collapsed edge. -/
def cb : BT → ℕ → ℕ → ℕ
  | t0, _, q₂ => q₂ + 1
  | t1, q₁, _ => q₁ + 1
  | t2, _, q₂ => q₂ + 1
  | t3, _, q₂ => q₂ + 1

/-- The second vertex of the new bubble (the first one is `q₁`). -/
def yb : BT → ℕ → ℕ → ℕ
  | t0, _, q₂ => q₂
  | _, q₁, _ => q₁ + 1

variable {q₁ q₂ s' n : ℕ}

theorem d1_lt_d2 (t : BT) (h : q₁ < q₂) : t.d1 q₁ q₂ < t.d2 q₁ q₂ := by
  cases t <;> dsimp only [d1, d2] <;> omega

theorem d2_lt (t : BT) (h : q₁ < q₂) (hq : q₂ < n) : t.d2 q₁ q₂ < n + 2 := by
  cases t <;> dsimp only [d2] <;> omega

theorem sp_le (t : BT) (hs : s' ≤ n) : t.sp q₁ q₂ s' ≤ n + 2 := by
  cases t <;> dsimp only [sp] <;> split_ifs <;> omega

theorem ca_lt_cb (t : BT) (h : q₁ < q₂) : t.ca q₁ q₂ < t.cb q₁ q₂ := by
  cases t <;> dsimp only [ca, cb] <;> omega

theorem cb_le (t : BT) (h : q₁ < q₂) (hq : q₂ < n) : t.cb q₁ q₂ ≤ n := by
  cases t <;> dsimp only [cb] <;> omega

theorem chain (t : BT) (_h : q₁ < q₂) (j : ℕ) :
    j < t.sp q₁ q₂ s' ↔ col (t.ca q₁ q₂) (t.cb q₁ q₂) j < s' := by
  cases t <;> dsimp only [sp, ca, cb] <;> unfold col <;> split_ifs <;> omega

theorem col_sk (t : BT) (_h : q₁ < q₂) (i : ℕ) :
    col (t.ca q₁ q₂) (t.cb q₁ q₂) (sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) i) = i := by
  cases t <;> dsimp only [d1, d2, ca, cb] <;> unfold col sk <;> split_ifs <;> omega

theorem col_d1 (t : BT) (h : q₁ < q₂) :
    col (t.ca q₁ q₂) (t.cb q₁ q₂) (t.d1 q₁ q₂) = q₁ ∨
      col (t.ca q₁ q₂) (t.cb q₁ q₂) (t.d1 q₁ q₂) = q₂ := by
  cases t <;> dsimp only [d1, ca, cb] <;> unfold col <;> split_ifs <;> omega

theorem col_d2 (t : BT) (h : q₁ < q₂) :
    col (t.ca q₁ q₂) (t.cb q₁ q₂) (t.d2 q₁ q₂) = q₁ ∨
      col (t.ca q₁ q₂) (t.cb q₁ q₂) (t.d2 q₁ q₂) = q₂ := by
  cases t <;> dsimp only [d2, ca, cb] <;> unfold col <;> split_ifs <;> omega

theorem cnt_sp (t : BT) (h : q₁ < q₂) :
    t.sp q₁ q₂ s' - (if t.d1 q₁ q₂ < t.sp q₁ q₂ s' then 1 else 0) -
      (if t.d2 q₁ q₂ < t.sp q₁ q₂ s' then 1 else 0) = s' := by
  cases t <;> dsimp only [sp, d1, d2] <;> split_ifs <;> omega

theorem gap (t : BT) (h : q₁ < q₂) (hadm : q₂ = q₁ + 1 → q₂ = s') :
    ¬ (t.d2 q₁ q₂ = t.d1 q₁ q₂ + 1 ∧
      (t.d2 q₁ q₂ < t.sp q₁ q₂ s' ∨ t.sp q₁ q₂ s' ≤ t.d1 q₁ q₂)) := by
  cases t <;> dsimp only [sp, d1, d2] <;> split_ifs <;> omega

theorem xy (t : BT) (h : q₁ < q₂) :
    (q₁ = t.d1 q₁ q₂ ∧ t.yb q₁ q₂ = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₁) ∨
      (q₁ = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₁ ∧ t.yb q₁ q₂ = t.d1 q₁ q₂) := by
  cases t <;> dsimp only [d1, d2, yb] <;> unfold sk <;> split_ifs <;> omega

theorem edge_spec (t : BT) (h : q₁ < q₂) (hq : q₂ < n) (hadm : q₂ = q₁ + 1 → q₂ = s')
    (i : ℕ) :
    (i + 1 < n + 2 ∧ i + 1 ≠ t.sp q₁ q₂ s' ∧
      (((i = t.d1 q₁ q₂ ∨ i = t.d2 q₁ q₂) ∧
          (i + 1 = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₁ ∨
            i + 1 = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₂)) ∨
        ((i = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₁ ∨ i = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₂) ∧
          (i + 1 = t.d1 q₁ q₂ ∨ i + 1 = t.d2 q₁ q₂)))) ↔
    (i = t.ca q₁ q₂ ∨ i = t.cb q₁ q₂) := by
  cases t <;> dsimp only [sp, d1, d2, ca, cb] <;> unfold sk <;> split_ifs <;> omega

theorem type_eq (t : BT) (h : q₁ < q₂) (_hq : q₂ < n) (hadm : q₂ = q₁ + 1 → q₂ = s')
    {fc fyb : ℕ}
    (hf : (q₁ = t.d1 q₁ q₂ ∧ fc = t.d2 q₁ q₂ ∧ fyb = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₂) ∨
      (q₁ = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₁ ∧ fc = sk (t.d1 q₁ q₂) (t.d2 q₁ q₂) q₂ ∧
        fyb = t.d2 q₁ q₂)) :
    (if q₁ + 1 = t.yb q₁ q₂ ∧ t.yb q₁ q₂ ≠ t.sp q₁ q₂ s' then
      (if fc = t.yb q₁ q₂ + 1 ∧ t.yb q₁ q₂ + 1 ≠ t.sp q₁ q₂ s' then t1
        else if fc < fyb then t2 else t3) else t0) = t := by
  cases t <;> dsimp only [sp, d1, d2, yb] at hf ⊢ <;> unfold sk at hf <;>
    split_ifs at hf ⊢ <;> first | rfl | omega

theorem cpos_eq (t : BT) :
    (if t = t1 then q₁ else t.yb q₁ q₂) = t.d1 q₁ q₂ := by
  cases t <;> rfl

end BT

namespace TD

variable {n : ℕ}

/-! ### Blow-up -/

/-- The blow-up of the vertex `c` of `D'` with type `t`. -/
def blowup (D' : TD n) (c : ℕ) (t : BT) : TD (n + 2) :=
  if h : c < D'.f c ∧ D'.f c < n then
    D'.ins (t.d1 c (D'.f c)) (t.d2 c (D'.f c)) (t.sp c (D'.f c) D'.s)
      ⟨t.d1_lt_d2 h.1, t.d2_lt h.1 h.2, t.sp_le D'.s_le⟩
  else D'.ins 0 1 0 (by omega)

section Blowup

variable (D' : TD n) {c : ℕ} (hc : c ∈ D'.verts) (t : BT)
include hc

theorem lt_f_of_mem : c < D'.f c ∧ D'.f c < n :=
  ⟨((D'.mem_verts).1 hc).2, D'.f_lt c ((D'.mem_verts).1 hc).1⟩

theorem blowup_eq : blowup D' c t =
    D'.ins (t.d1 c (D'.f c)) (t.d2 c (D'.f c)) (t.sp c (D'.f c) D'.s)
      ⟨t.d1_lt_d2 (lt_f_of_mem D' hc).1, t.d2_lt (lt_f_of_mem D' hc).1 (lt_f_of_mem D' hc).2,
        t.sp_le D'.s_le⟩ :=
  dite_eq_left (lt_f_of_mem D' hc)

theorem blowup_isBlow : IsBlow (blowup D' c t) D' (t.ca c (D'.f c)) (t.cb c (D'.f c))
    (t.d1 c (D'.f c)) (t.d2 c (D'.f c)) c := by
  have h := lt_f_of_mem D' hc
  rw [blowup_eq D' hc t]
  exact
    { hq := hc
      hd := t.d1_lt_d2 h.1
      hd2 := t.d2_lt h.1 h.2
      f1 := ins_f_left _ _ _ _ _
      fsk := fun i hi => ins_f_sk _ _ _ _ _ hi
      colsk := fun i _ => t.col_sk h.1 i
      cold1 := t.col_d1 h.1
      cold2 := t.col_d2 h.1 }

theorem blowup_isCollapse : IsCollapse (blowup D' c t) D' (t.ca c (D'.f c)) (t.cb c (D'.f c)) := by
  have h := lt_f_of_mem D' hc
  have hB := blowup_isBlow D' hc t
  refine ⟨t.ca_lt_cb h.1, t.cb_le h.1 h.2, ?_, hB.part⟩
  intro j _
  rw [blowup_eq D' hc t, ins_s]
  exact t.chain h.1 j

/-- Histories of a blow-up starting with its new bubble are the histories of `D'`. -/
theorem blowup_hist (k : ℕ) :
    hist (blowup D' c t).edges (blowup D' c t).edges_comm k
        (mergeB (blowup D' c t).sing {c} {t.yb c (D'.f c)}) =
      hist D'.edges D'.edges_comm k D'.sing :=
  (blowup_isBlow D' hc t).hist_eq (blowup_isCollapse D' hc t) c (t.yb c (D'.f c))
    (t.xy (lt_f_of_mem D' hc).1) k

theorem adm_of_blowup (h : (blowup D' c t).Adm) : D'.Adm :=
  (blowup_isCollapse D' hc t).adm h

theorem gap_of_adm (hD' : D'.Adm) : D'.f c = c + 1 → D'.f c = D'.s := by
  intro he
  by_contra hne
  have h := lt_f_of_mem D' hc
  apply hD' c (by omega) (D'.f c) h.2
  refine ⟨h.1.le, h.2, by omega, ?_⟩
  intro i hi1 hi2
  have hff := D'.f_f c (by omega)
  rcases (show i = c ∨ i = D'.f c by omega) with rfl | rfl
  · omega
  · rw [hff]; omega

theorem blowup_adm (hD' : D'.Adm) : (blowup D' c t).Adm := by
  have h := lt_f_of_mem D' hc
  rw [blowup_eq D' hc t]
  exact ins_adm D' hD' _ _ _ _ (t.cnt_sp h.1) (t.gap h.1 (gap_of_adm D' hc hD'))

theorem blowup_mem_verts : c ∈ (blowup D' c t).verts ∧
    t.yb c (D'.f c) ∈ (blowup D' c t).verts := by
  have h := lt_f_of_mem D' hc
  have hB := blowup_isBlow D' hc t
  have hsk : sk (t.d1 c (D'.f c)) (t.d2 c (D'.f c)) c ∈ (blowup D' c t).verts :=
    (hB.sk_mem_verts_iff ((D'.mem_verts).1 hc).1).2 hc
  rcases t.xy h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    exact ⟨(congrArg (· ∈ (blowup D' c t).verts) h1).mpr hB.d1_mem, hsk⟩
  · rw [h2]
    exact ⟨(congrArg (· ∈ (blowup D' c t).verts) h1).mpr hsk, hB.d1_mem⟩

theorem blowup_edges (hD' : D'.Adm) :
    (blowup D' c t).edges {c} {t.yb c (D'.f c)} = 2 := by
  have h := lt_f_of_mem D' hc
  have hB := blowup_isBlow D' hc t
  set D := blowup D' c t with hD
  set d₁ := t.d1 c (D'.f c)
  set d₂ := t.d2 c (D'.f c)
  have hsk : sk d₁ d₂ c ∈ D.verts := (hB.sk_mem_verts_iff ((D'.mem_verts).1 hc).1).2 hc
  have hfsk : D.f (sk d₁ d₂ c) = sk d₁ d₂ (D'.f c) := hB.fsk c ((D'.mem_verts).1 hc).1
  have hs : D.s = t.sp c (D'.f c) D'.s := by rw [hD, blowup_eq D' hc t, ins_s]
  have key : D.edges {d₁} {sk d₁ d₂ c} = 2 := by
    unfold edges
    have hset : (D.green.filter fun i =>
        (D.vtx i ∈ ({d₁} : Finset ℕ) ∧ D.vtx (i + 1) ∈ ({sk d₁ d₂ c} : Finset ℕ)) ∨
          (D.vtx i ∈ ({sk d₁ d₂ c} : Finset ℕ) ∧ D.vtx (i + 1) ∈ ({d₁} : Finset ℕ))) =
        {t.ca c (D'.f c), t.cb c (D'.f c)} := by
      ext i
      simp only [mem_filter, mem_green, mem_insert, mem_singleton]
      rw [← t.edge_spec h.1 h.2 (gap_of_adm D' hc hD') i, ← hs]
      constructor
      · rintro ⟨⟨hg1, hg2⟩, hq⟩
        refine ⟨hg1, hg2, ?_⟩
        rwa [D.vtx_eq_iff (i := i) hB.d1_mem (by omega),
          D.vtx_eq_iff (i := i + 1) hB.d1_mem hg1, D.vtx_eq_iff (i := i) hsk (by omega),
          D.vtx_eq_iff (i := i + 1) hsk hg1, hB.f1, hfsk] at hq
      · rintro ⟨hg1, hg2, hq⟩
        refine ⟨⟨hg1, hg2⟩, ?_⟩
        rwa [D.vtx_eq_iff (i := i) hB.d1_mem (by omega),
          D.vtx_eq_iff (i := i + 1) hB.d1_mem hg1, D.vtx_eq_iff (i := i) hsk (by omega),
          D.vtx_eq_iff (i := i + 1) hsk hg1, hB.f1, hfsk]
    rw [hset, card_pair (t.ca_lt_cb h.1).ne]
  rcases t.xy h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact (congrArg (fun z => D.edges {z} {sk d₁ d₂ c} = 2) h1).mpr key
  · rw [h2, D.edges_comm]; exact (congrArg (fun z => D.edges {d₁} {z} = 2) h1).mpr key

end Blowup

/-! ### Bubble types and contraction -/

/-- The type of the bubble `{x < y}` of `D`. -/
def bubbleType (D : TD (n + 2)) (x y : ℕ) : BT :=
  if x + 1 = y ∧ y ≠ D.s then
    (if D.f x = y + 1 ∧ y + 1 ≠ D.s then .t1 else if D.f x < D.f y then .t2 else .t3)
  else .t0

/-- The letter deleted by the contraction of the bubble `{x < y}`. -/
def cpos (D : TD (n + 2)) (x y : ℕ) : ℕ := if bubbleType D x y = .t1 then x else y

theorem zero_lt_f_zero (D : TD (n + 2)) : 0 < D.f 0 ∧ D.f 0 < n + 2 :=
  ⟨Nat.pos_of_ne_zero (D.f_ne 0 (by omega)), D.f_lt 0 (by omega)⟩

/-- Contraction of the bubble `{x < y}` of `D`. -/
def contract (D : TD (n + 2)) (x y : ℕ) : TD n :=
  if h : cpos D x y < D.f (cpos D x y) ∧ D.f (cpos D x y) < n + 2 then
    D.del (cpos D x y) (D.f (cpos D x y)) ⟨h.1, h.2, rfl⟩
  else D.del 0 (D.f 0) ⟨D.zero_lt_f_zero.1, D.zero_lt_f_zero.2, rfl⟩

theorem contract_eq (D : TD (n + 2)) {x y d₁ d₂ : ℕ} (h : d₁ < d₂ ∧ d₂ < n + 2 ∧ D.f d₁ = d₂)
    (hd : cpos D x y = d₁) : contract D x y = D.del d₁ d₂ h := by
  unfold contract
  rw [dite_eq_left (by rw [hd, h.2.2]; exact ⟨h.1, h.2.1⟩)]
  exact del_congr _ _ _ hd (by rw [hd, h.2.2])

section Blowup

variable (D' : TD n) {c : ℕ} (hc : c ∈ D'.verts) (t : BT)
include hc

theorem bubbleType_blowup (hD' : D'.Adm) :
    bubbleType (blowup D' c t) c (t.yb c (D'.f c)) = t := by
  have h := lt_f_of_mem D' hc
  have hB := blowup_isBlow D' hc t
  have hs : (blowup D' c t).s = t.sp c (D'.f c) D'.s := by rw [blowup_eq D' hc t, ins_s]
  unfold bubbleType
  rw [hs]
  apply t.type_eq h.1 h.2 (gap_of_adm D' hc hD')
  have hfsk := hB.fsk c ((D'.mem_verts).1 hc).1
  rcases t.xy h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_, ?_⟩
    · exact (congrArg (fun z => (blowup D' c t).f z = _) h1).mpr hB.f1
    · rw [h2, hfsk]
  · right
    refine ⟨h1, ?_, ?_⟩
    · exact (congrArg (fun z => (blowup D' c t).f z = _) h1).mpr hfsk
    · rw [h2, hB.f1]

theorem contract_blowup (hD' : D'.Adm) :
    contract (blowup D' c t) c (t.yb c (D'.f c)) = D' := by
  have h := lt_f_of_mem D' hc
  have hB := blowup_isBlow D' hc t
  have hcpos : cpos (blowup D' c t) c (t.yb c (D'.f c)) = t.d1 c (D'.f c) := by
    unfold cpos; rw [bubbleType_blowup D' hc t hD']; exact t.cpos_eq
  rw [contract_eq _ ⟨hB.hd, hB.hd2, hB.f1⟩ hcpos]
  simp only [blowup_eq D' hc t]
  exact del_ins _ _ _ _ _ _ (t.cnt_sp h.1)

end Blowup

/-! ### Every bubble comes from a blow-up -/

section BubbleArith

variable {N s x y fx fy k i j : ℕ}

theorem aabb_simp (h1 : fx < y) (hx : x < fx) (hy : y < fy)
    (hk : k + 1 < N ∧ k + 1 ≠ s ∧ ((k = x ∨ k = fx) ∧ (k + 1 = y ∨ k + 1 = fy) ∨
      (k = y ∨ k = fy) ∧ (k + 1 = x ∨ k + 1 = fx))) : k = fx := by
  omega

theorem abab_simp (h0 : x < y) (h1 : y < fx) (h2 : fx < fy)
    (hk : k + 1 < N ∧ k + 1 ≠ s ∧ ((k = x ∨ k = fx) ∧ (k + 1 = y ∨ k + 1 = fy) ∨
      (k = y ∨ k = fy) ∧ (k + 1 = x ∨ k + 1 = fx))) :
    (k = x ∧ x + 1 = y ∧ y ≠ s) ∨ (k = y ∧ y + 1 = fx ∧ fx ≠ s) ∨
      (k = fx ∧ fx + 1 = fy ∧ fy ≠ s) := by
  omega

theorem abba_simp (h0 : x < y) (h1 : y < fy) (h2 : fy < fx)
    (hk : k + 1 < N ∧ k + 1 ≠ s ∧ ((k = x ∨ k = fx) ∧ (k + 1 = y ∨ k + 1 = fy) ∨
      (k = y ∨ k = fy) ∧ (k + 1 = x ∨ k + 1 = fx))) :
    (k = x ∧ x + 1 = y ∧ y ≠ s) ∨ (k = fy ∧ fy + 1 = fx ∧ fx ≠ s) := by
  omega

theorem abab_final (h0 : x < y) (h1 : y < fx) (h2 : fx < fy) (hij : i ≠ j)
    (hi : (i = x ∧ x + 1 = y ∧ y ≠ s) ∨ (i = y ∧ y + 1 = fx ∧ fx ≠ s) ∨
      (i = fx ∧ fx + 1 = fy ∧ fy ≠ s))
    (hj : (j = x ∧ x + 1 = y ∧ y ≠ s) ∨ (j = y ∧ y + 1 = fx ∧ fx ≠ s) ∨
      (j = fx ∧ fx + 1 = fy ∧ fy ≠ s))
    (e1 : x + 1 = y ∧ y ≠ s → x = i ∨ x = j) (e2 : y + 1 = fx ∧ fx ≠ s → y = i ∨ y = j)
    (e3 : fx + 1 = fy ∧ fy ≠ s → fx = i ∨ fx = j) :
    (y + 1 = fx ∧ fx + 1 = fy ∧ fx ≠ s ∧ fy ≠ s ∧ ¬ (x + 1 = y ∧ y ≠ s)) ∨
    (x + 1 = y ∧ y + 1 = fx ∧ y ≠ s ∧ fx ≠ s ∧ fx < fy ∧ ¬ (fx + 1 = fy ∧ fy ≠ s)) ∨
    (x + 1 = y ∧ fx + 1 = fy ∧ y ≠ s ∧ fy ≠ s ∧ y < fx ∧ ¬ (y + 1 = fx ∧ fx ≠ s)) ∨
    (x + 1 = y ∧ fy + 1 = fx ∧ y ≠ s ∧ fx ≠ s ∧ y < fy) := by
  rcases hi with ⟨hi1, hi2, hi3⟩ | ⟨hi1, hi2, hi3⟩ | ⟨hi1, hi2, hi3⟩ <;>
    rcases hj with ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ <;>
    omega

theorem abba_final (h0 : x < y) (h1 : y < fy) (h2 : fy < fx) (hij : i ≠ j)
    (hi : (i = x ∧ x + 1 = y ∧ y ≠ s) ∨ (i = fy ∧ fy + 1 = fx ∧ fx ≠ s))
    (hj : (j = x ∧ x + 1 = y ∧ y ≠ s) ∨ (j = fy ∧ fy + 1 = fx ∧ fx ≠ s)) :
    (y + 1 = fx ∧ fx + 1 = fy ∧ fx ≠ s ∧ fy ≠ s ∧ ¬ (x + 1 = y ∧ y ≠ s)) ∨
    (x + 1 = y ∧ y + 1 = fx ∧ y ≠ s ∧ fx ≠ s ∧ fx < fy ∧ ¬ (fx + 1 = fy ∧ fy ≠ s)) ∨
    (x + 1 = y ∧ fx + 1 = fy ∧ y ≠ s ∧ fy ≠ s ∧ y < fx ∧ ¬ (y + 1 = fx ∧ fx ≠ s)) ∨
    (x + 1 = y ∧ fy + 1 = fx ∧ y ≠ s ∧ fx ≠ s ∧ y < fy) := by
  rcases hi with ⟨hi1, hi2, hi3⟩ | ⟨hi1, hi2, hi3⟩ <;>
    rcases hj with ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ <;>
    omega

end BubbleArith

/-- **Structure of bubbles.**  Two vertices `x < y` joined by exactly two Green edges form
one of the four configurations `x | yxy`, `yxy | x`, `xy | xy`, `xy | yx`. -/
theorem bubble_cases (D : TD (n + 2)) {x y : ℕ} (hx : x ∈ D.verts) (hy : y ∈ D.verts)
    (hxy : x < y) (he : D.edges {x} {y} = 2) :
    (y + 1 = D.f x ∧ D.f x + 1 = D.f y ∧ D.f x ≠ D.s ∧ D.f y ≠ D.s ∧
      ¬ (x + 1 = y ∧ y ≠ D.s)) ∨
    (x + 1 = y ∧ y + 1 = D.f x ∧ y ≠ D.s ∧ D.f x ≠ D.s ∧ D.f x < D.f y ∧
      ¬ (D.f x + 1 = D.f y ∧ D.f y ≠ D.s)) ∨
    (x + 1 = y ∧ D.f x + 1 = D.f y ∧ y ≠ D.s ∧ D.f y ≠ D.s ∧ y < D.f x ∧
      ¬ (y + 1 = D.f x ∧ D.f x ≠ D.s)) ∨
    (x + 1 = y ∧ D.f y + 1 = D.f x ∧ y ≠ D.s ∧ D.f x ≠ D.s ∧ y < D.f y) := by
  have hx' := (D.mem_verts).1 hx
  have hy' := (D.mem_verts).1 hy
  have hfx := D.f_lt x hx'.1
  have hfy := D.f_lt y hy'.1
  have hfxy : D.f x ≠ y := fun h => by have := D.f_f_eq hx'.1 h; omega
  have hfxfy : D.f x ≠ D.f y := fun h => by have := D.f_inj hx'.1 hy'.1 h; omega
  have spec : ∀ k, k ∈ D.green.filter (fun i =>
      (D.vtx i ∈ ({x} : Finset ℕ) ∧ D.vtx (i + 1) ∈ ({y} : Finset ℕ)) ∨
        (D.vtx i ∈ ({y} : Finset ℕ) ∧ D.vtx (i + 1) ∈ ({x} : Finset ℕ))) ↔
      (k + 1 < n + 2 ∧ k + 1 ≠ D.s ∧ ((k = x ∨ k = D.f x) ∧ (k + 1 = y ∨ k + 1 = D.f y) ∨
        (k = y ∨ k = D.f y) ∧ (k + 1 = x ∨ k + 1 = D.f x))) := by
    intro k
    simp only [mem_filter, mem_green, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hq⟩
      rw [D.vtx_eq_iff (i := k) hx (by omega), D.vtx_eq_iff (i := k + 1) hx h1,
        D.vtx_eq_iff (i := k) hy (by omega), D.vtx_eq_iff (i := k + 1) hy h1] at hq
      exact ⟨h1, h2, hq⟩
    · rintro ⟨h1, h2, hq⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [D.vtx_eq_iff (i := k) hx (by omega), D.vtx_eq_iff (i := k + 1) hx h1,
        D.vtx_eq_iff (i := k) hy (by omega), D.vtx_eq_iff (i := k + 1) hy h1]
      exact hq
  unfold edges at he
  obtain ⟨i, j, hij, hE⟩ := card_eq_two.1 he
  have hi := (spec i).1 (by rw [hE]; exact mem_insert_self _ _)
  have hj := (spec j).1 (by rw [hE]; exact mem_insert_of_mem (mem_singleton_self _))
  have hall : ∀ k, (k + 1 < n + 2 ∧ k + 1 ≠ D.s ∧ ((k = x ∨ k = D.f x) ∧
      (k + 1 = y ∨ k + 1 = D.f y) ∨ (k = y ∨ k = D.f y) ∧ (k + 1 = x ∨ k + 1 = D.f x))) →
      k = i ∨ k = j := by
    intro k hk
    have := (spec k).2 hk
    rw [hE, mem_insert, mem_singleton] at this
    exact this
  clear spec hE he
  rcases lt_or_gt_of_ne hfxy with h1 | h1
  · exact absurd (aabb_simp h1 hx'.2 hy'.2 hi) (by
      intro h; exact hij (h.trans (aabb_simp h1 hx'.2 hy'.2 hj).symm))
  · rcases lt_or_gt_of_ne hfxfy with h2 | h2
    · exact abab_final hxy h1 h2 hij (abab_simp hxy h1 h2 hi) (abab_simp hxy h1 h2 hj)
        (fun h => hall x (by omega)) (fun h => hall y (by omega))
        (fun h => hall (D.f x) (by omega))
    · exact abba_final hxy hy'.2 h2 hij (abba_simp hxy hy'.2 h2 hi) (abba_simp hxy hy'.2 h2 hj)

theorem blowup_contract_of (D : TD (n + 2)) {x y : ℕ} (t : BT) {d₁ d₂ q₂ : ℕ}
    (ht : bubbleType D x y = t) (hcpos : cpos D x y = d₁)
    (hd : d₁ < d₂ ∧ d₂ < n + 2 ∧ D.f d₁ = d₂)
    (hq₂ : un d₁ d₂ (D.f (sk d₁ d₂ x)) = q₂) (hx : x < q₂) (hq₂n : q₂ < n)
    (h1 : t.d1 x q₂ = d₁) (h2 : t.d2 x q₂ = d₂)
    (h3 : t.sp x q₂ (D.s - (if d₁ < D.s then 1 else 0) - (if d₂ < D.s then 1 else 0)) = D.s)
    (hy : t.yb x q₂ = y) :
    x ∈ (contract D x y).verts ∧ blowup (contract D x y) x (bubbleType D x y) = D ∧
      (bubbleType D x y).yb x ((contract D x y).f x) = y := by
  have hC := contract_eq D hd hcpos
  have hfx : (D.del d₁ d₂ hd).f x = q₂ := by rw [del_f _ _ _ _ (by omega), hq₂]
  rw [ht, hC]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_verts, hfx]; exact ⟨by omega, hx⟩
  · have hlt : x < (D.del d₁ d₂ hd).f x ∧ (D.del d₁ d₂ hd).f x < n := by
      rw [hfx]; exact ⟨hx, hq₂n⟩
    unfold blowup
    rw [dite_eq_left hlt]
    rw [ins_congr _ _ ⟨hd.1, hd.2.1, D.s_le⟩ (by rw [hfx, h1]) (by rw [hfx, h2])
      (by rw [hfx, del_s, h3])]
    exact ins_del _ _ _ _ _
  · rw [hfx, hy]

/-- **Every bubble is a blow-up**: contracting it and blowing up again gives back `D`. -/
theorem blowup_contract (D : TD (n + 2)) {x y : ℕ} (hx : x ∈ D.verts) (hy : y ∈ D.verts)
    (hxy : x < y) (he : D.edges {x} {y} = 2) :
    x ∈ (contract D x y).verts ∧ blowup (contract D x y) x (bubbleType D x y) = D ∧
      (bubbleType D x y).yb x ((contract D x y).f x) = y := by
  have hx' := (D.mem_verts).1 hx
  have hy' := (D.mem_verts).1 hy
  have hfx := D.f_lt x hx'.1
  have hfy := D.f_lt y hy'.1
  have hffx := D.f_f x hx'.1
  have hffy := D.f_f y hy'.1
  rcases bubble_cases D hx hy hxy he with
    ⟨c1, c2, c3, c4, c5⟩ | ⟨c1, c2, c3, c4, c5, c6⟩ | ⟨c1, c2, c3, c4, c5, c6⟩ |
      ⟨c1, c2, c3, c4, c5⟩
  · -- `x | y x y`
    have ht : bubbleType D x y = .t0 := by unfold bubbleType; rw [ite_eq_right c5]
    have hcpos : cpos D x y = y := by unfold cpos; rw [ht]; exact ite_eq_right (by decide)
    have hsk : sk y (y + 2) x = x := by unfold sk; rw [ite_eq_left (by omega)]
    refine blowup_contract_of D .t0 ht hcpos (d₂ := y + 2) (q₂ := y)
      ⟨by omega, by omega, by omega⟩ ?_ hxy (by omega) rfl rfl ?_ rfl
    · rw [hsk]; unfold un; split_ifs <;> omega
    · simp only [BT.sp]; split_ifs <;> omega
  · -- `y x y | x`
    have ht : bubbleType D x y = .t1 := by
      unfold bubbleType; rw [ite_eq_left ⟨c1, c3⟩, ite_eq_left ⟨by omega, by omega⟩]
    have hcpos : cpos D x y = x := by unfold cpos; rw [ht]; exact ite_eq_left rfl
    have hsk : sk x (x + 2) x = y := by unfold sk; split_ifs <;> omega
    refine blowup_contract_of D .t1 ht hcpos (d₂ := x + 2) (q₂ := D.f y - 2)
      ⟨by omega, by omega, by omega⟩ ?_ (by omega) (by omega) rfl rfl ?_ (by simp [BT.yb]; omega)
    · rw [hsk]; unfold un; split_ifs <;> omega
    · simp only [BT.sp]; split_ifs <;> omega
  · -- `x y | x y`
    have ht : bubbleType D x y = .t2 := by
      unfold bubbleType; rw [ite_eq_left ⟨c1, c3⟩, ite_eq_right (by omega), ite_eq_left (by omega)]
    have hcpos : cpos D x y = y := by unfold cpos; rw [ht]; exact ite_eq_right (by decide)
    have hsk : sk y (D.f y) x = x := by unfold sk; rw [ite_eq_left (by omega)]
    refine blowup_contract_of D .t2 ht hcpos (d₂ := D.f y) (q₂ := D.f x - 1)
      ⟨by omega, by omega, rfl⟩ ?_ (by omega) (by omega) (by simp [BT.d1]; omega)
      (by simp [BT.d2]; omega) ?_ (by simp [BT.yb]; omega)
    · rw [hsk]; unfold un; split_ifs <;> omega
    · simp only [BT.sp]; split_ifs <;> omega
  · -- `x y | y x`
    have ht : bubbleType D x y = .t3 := by
      unfold bubbleType; rw [ite_eq_left ⟨c1, c3⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hcpos : cpos D x y = y := by unfold cpos; rw [ht]; exact ite_eq_right (by decide)
    have hsk : sk y (D.f y) x = x := by unfold sk; rw [ite_eq_left (by omega)]
    refine blowup_contract_of D .t3 ht hcpos (d₂ := D.f y) (q₂ := D.f y - 1)
      ⟨by omega, by omega, rfl⟩ ?_ (by omega) (by omega) (by simp [BT.d1]; omega)
      (by simp [BT.d2]; omega) ?_ (by simp [BT.yb]; omega)
    · rw [hsk]; unfold un; split_ifs <;> omega
    · simp only [BT.sp]; split_ifs <;> omega

end TD

end Prop36

end Anderson4D
