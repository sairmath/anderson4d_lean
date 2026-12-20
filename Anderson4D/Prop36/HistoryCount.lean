module

public import Anderson4D.Prop36.HistoryBlowup
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The diagram count behind the covariance sum rule (blueprint node D6)

We prove
`∑_{m₁ + m₂ = 2v, m₁, m₂ ≥ 1} twoChainHistorySum m₁ m₂ = 4 ^ (v - 1) * (v - 1)!`.

Write `H n = ∑_{D : TD n admissible} h(D)` for the word diagrams on `n` slots.  For
`v ≥ 1`:

* `TD.h_eq_sum_bubbles`: `h(D)` is the sum over the bubbles `{x < y}` of `D` of the number of
  histories of `D` starting from the partition in which `{x, y}` is merged;
* by `TD.blowup_contract` every bubble of an admissible `D` comes from a blow-up of the
  admissible diagram `contract D x y`, and by `TD.blowup_hist` the histories in question
  are those of `contract D x y`;
* conversely (`TD.blowup_adm`, `TD.blowup_edges`, `TD.contract_blowup`,
  `TD.bubbleType_blowup`) the blow-ups of an admissible `D'` at its `v` vertices with the
  four types are admissible diagrams with a marked bubble, and this is a bijection.

Hence `H (2v + 2) = 4 v H (2v)` and `H 2 = 1`.
-/

namespace Anderson4D

namespace Prop36

open Finset

namespace TD

variable {n : ℕ}

/-- The sum of `h` over the admissible word diagrams on `n` slots. -/
noncomputable def H (n : ℕ) : ℕ := ∑ D : TD n, if D.Adm then D.h else 0

/-- The bubbles of `D`, as pairs `x < y` of vertices joined by exactly two Green edges. -/
def bubbles (D : TD n) : Finset (ℕ × ℕ) :=
  D.verts.offDiag.filter fun p => p.1 < p.2 ∧ D.edges {p.1} {p.2} = 2

theorem mem_bubbles (D : TD n) (p : ℕ × ℕ) :
    p ∈ D.bubbles ↔ p.1 ∈ D.verts ∧ p.2 ∈ D.verts ∧ p.1 < p.2 ∧ D.edges {p.1} {p.2} = 2 := by
  unfold bubbles
  rw [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by omega⟩, h3, h4⟩

/-- **First-merge decomposition** of `h`. -/
theorem h_eq_sum_bubbles (D : TD n) (hcard : 2 ≤ D.verts.card) :
    D.h = ∑ p ∈ D.bubbles,
      hist D.edges D.edges_comm (D.verts.card - 2) (mergeB D.sing {p.1} {p.2}) := by
  unfold h
  obtain ⟨k, hk⟩ : ∃ k, D.verts.card - 1 = k + 1 := ⟨D.verts.card - 2, by omega⟩
  have hk2 : D.verts.card - 2 = k := by omega
  rw [hk, hk2, hist_succ]
  unfold sing
  rw [sym2_image, filter_image, sum_image (fun z _ w _ h =>
    Sym2.map.injective (fun a b h => singleton_injective h) h)]
  have hdiag : ∀ z : Sym2 ℕ, (Sym2.map (fun v : ℕ => ({v} : Finset ℕ)) z).IsDiag ↔ z.IsDiag :=
    fun z => Sym2.isDiag_map (fun a b h => singleton_injective h)
  simp only [hdiag]
  rw [sum_sym2_filter_not_isDiag]
  unfold bubbles
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [Sym2.map_mk, Sym2.lift_mk]
  by_cases h1 : p.1 < p.2
  · simp only [h1, true_and, ite_true]
  · simp only [h1, false_and, ite_false]

theorem not_adm_of_s (D : TD n) (hn : 1 ≤ n) (hs : D.s = 0 ∨ D.s = n) : ¬ D.Adm := by
  intro hD
  apply hD 0 (by omega) (n - 1) (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i hi _
  have := D.f_lt i (by omega)
  omega

/-! ### The base case -/

/-- The unique admissible word diagram on two slots, `a | a`. -/
def aa : TD 2 where
  s := 1
  f i := if i = 0 then 1 else if i = 1 then 0 else i
  s_le := by omega
  f_lt i hi := by split_ifs <;> omega
  f_f i hi := by split_ifs <;> first | omega | contradiction
  f_ne i hi := by split_ifs <;> omega
  f_ge i hi := by split_ifs <;> omega

theorem eq_aa (D : TD 2) (hD : D.s = 1) : D = aa := by
  have h0 := D.f_lt 0 (by omega)
  have h0' := D.f_ne 0 (by omega)
  have h1 := D.f_f 0 (by omega)
  ext1
  · exact hD
  · funext i
    show D.f i = if i = 0 then 1 else if i = 1 then 0 else i
    split_ifs with hi hi'
    · subst hi; omega
    · subst hi'
      have : D.f 0 = 1 := by omega
      rw [this] at h1; exact h1
    · exact D.f_ge i (by omega)

theorem aa_adm : aa.Adm := by
  intro a ha b hb hc
  obtain ⟨hab, -, hch, hcl⟩ := hc
  have hs : aa.s = 1 := rfl
  rw [hs] at hch
  have hab' : a = b := by omega
  subst hab'
  have := hcl a (by omega) le_rfl
  have hne := aa.f_ne a ha
  omega

theorem aa_h : aa.h = 1 := by
  unfold h
  have : aa.verts.card = 1 := by
    have := aa.two_mul_card_verts
    omega
  rw [this]
  rfl

theorem H_two : H 2 = 1 := by
  unfold H
  rw [Finset.sum_eq_single aa]
  · rw [ite_eq_left aa_adm, aa_h]
  · intro D _ hD
    rw [ite_eq_right]
    intro hadm
    apply hD
    apply eq_aa
    have := D.s_le
    by_contra hs
    exact not_adm_of_s D (by omega) (by omega) hadm
  · intro h; exact absurd (mem_univ aa) h

/-! ### The recursion -/

/-- Histories starting with a bubble of a blow-up. -/
theorem hist_bubble_eq (D : TD (n + 2)) (D' : TD n) {c : ℕ} (hc : c ∈ D'.verts) (t : BT)
    (hD : blowup D' c t = D) (k : ℕ) :
    hist D.edges D.edges_comm k (mergeB D.sing {c} {t.yb c (D'.f c)}) =
      hist D'.edges D'.edges_comm k D'.sing := by
  subst hD
  exact blowup_hist D' hc t k

theorem yb_gt (t : BT) {q₁ q₂ : ℕ} (h : q₁ < q₂) : q₁ < t.yb q₁ q₂ := by
  cases t <;> simp only [BT.yb] <;> omega

theorem card_BT : Fintype.card BT = 4 := rfl

theorem H_succ (v : ℕ) (hv : 1 ≤ v) : H (2 * v + 2) = 4 * v * H (2 * v) := by
  set N := 2 * v + 2 with hN
  -- the bubble decomposition, as a sum over admissible diagrams with a marked bubble
  set L : Finset (TD (2 * v + 2) × (ℕ × ℕ)) :=
    (univ ×ˢ (range N ×ˢ range N)).filter fun x => x.1.Adm ∧ x.2 ∈ x.1.bubbles with hL
  set R : Finset (TD (2 * v) × (ℕ × BT)) :=
    (univ ×ˢ (range (2 * v) ×ˢ univ)).filter fun y => y.1.Adm ∧ y.2.1 ∈ y.1.verts with hR
  have hcardV : ∀ D : TD (2 * v + 2), D.verts.card = v + 1 := fun D => by
    rw [card_verts]; omega
  have hcardV' : ∀ D : TD (2 * v), D.verts.card = v := fun D => by
    rw [card_verts]; omega
  have step1 : H N = ∑ x ∈ L, hist x.1.edges x.1.edges_comm (x.1.verts.card - 2)
      (mergeB x.1.sing {x.2.1} {x.2.2}) := by
    unfold H
    rw [hL, sum_filter, sum_product]
    refine sum_congr rfl fun D _ => ?_
    by_cases hD : D.Adm
    · rw [ite_eq_left hD, h_eq_sum_bubbles D (by rw [hcardV]; omega), ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_product, mem_range, hD, true_and]
      constructor
      · intro hp
        have := (D.mem_bubbles p).1 hp
        exact ⟨⟨((D.mem_verts).1 this.1).1, ((D.mem_verts).1 this.2.1).1⟩, hp⟩
      · exact fun h => h.2
    · rw [ite_eq_right hD]
      symm
      apply sum_eq_zero
      intro p _
      rw [ite_eq_right (fun h => hD h.1)]
  have step2 : ∑ x ∈ L, hist x.1.edges x.1.edges_comm (x.1.verts.card - 2)
      (mergeB x.1.sing {x.2.1} {x.2.2}) = ∑ x ∈ L, (contract x.1 x.2.1 x.2.2).h := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨D, a, b⟩ := x
    rw [hL, mem_filter] at hx
    obtain ⟨-, hD, hp⟩ := hx
    obtain ⟨ha, hb, hab, he⟩ := (D.mem_bubbles _).1 hp
    obtain ⟨hmem, hbl, hyb⟩ := blowup_contract D ha hb hab he
    dsimp only at hyb ⊢
    conv_lhs => rw [← hyb]
    rw [hist_bubble_eq D _ hmem _ hbl]
    unfold h
    rw [hcardV, hcardV']
    congr 1
  have step3 : ∑ x ∈ L, (contract x.1 x.2.1 x.2.2).h = ∑ y ∈ R, y.1.h := by
    apply Finset.sum_nbij' (fun x => (contract x.1 x.2.1 x.2.2, (x.2.1, bubbleType x.1 x.2.1 x.2.2)))
      (fun y => (blowup y.1 y.2.1 y.2.2, (y.2.1, y.2.2.yb y.2.1 (y.1.f y.2.1))))
    · rintro ⟨D, a, b⟩ hx
      rw [hL, mem_filter] at hx
      obtain ⟨-, hD, hp⟩ := hx
      obtain ⟨ha, hb, hab, he⟩ := (D.mem_bubbles _).1 hp
      obtain ⟨hmem, hbl, -⟩ := blowup_contract D ha hb hab he
      rw [hR, mem_filter, mem_product, mem_product]
      refine ⟨⟨mem_univ _, mem_range.2 ((mem_verts _).1 hmem).1, mem_univ _⟩, ?_, hmem⟩
      exact adm_of_blowup _ hmem _ (by rw [hbl]; exact hD)
    · rintro ⟨D', c, t⟩ hy
      rw [hR, mem_filter] at hy
      obtain ⟨-, hD', hc⟩ := hy
      have hv := blowup_mem_verts D' hc t
      rw [hL, mem_filter, mem_product, mem_product]
      refine ⟨⟨mem_univ _, mem_range.2 ((mem_verts _).1 hv.1).1,
        mem_range.2 ((mem_verts _).1 hv.2).1⟩, blowup_adm D' hc t hD', ?_⟩
      rw [mem_bubbles]
      exact ⟨hv.1, hv.2, yb_gt t (lt_f_of_mem D' hc).1, blowup_edges D' hc t hD'⟩
    · rintro ⟨D, a, b⟩ hx
      rw [hL, mem_filter] at hx
      obtain ⟨-, hD, hp⟩ := hx
      obtain ⟨ha, hb, hab, he⟩ := (D.mem_bubbles _).1 hp
      obtain ⟨-, hbl, hyb⟩ := blowup_contract D ha hb hab he
      dsimp only
      rw [hbl, hyb]
    · rintro ⟨D', c, t⟩ hy
      rw [hR, mem_filter] at hy
      obtain ⟨-, hD', hc⟩ := hy
      dsimp only
      rw [contract_blowup D' hc t hD', bubbleType_blowup D' hc t hD']
    · intro x _; rfl
  have step4 : ∑ y ∈ R, y.1.h = 4 * v * H (2 * v) := by
    rw [hR, sum_filter, sum_product]
    unfold H
    rw [mul_sum]
    refine sum_congr rfl fun D' _ => ?_
    rw [sum_product]
    by_cases hD' : D'.Adm
    · rw [ite_eq_left hD']
      have : ∀ c ∈ range (2 * v), (∑ t : BT, if D'.Adm ∧ c ∈ D'.verts then D'.h else 0) =
          if c ∈ D'.verts then 4 * D'.h else 0 := by
        intro c _
        by_cases hc : c ∈ D'.verts
        · simp only [hD', hc, and_self, ite_true, sum_const, card_univ, card_BT, smul_eq_mul]
        · simp only [hc, and_false, ite_false, sum_const_zero]
      rw [sum_congr rfl this, ← sum_filter]
      have hf : (range (2 * v)).filter (· ∈ D'.verts) = D'.verts := by
        ext c
        simp only [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨((mem_verts _).1 h).1, h⟩⟩
      rw [hf, sum_const, hcardV', smul_eq_mul]
      ring
    · rw [ite_eq_right hD', mul_zero]
      apply sum_eq_zero
      intro c _
      apply sum_eq_zero
      intro t _
      rw [ite_eq_right (fun h => hD' h.1)]
  rw [step1, step2, step3, step4]

theorem H_closed (v : ℕ) (hv : 1 ≤ v) : H (2 * v) = 4 ^ (v - 1) * (v - 1).factorial := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv'
    · simpa using H_two
    · rw [show 2 * (v + 1) = 2 * v + 2 by ring, H_succ v hv', ih hv']
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
      ring

end TD

/-- The two-chain sums vanish when one chain is empty. -/
theorem twoChainHistorySum_zero_left (m : ℕ) (hm : 1 ≤ m) : twoChainHistorySum 0 m = 0 := by
  rw [twoChainHistorySum_eq_sum_TD]
  apply sum_eq_zero
  intro D _
  rw [ite_eq_right]
  rintro ⟨hs, hD⟩
  exact TD.not_adm_of_s D (by omega) (Or.inl hs) hD

theorem twoChainHistorySum_zero_right (m : ℕ) (hm : 1 ≤ m) : twoChainHistorySum m 0 = 0 := by
  rw [twoChainHistorySum_eq_sum_TD]
  apply sum_eq_zero
  intro D _
  rw [ite_eq_right]
  rintro ⟨hs, hD⟩
  exact TD.not_adm_of_s D (by omega) (Or.inr hs) hD

theorem twoChainHistorySum_nonneg (m₁ m₂ : ℕ) : 0 ≤ twoChainHistorySum m₁ m₂ := Nat.zero_le _

/-- The full antidiagonal sum is the total `H`. -/
theorem sum_antidiagonal_twoChainHistorySum (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N, twoChainHistorySum p.1 p.2 = TD.H N := by
  have h1 : ∀ p ∈ Finset.antidiagonal N, twoChainHistorySum p.1 p.2 =
      ∑ D : TD N, if D.s = p.1 ∧ D.Adm then D.h else 0 := by
    rintro ⟨a, b⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    exact twoChainHistorySum_eq_sum_TD a b
  rw [sum_congr rfl h1, sum_comm]
  unfold TD.H
  refine sum_congr rfl fun D _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  have hs := D.s_le
  rw [sum_eq_single D.s]
  · simp only [true_and]
  · intro k _ hk
    rw [ite_eq_right (fun h => hk h.1.symm)]
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- **Blueprint node D6.**  The two-chain history sums along the antidiagonal `2v`:
`∑_{m₁ + m₂ = 2v, m₁, m₂ ≥ 1} H(m₁, m₂) = 4 ^ (v - 1) (v - 1)!`. -/
theorem sum_twoChainHistorySum (v : ℕ) (hv : 1 ≤ v) :
    ∑ p ∈ (Finset.antidiagonal (2 * v)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
      twoChainHistorySum p.1 p.2 = 4 ^ (v - 1) * (v - 1).factorial := by
  rw [Finset.sum_filter_of_ne, sum_antidiagonal_twoChainHistorySum, TD.H_closed v hv]
  rintro ⟨a, b⟩ hp hne
  rw [Finset.mem_antidiagonal] at hp
  dsimp only at hne ⊢
  constructor
  · by_contra h
    have ha : a = 0 := by omega
    subst ha
    exact hne (twoChainHistorySum_zero_left b (by omega))
  · by_contra h
    have hb : b = 0 := by omega
    subst hb
    exact hne (twoChainHistorySum_zero_right a (by omega))

end Prop36

end Anderson4D
