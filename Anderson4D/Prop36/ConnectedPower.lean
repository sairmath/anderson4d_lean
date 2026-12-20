module

public import Anderson4D.Prop36.PowerCountingTwoKind

@[expose] public section

/-!
# Strict log deficit for connected two-kind graphs

After the last covariance edge is joined, a zero deficit fixes the
number of joined Green edges. It is even and increases strictly with
the rank. Equality with the total Green count would put the entire
connected graph in one block, whose deficit is positive for more than
two chains.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {kind : E → Bool} {src tgt : E → V}

omit [Fintype E] in
private theorem all_joined {n : ℕ} {p : Fin n → V × V} (hp : ChainValid p)
    (hn : n + 1 = Fintype.card V) {k : ℕ} (hk : k < n)
    (hc : ∀ f : V → Bool, (∀ e, f (src e) = f (tgt e)) → ∀ u v, f u = f v)
    (hall : ∀ e, joinStep src tgt p e ≤ k) : k + 1 = n := by
  have hb := isBlockFn_chainCl p (k + 1)
  have he (e : E) : chainCl p (k + 1) (src e) = chainCl p (k + 1) (tgt e) :=
    (hb.mem_iff.mp ((joinStep_le_iff hp hn e k).mp (hall e))).symm
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have him : univ.image (chainCl p (k + 1)) = {chainCl p (k + 1) v} := by
    ext t
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, _, rfl⟩
      have hh := hc (fun x => decide (chainCl p (k + 1) x = chainCl p (k + 1) v))
        (fun e => by rw [he e]) u v
      simpa using hh
    · rintro rfl
      exact ⟨v, Finset.mem_univ _, rfl⟩
  have hcard := card_chainCl hp (k + 1) (by omega)
  rw [him, Finset.card_singleton] at hcard
  omega

private theorem two_mul_zmax₂_lt_of (he : ∃ e, kind e = true)
    {g : ℕ} (hg : 0 < g) (hb : #{e | kind e = false} ≤ g)
    (hsharp : #{e | kind e = false} = g →
      (∀ f : V → Bool, (∀ e, f (src e) = f (tgt e)) → ∀ u v, f u = f v) ∧
      2 * #{e | kind e = false} + 4 * #{e | kind e = true} <
        4 * (Fintype.card V - 1)) :
    2 * zmax₂ kind src tgt < g := by
  let a := #{e | kind e = true}
  let n := Fintype.card V - 1
  have hn : n + 1 = Fintype.card V := by
    obtain ⟨e, _⟩ := he
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨src e⟩
    unfold n
    omega
  suffices hz : zmax₂ kind src tgt ≤ (g + 1) / 2 - 1 by omega
  refine Finset.sup_le fun p hp => ?_
  have hv := (Finset.mem_filter.mp hp).2
  rw [zeroCount₂, ite_eq_left he]
  apply Nat.sub_le_sub_right
  refine le_trans (b := #(Finset.Ico (a - 1) (a - 1 + (g + 1) / 2))) (card_le_card ?_)
    (by simp)
  intro k hk
  obtain ⟨hk, hz⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
  have hη (e : E) (h : kind e = true) : joinStep src tgt p e ≤ k :=
    (joinStep_le_pinStep p h).trans hk₁
  have heq : #{e | kind e = true ∧ joinStep src tgt p e ≤ k} = a := by
    congr 1
    exact Finset.filter_congr fun e _ => ⟨And.left, fun h => ⟨h, hη e h⟩⟩
  rw [chainDeficit₂_eq hv hn hk₂, heq] at hz
  have hlt : #{e | kind e = false ∧ joinStep src tgt p e ≤ k} < g := by
    have hsub : univ.filter (fun e => kind e = false ∧ joinStep src tgt p e ≤ k) ⊆
        univ.filter (fun e => kind e = false) := fun _ h =>
      Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp h).2.1⟩
    rcases hb.lt_or_eq with hbg|hbg
    · exact (card_le_card hsub).trans_lt hbg
    obtain ⟨hc, hd⟩ := hsharp hbg
    rw [← hbg]
    apply Finset.card_lt_card
    refine lt_of_le_of_ne hsub ?_
    intro h
    have hj (e : E) : joinStep src tgt p e ≤ k := by
      cases hke : kind e with
      | true => exact hη e hke
      | false =>
        have hm : e ∈ univ.filter (fun e => kind e = false) :=
          Finset.mem_filter.mpr ⟨mem_univ _, hke⟩
        rw [← h] at hm
        exact (Finset.mem_filter.mp hm).2.2
    have := all_joined hv hn hk₂ hc hj
    rw [h] at hz
    unfold n a at *
    omega
  have ha : 0 < a := Finset.card_pos.mpr (by
    obtain ⟨e, h⟩ := he
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  rw [Finset.mem_Ico]
  omega

/-- With at least one covariance, the log exponent costs two Green edges per log. -/
theorem two_mul_zmax₂_le (he : ∃ e, kind e = true) (src tgt : E → V) :
    2 * zmax₂ kind src tgt ≤ #{e | kind e = false} :=
  Nat.le_of_lt_succ (two_mul_zmax₂_lt_of he (Nat.succ_pos _) (Nat.le_succ _)
    (fun h => (Nat.ne_of_lt (Nat.lt_succ_self _) h).elim))

/-- Strict power counting when the whole cluster has strictly positive
deficit and the graph is connected. -/
theorem two_mul_zmax₂_lt (he : ∃ e, kind e = true)
    (hc : ∀ f : V → Bool, (∀ e, f (src e) = f (tgt e)) → ∀ u v, f u = f v)
    (hg : 0 < #{e | kind e = false})
    (hd : 2 * #{e | kind e = false} + 4 * #{e | kind e = true} <
      4 * (Fintype.card V - 1)) :
    2 * zmax₂ kind src tgt < #{e | kind e = false} :=
  two_mul_zmax₂_lt_of he hg le_rfl (fun _ => ⟨hc, hd⟩)

end

end Anderson4D.Prop36
