module

public import Anderson4D.Prop36.Extract.State

@[expose] public section

/-!
# Pair counts and edge estimates during contraction

Each update transfers the pairs on the incoming and internal edges
along with those of the block. Future outgoing edges have degree zero.
For disjoint intervals, every future internal edge also has degree zero.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {l : List (Fin m × Fin m)} {p : Fin m × Fin m} {ρ : SmoothCutoff}

def Serial (l : List (Fin m × Fin m)) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, p.2 < q.2 → p.2 < q.1

structure Budget (ρ : SmoothCutoff) (A : Finset (Fin m)) (l : List (Fin m × Fin m))
    (d : Fin (m + 1) → ℕ) (H : Fin (m + 1) → Kernel) : Prop where
  count : #A + 2 * (∑ i ∈ live A, d i) = m
  fresh : ∀ p ∈ l, d p.2.succ = 0
  spatial : Physical ρ ∨ (Serial l ∧
    ∀ p ∈ l, ∀ i : Fin m, p.1 < i → d i.castSucc = 0)
  gen : ∀ i, Generated ρ (d i) (H i)
  bound : ∀ i, EdgeBound (H i) (d i - 1)

theorem Budget.start (h : Physical ρ ∨ Serial l) :
    Budget ρ univ l (fun _ => 0) (fun _ => free) :=
  ⟨by simp, fun _ _ => rfl, h.imp_right (fun h => ⟨h, fun _ _ _ _ => rfl⟩),
    fun _ => .green, fun _ => green_edge⟩

theorem Generated.zero {d : ℕ} {H : Kernel} (h : Generated ρ d H) (hz : d = 0) : H = free := by
  cases h with
  | green => rfl
  | insert => omega

variable {d : Fin (m + 1) → ℕ} {H : Fin (m + 1) → Kernel}

theorem update_sum {s : Finset (Fin (m + 1))} {i} (hi : i ∈ s) (hz : d i = 0) (a : ℕ) :
    ∑ k ∈ s, Function.update d i a k = a + ∑ k ∈ s, d k := by
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ d hi, Function.update_self, hz, zero_add]
  exact congrArg (a + ·) (sum_congr rfl fun _ hk => Function.update_of_ne (mem_erase.mp hk).1 _ _)

theorem Budget.step (h : Budget ρ A (p :: l) d H) (hp : Piece κ A p)
    (hi : Increasing (p :: l)) (ht : p.2.succ ∈ live (A \ trace A p))
    (e : Fin (n + 1) ≃o ↥(trace A p)) (Γ : Block (n + 1))
    (hg : IsPrimitive (Γ.internal 0)) :
    Budget ρ (A \ trace A p) l
      (Function.update d p.2.succ (d p.1.castSucc + (n + 1) / 2 + ∑ s, inner Γ e d s))
      (Function.update H p.2.succ (contract ρ Γ (H p.1.castSucc) (inner Γ e H))) := by
  have hs : trace A p ⊆ A := relIcc_subset_active _ _ _
  have he := size_block Γ e
  have hn : 2 ≤ n + 1 := he.1 ▸ hp.valid.two_le_card
  have hlt := (List.pairwise_cons.mp hi).1
  have hgen (s) : Generated ρ (inner Γ e d s) (inner Γ e H s) := h.gen _
  have hb (s) : SpatialBound (inner Γ e d s) (inner Γ e H s) := by
    rcases h.spatial with hphys|⟨_, hz⟩
    · exact hphys (hgen s)
    have hl : p.1 < (e ((pathIndex Γ).symm s).succ).val := by
      rw [← (hp.ends e).1]
      exact e.lt_iff_lt.mpr (Fin.succ_pos _)
    have he' : inner Γ e d s = 0 := hz p (by simp) _ hl
    rw [(hgen s).zero he', he']
    exact free_spatial
  constructor
  · rw [update_sum ht (h.fresh p (by simp)), card_sdiff_of_subset hs]
    have hc := h.count
    rw [live_split hs, sum_union live_disjoint, sum_inner Γ e, (hp.ends e).1] at hc
    have := card_le_card hs
    omega
  · intro q hq
    rw [Function.update_of_ne (Fin.succ_injective _ |>.ne (hlt q hq).ne')]
    exact h.fresh q (by simp [hq])
  · refine h.spatial.imp_right fun ⟨hs', hz⟩ => ⟨?_, ?_⟩
    · exact fun a ha b hb => hs' a (by simp [ha]) b (by simp [hb])
    · intro q hq i hi'
      have hl := hs' p (by simp) q (by simp [hq]) (hlt q hq)
      have hne : i.castSucc ≠ p.2.succ := by
        intro he'
        have hval : i.val = p.2.val + 1 := congrArg Fin.val he'
        omega
      rw [Function.update_of_ne hne]
      exact hz q (by simp [hq]) i hi'
  · intro i
    by_cases h' : i = p.2.succ
    · rw [h', Function.update_self, Function.update_self]
      exact .insert Γ hg hn (h.gen _) hgen
    rw [Function.update_of_ne h', Function.update_of_ne h']
    exact h.gen _
  · intro i
    by_cases h' : i = p.2.succ
    · rw [h', Function.update_self, Function.update_self]
      exact contract_bound Γ hg hn (h.bound _) hgen hb
    rw [Function.update_of_ne h', Function.update_of_ne h']
    exact h.bound _

end

end Anderson4D.Prop36.Extract
