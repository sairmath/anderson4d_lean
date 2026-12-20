module

public import Anderson4D.Prop36.Asymp.MeanStep

@[expose] public section

/-!
# Iterating the contractions of a fully paired chain

Count every pair exactly once, either in the active carrier or in a
modified edge. The previous target of an outgoing difference has count
zero, since the schedule processes right endpoints in increasing order.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open MeasureTheory Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {p : Fin m × Fin m} {ps : List (Fin m × Fin m)}

theorem Plan.budget (h : Plan κ A ps) : 2 * ps.length ≤ #A := by
  induction ps generalizing A with
  | nil => simp
  | cons p ps ih =>
    have := ih h.2
    have := card_sdiff_relIcc_add_two_le h.1.paired
    simp only [List.length_cons]
    omega

private theorem updated_count (hp : Step κ A p)
    (hr : p.2.val + 1 ∈ targets (restOf A p))
    (hn : 1 ≤ n) (e : Fin (2 * n) ≃o traceOf A p)
    (d : ℕ → ℕ) (hd : d (p.2.val + 1) = 0) :
    (∑ t ∈ targets (restOf A p), Function.update d (p.2.val + 1)
      (d p.1.val + (∑ i, d (e (primitiveEdgeRight n hn i)).val.val) + n) t) +
        #(restOf A p) / 2 = (∑ t ∈ targets A, d t) + #A / 2 := by
  have hn' : #(traceOf A p) = 2 * n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e.toEquiv).symm
  have he := card_sdiff_add_card_eq_card (relIcc_subset_active A p.1 p.2)
  change #(restOf A p) + #(traceOf A p) = #A at he
  rw [sum_step hp hn e d, ← add_sum_erase _ _ hr, Function.update_self,
    ← add_sum_erase _ d hr, hd]
  let t := p.2.val + 1
  have h (a : ℕ) : (∑ i ∈ (targets (restOf A p)).erase t, Function.update d t a i) =
      ∑ i ∈ (targets (restOf A p)).erase t, d i :=
    sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  rw [h]
  unfold t
  omega

private theorem empty_contracts (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) (G : Kernels) :
    Contracts (residual ρ κ ∅ [] G) (G m) := by
  intro ε x y K _
  simp [residual, activeFn, targets, edge, dest, prev, covariances, pointsMeasure,
    integral_const, Measure.real]

theorem Plan.contract (ρ : SmoothCutoff) (h : Plan κ A ps)
    (ho : ps.Pairwise (fun p q => p.2 < q.2)) (hr : Ready A ps)
    (hf : IsFullyPairedOn κ A)
    (hc : Proposition41 ρ ∨ #A = 2 * ps.length)
    (G : Kernels) (d : ℕ → ℕ) (hg : ∀ t, Live (G t) (d t))
    (hd : ∀ p ∈ ps, d (p.2.val + 1) = 0) :
    ∃ H, Contracts (residual ρ κ A ps G) H ∧ Live H ((∑ t ∈ targets A, d t) + #A / 2) := by
  induction ps generalizing A G d with
  | nil =>
    have he : A = ∅ := h
    subst A
    exact ⟨G m, empty_contracts _ _ _, by simpa [targets] using hg m⟩
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := h
    obtain ⟨ho', ho⟩ := List.pairwise_cons.mp ho
    have hr' : p.2.val + 1 ∈ targets (restOf A p) :=
      mem_targets_rest (hr p List.mem_cons_self) (Nat.lt_succ_self _)
    obtain ⟨n, hn, hcount, e, τ, ht, he⟩ := hp.enumerate
    have hnext : PrimitiveControl ρ n hn ∧
        (Proposition41 ρ ∨ #(restOf A p) = 2 * ps.length) := by
      rcases hc with hc|hc
      · exact ⟨control_of_proposition41 hc hn, .inl hc⟩
      rw [List.length_cons] at hc
      have hb : 2 * ps.length ≤ #(restOf A p) := hs.budget
      have ha := card_sdiff_add_card_eq_card (relIcc_subset_active A p.1 p.2)
      change #(restOf A p) + #(traceOf A p) = #A at ha
      change #(traceOf A p) = 2 * n at hcount
      obtain rfl : n = 1 := by omega
      exact ⟨control_one ρ, .inr (by omega)⟩
    let t := p.2.val + 1
    let H := contracted ρ hn τ (interior hn e G) (G p.1.val)
    let b := d p.1.val + (∑ i, d (e (primitiveEdgeRight n hn i)).val.val) + n
    have hH : Live H b := (hg p.1.val).insert hnext.1 ht (G := interior hn e G)
      (e := fun i => d (e (primitiveEdgeRight n hn i)).val.val) (fun i => hg _)
    have hU (i : ℕ) :
        Live (Function.update G t H i) (Function.update d t b i) := by
      by_cases hi : i = t
      · subst i
        simpa using hH
      · simpa [hi] using hg i
    have hd' (q) (hq : q ∈ ps) : Function.update d t b (q.2.val + 1) = 0 := by
      have hh := ho' q hq
      rw [Function.update_of_ne (show q.2.val + 1 ≠ t by unfold t; omega)]
      exact hd _ (List.mem_cons_of_mem _ hq)
    obtain ⟨J, hJ, hL⟩ := ih hs ho (hr.tail ho') (hf.sdiff hp.paired.isFullyPairedOn)
      hnext.2 _ _ hU hd'
    refine ⟨J, Contracts.remove hp hf hs ho' hr hn e (mem_primitiveFullPairings.mp ht).1 he hJ, ?_⟩
    rw [← updated_count hp hr' hn e d (hd p List.mem_cons_self)]
    exact hL

end

end Anderson4D.Prop36.Extract.SingleChain
