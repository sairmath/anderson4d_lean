module

public import Anderson4D.Prop36.Asymp.MeanFactor

@[expose] public section

/-!
# One contraction on the active slot space

Restrict to the surviving coordinates before applying Fubini. Locations
outside the carrier are padded by zero and never used by the products.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {p : Fin m × Fin m} {ps : List (Fin m × Fin m)}

def pad (A : Finset (Fin m)) (w : A → T4) (i : Fin m) :=
  if h : i ∈ A then w ⟨i, h⟩ else 0

def residual (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) (A : Finset (Fin m))
    (ps : List (Fin m × Fin m)) (G : Kernels) : SectionFn A :=
  fun ε x y w => activeFn ρ κ A ps G ε x y (pad A w)

private def splitTrace (e : Fin (2 * n) ≃o traceOf A p) :
    Fin (2 * n) ⊕ ↥(restOf A p) ≃ ↥A where
  toFun := Sum.elim (fun i => ⟨e i, (mem_relIcc.mp (e i).property).1⟩)
    (fun i => ⟨i, (mem_sdiff.mp i.property).1⟩)
  invFun i := if h : i.val ∈ traceOf A p then .inl (e.symm ⟨_, h⟩)
    else .inr ⟨_, mem_sdiff.mpr ⟨i.property, h⟩⟩
  left_inv := by
    rintro (i|i)
    · simp [(e i).property]
    · simp [(mem_sdiff.mp i.property).2]
  right_inv := by
    intro i
    dsimp only
    split <;> simp

theorem outside_congr (ρ : SmoothCutoff) (hf : IsFullyPairedOn κ A) (hp : Plan κ A ps)
    (hr : Ready A ps) (G : Kernels) (t : ℕ) (ε : ℝ) (x y : T4)
    {v w : Fin m → T4} (he : ∀ i ∈ A, v i = w i) :
    outside ρ κ A ps G t ε x y v = outside ρ κ A ps G t ε x y w := by
  have hd : ps.map (delta y v) = ps.map (delta y w) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨hl, hh⟩ := hp.endpoints hq
    rw [delta, he _ hl, he _ hh, dest_congr y he (hr _ hq)]
    rfl
  rw [outside, outside, hd]
  congr 1
  · congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [edge, edge, prev_congr x he, dest_congr y he (mem_erase.mp hi).2]
  · refine prod_congr rfl fun i hi => ?_
    rw [he _ hi, he _ (hf.apply_mem hi)]

variable {ρ : SmoothCutoff} {G : Kernels} {H : ℝ → T4 → ℝ}

theorem Contracts.remove (hp : Step κ A p) (hf : IsFullyPairedOn κ A)
    (hs : Plan κ (restOf A p) ps) (ho : ∀ q ∈ ps, p.2 < q.2)
    (hr : Ready A (p :: ps))
    (hn : 1 ≤ n) (e : Fin (2 * n) ≃o traceOf A p)
    {τ : PartialPairing (Fin (2 * n))} (ht : τ.IsFull)
    (he : ∀ i, (e (τ i)).val = κ (e i).val)
    (hc : Contracts (residual ρ κ (restOf A p) ps (Function.update G (p.2.val + 1)
      (contracted ρ hn τ (interior hn e G) (G p.1.val)))) H) :
    Contracts (residual ρ κ A (p :: ps) G) H := by
  let B := restOf A p
  let t := p.2.val + 1
  have hr' : t ∈ targets B :=
    mem_targets_rest (hr _ List.mem_cons_self) (Nat.lt_succ_self _)
  apply hc.step (contracts_segment ρ hn τ (interior hn e G) (G p.1.val)) (splitTrace e)
    (fun ε x y w => outside ρ κ B ps G t ε x y (pad B w))
    (fun x _ w => prev x (pad B w) B t) (fun _ y w => dest y (pad B w) t)
  · intro ε x y w
    let v := fun s => w (splitTrace e (.inr s))
    have hv (i) (hi : i ∈ B) : pad A w i = pad B v i := by
      rw [pad, pad, dite_eq_left (mem_sdiff.mp hi).1, dite_eq_left hi]
      rfl
    have hw : (fun i => pad A w (e i)) = fun i => w (splitTrace e (.inl i)) := by
      funext i
      rw [pad, dite_eq_left (mem_relIcc.mp (e i).property).1]
      rfl
    dsimp only [residual]
    rw [active_split ρ hp ho hr' hn e ht he,
      outside_congr ρ (hf.sdiff hp.paired.isFullyPairedOn) hs (hr.tail ho) G t ε x y hv,
      prev_congr x hv, dest_congr y hv hr', hw]
  · intro ε x y w
    exact active_update ρ κ ho hr' G _ ε x y _

end

end Anderson4D.Prop36.Extract.SingleChain
