module

public import Anderson4D.Prop36.Asymp.MeanReduction

@[expose] public section

/-!
# Every nonprimitive one-chain diagram with four slots

The two possible slot orders are aabb and abba. Each has two contractions
of order one. For aabb the second block uses the modified incoming edge.
For abba the second block uses the modified interior edge.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open SingleChain MeasureTheory Filter Topology Finset

namespace Four

def serial : PartialPairing (Fin 4) where
  toFun := ![1, 0, 3, 2]
  involutive := by decide

def nested : PartialPairing (Fin 4) := ⟨Fin.rev, Fin.rev_involutive⟩

private def crossing : PartialPairing (Fin 4) where
  toFun := ![2, 3, 0, 1]
  involutive := by decide

theorem classify (κ : PartialPairing (Fin 4)) (hf : κ.IsFull) (hp : ¬ IsPrimitive κ) :
    κ = serial ∨ κ = nested := by
  have h₀ := hf 0
  have h₁ := hf 1
  have h₂ := hf 2
  have h (i j : Fin 4) : κ i = j → κ j = i := fun he => he ▸ κ.apply_apply i
  have a : κ 0 = 1 ∨ κ 0 = 2 ∨ κ 0 = 3 := by omega
  have cases : (κ 0 = 1 ∧ κ 1 = 0 ∧ κ 2 = 3 ∧ κ 3 = 2) ∨
      (κ 0 = 3 ∧ κ 1 = 2 ∧ κ 2 = 1 ∧ κ 3 = 0) ∨
      (κ 0 = 2 ∧ κ 1 = 3 ∧ κ 2 = 0 ∧ κ 3 = 1) := by
    rcases a with h1|h2|h3
    · have h' := h _ _ h1
      have h'' : κ 2 = 3 := by
        have := h 2 0
        have := h 2 1
        omega
      exact .inl ⟨h1, h', h'', h _ _ h''⟩
    · have h' := h _ _ h2
      have h'' : κ 1 = 3 := by
        have := h 1 0
        have := h 1 2
        omega
      exact .inr (.inr ⟨h2, h'', h', h _ _ h''⟩)
    · have h' := h _ _ h3
      have h'' : κ 1 = 2 := by
        have := h 1 0
        have := h 1 3
        omega
      exact .inr (.inl ⟨h3, h'', h _ _ h'', h'⟩)
  rcases cases with hs|hn|hc
  · left
    apply PartialPairing.ext
    intro i
    fin_cases i
    exacts [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  · right
    apply PartialPairing.ext
    intro i
    fin_cases i
    exacts [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  · have he : κ = crossing := by
      apply PartialPairing.ext
      intro i
      fin_cases i
      exacts [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    exact (hp (he.symm ▸ (by decide : IsPrimitive crossing))).elim

theorem serial_extract : extract serial = [(0, 1), (2, 3)] := by decide

theorem nested_extract : extract nested = [(1, 2), (0, 3)] := by decide

variable (ρ : SmoothCutoff)

abbrev green : ℝ → T4 → ℝ := fun _ => greenFn

private abbrev block (F H : ℝ → T4 → ℝ) :=
  segment ρ (n := 1) le_rfl pairingFinTwo (fun _ => H) F

abbrev insertPair (F H : ℝ → T4 → ℝ) :=
  contracted ρ (n := 1) le_rfl pairingFinTwo (fun _ => H) F

theorem live_insertPair {F H : ℝ → T4 → ℝ} {a b : ℕ} (hf : Live F a) (hh : Live H b) :
    Live (insertPair ρ F H) (a + b + 1) := by
  have hm : pairingFinTwo ∈ primitiveFullPairings 1 := by rw [primitiveFullPairings_one_eq]; simp
  have h := hf.insert (control_one ρ) hm
    (G := fun _ => H) (e := fun _ => b) (fun _ => hh)
  rw [Finset.sum_const, card_univ, Fintype.card_fin, show (2 * 1 - 1 : ℕ) • b = b from one_smul ℕ b] at h
  exact h

private lemma block_eq (F H : ℝ → T4 → ℝ) (ε : ℝ) (x y : T4) (v : Fin 2 → T4) :
    block ρ F H ε x y v =
      F ε (x - v 0) * (H ε (v 0 - v 1) * ρ.etaEpsT4 ε (v 0 - v 1) *
        (greenFn (v 1 - y) - greenFn (v 0 - y))) := by
  rw [block, segment, primitiveIntegrand, primitiveChainProduct, primitiveCovarianceProduct,
    pairingFinTwo_lowerSupport, prod_singleton, pairingFinTwo_zero]
  simp [primitiveEdgeLeft, primitiveEdgeRight, primitiveLast]

private lemma contracts_block (F H : ℝ → T4 → ℝ) :
    Contracts (block ρ F H) (insertPair ρ F H) :=
  contracts_segment _ _ _ _ _

private def orderSerial : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def orderNested : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  orderSerial.trans (Equiv.swap 0 1 |>.trans (Equiv.swap 0 2))


private theorem det_serial (ε : ℝ) (x y : T4) (w : Fin 4 → T4) :
    detIntegrand ρ ε 4 serial (assemble x y w) =
      (greenFn (w 2 - w 3) * ρ.etaEpsT4 ε (w 2 - w 3) *
        (greenFn (w 3 - y) - greenFn (w 2 - y))) *
      block ρ green green ε x (w 2) ![w 0, w 1] := by
  have hs : serial.pairSupport.filter (fun i => i < serial i) = {0, 2} := by decide
  rw [detIntegrand, hs, serial_extract, Fin.prod_univ_succ, Fin.prod_univ_four,
    prod_insert (by decide), prod_singleton, block_eq]
  norm_num [diffFactor, assemble, varIdx, serial, green, Fin.ext_iff]
  ring

private theorem det_nested (ε : ℝ) (x y : T4) (w : Fin 4 → T4) :
    detIntegrand ρ ε 4 nested (assemble x y w) =
      (greenFn (x - w 0) * ρ.etaEpsT4 ε (w 0 - w 3) *
        (greenFn (w 3 - y) - greenFn (w 0 - y))) *
      block ρ green green ε (w 0) (w 3) ![w 1, w 2] := by
  have hs : nested.pairSupport.filter (fun i => i < nested i) = {0, 1} := by decide
  rw [detIntegrand, hs, nested_extract, Fin.prod_univ_succ, Fin.prod_univ_four,
    prod_insert (by decide), prod_singleton, block_eq]
  norm_num [diffFactor, assemble, varIdx, nested, green, Fin.ext_iff]
  ring

theorem serial_reduction (Γ : Block 4) (h : Γ.internal 0 = serial) :
    Contracts (original ρ Γ) (insertPair ρ (insertPair ρ green green) green) := by
  apply (contracts_block ρ (insertPair ρ green green) green).step (n := 1)
    (contracts_block ρ green green) orderSerial
    (fun ε _ y w => greenFn (w 0 - w 1) * ρ.etaEpsT4 ε (w 0 - w 1) *
      (greenFn (w 1 - y) - greenFn (w 0 - y)))
    (fun x _ _ => x) (fun _ _ w => w 0)
  · intro ε x y w
    rw [original, h, det_serial]
    have he : (fun i => w (orderSerial (.inl i))) = ![w 0, w 1] := by
      funext i; fin_cases i <;> rfl
    dsimp only
    rw [he]
    rfl
  · intro ε x y v
    rw [block_eq, mul_comm]

theorem nested_reduction (Γ : Block 4) (h : Γ.internal 0 = nested) :
    Contracts (original ρ Γ) (insertPair ρ green (insertPair ρ green green)) := by
  apply (contracts_block ρ green (insertPair ρ green green)).step (n := 1)
    (contracts_block ρ green green) orderNested
    (fun ε x y w => greenFn (x - w 0) * ρ.etaEpsT4 ε (w 0 - w 1) *
      (greenFn (w 1 - y) - greenFn (w 0 - y)))
    (fun _ _ w => w 0) (fun _ _ w => w 1)
  · intro ε x y w
    rw [original, h, det_nested]
    have he : (fun i => w (orderNested (.inl i))) = ![w 1, w 2] := by
      funext i; fin_cases i <;> rfl
    dsimp only
    rw [he]
    rfl
  · intro ε x y v
    rw [block_eq]
    unfold green
    ring

end Four

theorem remainingMeans_four (ρ : SmoothCutoff) (Γ : Block 4)
    (hp : ¬ IsPrimitive (Γ.internal 0)) (u : Fin 1 → Z4 × Z4) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖diagramValue ρ ε _ u Γ‖ ≤ C * |Real.log ε| ^ (4 / 2 - 1 : ℕ) := by
  have h := Four.live_insertPair ρ live_green live_green
  rcases Four.classify (Γ.internal 0) (block_full Γ) hp with hs|hn
  · exact mean_bound_of_contracts (Four.serial_reduction ρ Γ hs)
      (Four.live_insertPair ρ h live_green) u
  · exact mean_bound_of_contracts (Four.nested_reduction ρ Γ hn)
      (Four.live_insertPair ρ live_green h) u

end

end Anderson4D.Prop36.Extract
