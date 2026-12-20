module

public import Anderson4D.Prop36.Extract.Physical
public import Anderson4D.Prop36.Extract.Endpoint

@[expose] public section

/-!
# Reduction to the two-point integral of one Proposition 4.1 summand

The pairing and all internal edges are arbitrary. Both integration
measures are the paper measure and no coupling is included. At points
where the original integral is undefined, its Lean value is zero and
the upper bound follows directly.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology ChainDiagram Finset

/-- The remaining kernel estimate, with no diagram or extraction data. -/
def EndpointBound (ρ : SmoothCutoff) : Prop :=
  ∀ {q : ℕ} (hq : 1 ≤ q) (κ : PartialPairing (Fin (2 * q))),
    κ ∈ primitiveFullPairings q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (h : T4 → ℝ) (G : Fin (2 * q - 1) → T4 → ℝ), UnitKernel h → (∀ i, UnitKernel (G i)) →
      ∀ x : T4, x ≠ 0 → Integrable (collapsed h (summand ρ ε hq G κ) x) twoPoints →
        |∫ p, collapsed h (summand ρ ε hq G κ) x p ∂twoPoints| ≤
          C * |Real.log ε| ^ q * invSqKer x

variable {m n : ℕ} {ρ : SmoothCutoff}

/-- Index the path directly by its number of slots. -/
def raw (ρ : SmoothCutoff) (ε : ℝ) (hm : 1 ≤ m) (κ : PartialPairing (Fin m))
    (h : T4 → ℝ) (G : Fin (m - 1) → T4 → ℝ) (x : T4) (v : Fin m → T4) : ℝ :=
  h (x - v ⟨0, hm⟩) * ((greenFn (v ⟨m - 1, by omega⟩) - greenFn (v ⟨0, hm⟩)) *
    ((∏ i : Fin (m - 1), G i (v ⟨i.val, by omega⟩ - v ⟨i.val + 1, by omega⟩)) *
      ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i), ρ.etaEpsT4 ε (v i - v (κ i))))

theorem raw_eq (ρ : SmoothCutoff) (ε : ℝ) (Γ : Block (n + 1))
    (h : T4 → ℝ) (g : ↥Γ.greenEdges → T4 → ℝ) (x : T4) :
    realContract ρ ε Γ h g x =
      ∫ v, raw ρ ε (Nat.succ_pos n) (Γ.internal 0) h (fun i => g (pathIndex Γ i)) x v
        ∂pointsMeasure (Fin (n + 1)) := by
  let e : Fin (n + 1) ≃ Slot (singleOrder (n + 1)) :=
    Equiv.ofBijective pos ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, pos_surjective⟩
  have he := (measurePreserving_piCongrLeft
    (fun _ : Slot (singleOrder (n + 1)) => paperMeasure) e).symm
  refine Eq.trans ?_ (he.integral_comp' (raw ρ ε (Nat.succ_pos n) (Γ.internal 0) h
    (fun i => g (pathIndex Γ i)) x))
  apply integral_congr_ae
  filter_upwards with w
  have hc : (∏ s ∈ Γ.etaReps, ρ.etaEpsT4 ε (w s - w (Γ.partner s))) =
      ∏ i ∈ (Γ.internal 0).pairSupport.filter (fun i => i < Γ.internal 0 i),
        ρ.etaEpsT4 ε (w (pos i) - w (pos (Γ.internal 0 i))) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, ← etaProduct_eq_prod, etaProduct, Fin.prod_univ_one,
      Complex.ofReal_prod]
    have hx : Γ.crossReps = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun s hs => (mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
    rw [hx, prod_empty, mul_one]
    rfl
  have hg : (∏ s : ↥Γ.greenEdges, g s (w s - w (nextSlot s.val))) =
      ∏ i : Fin n, g (pathIndex Γ i) (w (pos i.castSucc) - w (pos i.succ)) := by
    rw [← Equiv.prod_comp (pathIndex Γ)]
    apply prod_congr rfl
    intro i _
    have ht : nextSlot (pathIndex Γ i).val = pos i.succ := by
      change nextSlot (pos i.castSucc) = pos i.succ
      simp [pos, nextSlot, singleOrder]
      rfl
    rw [ht]
    rfl
  rw [realIntegrand, hc, hg]
  rfl

theorem raw_bound (hE : EndpointBound ρ) (hm : 2 ≤ m) (κ : PartialPairing (Fin m))
    (hf : κ.IsFull) (hp : IsPrimitive κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (h : T4 → ℝ) (G : Fin (m - 1) → T4 → ℝ), UnitKernel h → (∀ i, UnitKernel (G i)) →
      ∀ x : T4, x ≠ 0 →
        |∫ v, raw ρ ε (by omega : 1 ≤ m) κ h G x v ∂pointsMeasure (Fin m)| ≤
          C * |Real.log ε| ^ (m / 2) * invSqKer x := by
  have hev := hf.even_card
  rw [Fintype.card_fin] at hev
  obtain ⟨q, he⟩ := hev
  rw [← two_mul] at he
  subst m
  have hq : 1 ≤ q := by omega
  obtain ⟨C, hc, h⟩ := hE hq κ (mem_primitiveFullPairings.mpr ⟨hf, hp⟩)
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with ε hb
  intro h G hh hg x hx
  rw [show 2 * q / 2 = q by omega]
  change |∫ v, flatStep ρ ε hq G κ h x v ∂pointsMeasure (Fin (2 * q))| ≤ _
  by_cases hi : Integrable (flatStep ρ ε hq G κ h x) (pointsMeasure (Fin (2 * q)))
  · obtain ⟨hint, hid⟩ := integrate_flatStep ρ ε hq G κ h x hi
    rw [hid]
    exact hb h G hh hg x hx hint
  rw [integral_undef hi, abs_zero]
  exact mul_nonneg (by positivity) (invSqKer_nonneg _)

theorem primitiveStep_of_endpointBound (hE : EndpointBound ρ) : PrimitiveStep ρ := by
  intro n Γ hp hn
  obtain ⟨C, hc, h⟩ := raw_bound hE hn (Γ.internal 0) (block_full Γ) hp
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with ε hb
  intro h g hh hg x hx
  rw [raw_eq]
  exact hb h _ hh (fun i => hg (pathIndex Γ i)) x hx

theorem physical_of_endpointBound (hE : EndpointBound ρ) : Physical ρ :=
  physical_of_primitiveStep (primitiveStep_of_endpointBound hE)

theorem prop36CorrectedFamily_of_endpointBound (M : NoiseModel) (hE : EndpointBound ρ) :
    Prop36CorrectedFamily M ρ :=
  prop36CorrectedFamily_of_physical M (physical_of_endpointBound hE)

end

end Anderson4D.Prop36.Extract
