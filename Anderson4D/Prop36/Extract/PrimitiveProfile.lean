module

public import Anderson4D.Prop36.Extract.Profile
public import Anderson4D.Prop36.Extract.Collapse
public import Anderson4D.Prop36.Extract.PrimitiveGraph

@[expose] public section

/-!
# Actual extraction and density for a primitive full pairing

The selector has only one possible candidate. It removes the whole
interval in one step, so there is a single terminal difference.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset ChainDiagram

variable {n : ℕ}

theorem primitive_extract {κ : PartialPairing (Fin (n + 1))}
    (hp : IsPrimitive κ) (hf : κ.IsFull) :
    extract κ = [(0, Fin.last n)] := by
  have hr (i j : Fin (n + 1)) : relIcc univ i j = Icc i j := by
    ext k
    simp
  have h : ∃ i j, IsRelFullyPaired κ univ i j := by
    refine ⟨0, Fin.last n, mem_univ _, mem_univ _, Fin.zero_le _, ?_⟩
    rw [hr, Icc_zero_last_eq_univ]
    exact ⟨fun i _ => hf i, fun _ _ => mem_univ _⟩
  obtain ⟨_, _, hij, hfull⟩ := selectRel_isRelFullyPaired κ univ h
  rw [hr] at hfull
  have he := hp _ _ hij hfull
  have hl := (mem_Icc.mp (he.symm ▸ mem_univ 0 :
    (0 : Fin (n + 1)) ∈ Icc (selectRel κ univ h).1 (selectRel κ univ h).2)).1
  have hu := (mem_Icc.mp (he.symm ▸ mem_univ (Fin.last n) :
    Fin.last n ∈ Icc (selectRel κ univ h).1 (selectRel κ univ h).2)).2
  have hs : selectRel κ univ h = (0, Fin.last n) :=
    Prod.ext (le_antisymm hl (Fin.zero_le _)) (le_antisymm (Fin.le_last _) hu)
  rw [extract, extractAux_succ_pos _ h, hr, he, hs, sdiff_self, extractAux_nil_of_no_candidate]
  rintro ⟨i, _, hi, _⟩
  exact notMem_empty _ hi

def path (v : Fin (n + 1) → T4) : ℝ :=
  ∏ i : Fin n, greenFn (v i.castSucc - v i.succ)

theorem green_path (Γ : Block (n + 1)) (w : Slot (singleOrder (n + 1)) → T4) :
    greenProduct Γ w = (path (fun i => w (pos i)) : ℂ) := by
  rw [greenProduct, greenEdges, prod_filter, Fintype.prod_sigma, Fin.prod_univ_one]
  change (∏ i : Fin (n + 1), if i.val + 1 < n + 1 then
    (greenFn (w (pos i) - w (nextSlot (pos i))) : ℂ) else 1) = _
  rw [Fin.prod_univ_castSucc, path, Complex.ofReal_prod]
  have h (i : Fin n) : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  simp only [h, ite_true, Fin.val_last, lt_self_iff_false, ite_false, mul_one]
  apply prod_congr rfl
  intro i _
  have hnext : nextSlot (pos i.castSucc) = pos i.succ := by
    simp [pos, nextSlot, singleOrder]
    rfl
  rw [hnext]

variable (ρ : SmoothCutoff) (ε : ℝ)

private theorem primitive_chain (x y : T4) (v : Fin (n + 1) → T4) :
    (∏ e : Fin (n + 2), if e.val = n + 1 then 1 else
      greenFn (assemble x y v e.castSucc - assemble x y v e.succ)) =
      greenFn (x - v 0) * path v := by
  rw [Fin.prod_univ_castSucc]
  have h (i : Fin (n + 1)) : i.castSucc.val ≠ n + 1 := Nat.ne_of_lt i.isLt
  simp only [Fin.val_last, ite_true, h, ite_false, mul_one]
  rw [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_zero, assemble_zero,
    show (0 : Fin (n + 2)).succ = varIdx (0 : Fin (n + 1)) from Fin.ext rfl,
    assemble_varIdx, path]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show i.succ.castSucc.castSucc = varIdx i.castSucc from Fin.ext rfl,
    show i.succ.castSucc.succ = varIdx i.succ from Fin.ext rfl,
    assemble_varIdx, assemble_varIdx]

theorem primitive_profile (κ : PartialPairing (Fin (n + 1)))
    (hp : IsPrimitive κ) (hf : κ.IsFull) (u : Z4 × Z4) (v : Fin (n + 1) → T4) :
    profile ρ ε κ u v = translatedGreenMode u.1 (v 0) *
      (translatedGreenMode u.2 (v (Fin.last n)) - translatedGreenMode u.2 (v 0)) *
      ((path v * ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
        ρ.etaEpsT4 ε (v i - v (κ i)) : ℝ) : ℂ) := by
  apply profile_difference
  intro x y
  rw [detIntegrand, primitive_extract hp hf]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.mem_singleton, Fin.val_last, assemble_varIdx, primitive_chain, diffFactor]
  rw [show (⟨n + 2, by omega⟩ : Fin (n + 1 + 2)) = Fin.last (n + 1 + 1) from Fin.ext rfl,
    assemble_last, green_symm y, green_symm y]
  ring

theorem primitive_density (Γ : Block (n + 1)) (hp : IsPrimitive (Γ.internal 0))
    (u : Fin 1 → Z4 × Z4) (w : Slot (singleOrder (n + 1)) → T4) :
    density ρ ε u Γ w = translatedGreenMode (u 0).1 (w (pos 0)) *
      (translatedGreenMode (u 0).2 (w (pos (Fin.last n))) -
        translatedGreenMode (u 0).2 (w (pos 0))) * (greenProduct Γ w * etaProduct ρ ε Γ w) := by
  rw [density, Fin.prod_univ_one, primitive_profile _ _ _ hp (block_full Γ), green_path,
    etaProduct, Fin.prod_univ_one, Complex.ofReal_mul, Complex.ofReal_prod]
  simp only [pos, mul_assoc]

end

end Anderson4D.Prop36.Extract
