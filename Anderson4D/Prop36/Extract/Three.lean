module

public import Anderson4D.Prop36.Extract.Mean

@[expose] public section

/-!
# Three slots with one extracted pair

There are two boundary positions for the pair. The third matching of
the four slots of lengths (3,1) is admissible.
-/

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Filter Topology

abbrev S31 := Slot (twoChains 3 1)
abbrev S11 := Slot (twoChains 1 1)

def a : S31 := ⟨0, (0 : Fin 3)⟩
def b : S31 := ⟨0, (1 : Fin 3)⟩
def c : S31 := ⟨0, (2 : Fin 3)⟩
def d : S31 := ⟨1, (0 : Fin 1)⟩
def l : S11 := ⟨0, (0 : Fin 1)⟩
def t : S11 := ⟨1, (0 : Fin 1)⟩

def survivor : ChainDiagram (twoChains 1 1) where
  partner s := if s = l then t else l
  partner_partner := by decide
  partner_ne := by decide

def aab : ChainDiagram (twoChains 3 1) where
  partner s := if s = a then b else if s = b then a else if s = c then d else c
  partner_partner := by decide
  partner_ne := by decide

def baa : ChainDiagram (twoChains 3 1) where
  partner s := if s = b then c else if s = c then b else if s = a then d else a
  partner_partner := by decide
  partner_ne := by decide

def aba : ChainDiagram (twoChains 3 1) where
  partner s := if s = a then c else if s = c then a else if s = b then d else b
  partner_partner := by decide
  partner_ne := by decide

def cutLeft : Fin 2 ⊕ S11 ≃ S31 where
  toFun := Sum.elim (fun i => if i = 0 then a else b) (fun s => if s = l then c else d)
  invFun s := if s = a then .inl 0 else if s = b then .inl 1 else
    if s = c then .inr l else .inr t
  left_inv := by decide
  right_inv := by decide

def cutRight : Fin 2 ⊕ S11 ≃ S31 where
  toFun := Sum.elim (fun i => if i = 0 then b else c) (fun s => if s = l then a else d)
  invFun s := if s = b then .inl 0 else if s = c then .inl 1 else
    if s = a then .inr l else .inr t
  left_inv := by decide
  right_inv := by decide

theorem survivor_admissible : survivor.Admissible := by decide

theorem classify_three_one (Γ : ChainDiagram (twoChains 3 1)) (hn : ¬ Γ.Admissible) :
    Γ = aab ∨ Γ = baa := by
  have hall : ∀ s : S31, s = a ∨ s = b ∨ s = c ∨ s = d := by decide
  have hs {i j : S31} (h : Γ.partner i = j) : Γ.partner j = i :=
    h ▸ Γ.partner_partner i
  have hi : Function.Injective Γ.partner := Function.Involutive.injective Γ.partner_partner
  rcases hall (Γ.partner d) with h|h|h|h
  · have hbc : Γ.partner b = c := by
      rcases hall (Γ.partner b) with g|g|g|g
      · exact absurd (hi (g.trans h.symm)) (by decide)
      · exact (Γ.partner_ne _ g).elim
      · exact g
      · exact absurd ((hs g).symm.trans h) (by decide)
    right
    ext1
    funext s
    rcases hall s with rfl|rfl|rfl|rfl
    · exact hs h
    · exact hbc
    · exact hs hbc
    · exact h
  · have hac : Γ.partner a = c := by
      rcases hall (Γ.partner a) with g|g|g|g
      · exact (Γ.partner_ne _ g).elim
      · exact absurd (hi (g.trans h.symm)) (by decide)
      · exact g
      · exact absurd ((hs g).symm.trans h) (by decide)
    have he : Γ = aba := by
      ext1
      funext s
      rcases hall s with rfl|rfl|rfl|rfl
      · exact hac
      · exact hs h
      · exact hs hac
      · exact h
    exact (hn (he.symm ▸ (by decide : aba.Admissible))).elim
  · have hab : Γ.partner a = b := by
      rcases hall (Γ.partner a) with g|g|g|g
      · exact (Γ.partner_ne _ g).elim
      · exact g
      · exact absurd (hi (g.trans h.symm)) (by decide)
      · exact absurd ((hs g).symm.trans h) (by decide)
    left
    ext1
    funext s
    rcases hall s with rfl|rfl|rfl|rfl
    · exact hab
    · exact hs hab
    · exact hs h
    · exact h
  · exact (Γ.partner_ne _ h).elim

def front : PartialPairing (Fin 3) := ⟨![1, 0, 2], by decide⟩
def back : PartialPairing (Fin 3) := ⟨![0, 2, 1], by decide⟩

theorem internal_eq {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (j : Fin r)
    (κ : PartialPairing (Fin (m j)))
    (h : ∀ i, if κ i = i then (Γ.partner ⟨j, i⟩).1 ≠ j else
      Γ.partner ⟨j, i⟩ = ⟨j, κ i⟩) : Γ.internal j = κ := by
  apply PartialPairing.ext
  intro i
  specialize h i
  split at h
  · rw [‹κ i = i›]
    exact PartialPairing.mem_singles.mp ((Γ.mem_singles_iff ⟨j, i⟩).mpr h)
  · exact Γ.internal_of_partner h

theorem internal_one (κ : PartialPairing (Fin 1)) : κ = PartialPairing.id :=
  PartialPairing.ext fun _ => Subsingleton.elim _ _

variable (ρ : SmoothCutoff) (ε : ℝ)

theorem profile_one (κ : PartialPairing (Fin 1)) (u : Z4 × Z4) (v : Fin 1 → T4) :
    profile ρ ε κ u v =
      translatedGreenMode u.1 (v 0) * translatedGreenMode u.2 (v 0) := by
  rw [internal_one κ, ← mul_one (_ * _), ← Complex.ofReal_one]
  apply profile_green
  intro x y
  rw [detIntegrand, show extract (PartialPairing.id (ι := Fin 1)) = [] by decide,
    Fin.prod_univ_two]
  norm_num [PartialPairing.pairSupport, assemble, Fin.ext_iff, Fin.val_succ]
  rw [green_symm y]
  exact Or.inl rfl

theorem profile_front (u : Z4 × Z4) (v : Fin 3 → T4) :
    profile ρ ε front u v = translatedGreenMode u.1 (v 0) * translatedGreenMode u.2 (v 2) *
      ((pairKernel ρ ε (v 0 - v 1) * (greenFn (v 1 - v 2) - greenFn (v 0 - v 2)) : ℝ) : ℂ) := by
  apply profile_green
  intro x y
  rw [detIntegrand, show extract front = [(0,1)] by decide,
    show front.pairSupport.filter (fun i => i < front i) = {0} by decide,
    Fin.prod_univ_four, Finset.prod_singleton, show front 0 = 1 by decide]
  norm_num [pairKernel, diffFactor, assemble, varIdx, Fin.ext_iff, Fin.val_succ]
  rw [green_symm y]
  ring

theorem profile_back (u : Z4 × Z4) (v : Fin 3 → T4) :
    profile ρ ε back u v = translatedGreenMode u.1 (v 0) *
      (translatedGreenMode u.2 (v 2) - translatedGreenMode u.2 (v 1)) *
      ((greenFn (v 0 - v 1) * pairKernel ρ ε (v 1 - v 2) : ℝ) : ℂ) := by
  apply profile_difference
  intro x y
  rw [detIntegrand, show extract back = [(1,2)] by decide,
    show back.pairSupport.filter (fun i => i < back i) = {1} by decide,
    Fin.prod_univ_four, Finset.prod_singleton, show back 1 = 2 by decide]
  norm_num [pairKernel, diffFactor, assemble, varIdx, Fin.ext_iff, Fin.val_succ]
  rw [green_symm y, green_symm y]
  ring

end

end Anderson4D.Prop36.Extract
