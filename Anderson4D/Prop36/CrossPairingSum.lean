module

public import Anderson4D.Prop36.DiagramEquiv
public import Anderson4D.Probability.PartialPairingWick
public import Anderson4D.ForMathlib.WickRecursion

@[expose] public section

/-!
# Full contractions between different chains

Enumerate the singles in slot order. The pairing recursion with zero
within-chain weights is the explicit partial-pairing expansion evaluated
at the zero field. Singles and within-chain pairs then vanish separately.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.ChainDiagram

noncomputable section

variable {r : ℕ} {m : Fin r → ℕ} (κ : ∀ j, PartialPairing (Fin (m j)))

/-- Singles in one chain, in their original order. -/
def chainList (j : Fin r) : List (Single κ) :=
  List.ofFn fun i : Fin (κ j).singles.card =>
    ⟨⟨j, (κ j).singles.orderEmbOfFin rfl i⟩, (κ j).singles.orderEmbOfFin_mem rfl i⟩

theorem chainList_fst {j : Fin r} {s : Single κ} (hs : s ∈ chainList κ j) : s.val.1 = j := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  rfl

/-- All singles in lexicographic order. -/
def singleList : List (Single κ) := (List.finRange r).flatMap (chainList κ)

private theorem strictMono_singleList :
    StrictMono fun i => slotKey ((singleList κ).get i).val := by
  suffices h : (singleList κ).Pairwise (fun s t => slotKey s.val < slotKey t.val) from
    fun i j hij => List.pairwise_iff_get.mp h i j hij
  rw [singleList, List.pairwise_flatMap]
  constructor
  · intro j _
    rw [chainList, List.pairwise_ofFn]
    intro i k hik
    exact Prod.Lex.toLex_lt_toLex.mpr
      (.inr ⟨rfl, ((κ j).singles.orderEmbOfFin rfl).strictMono hik⟩)
  · rw [← List.ofFn_id, List.pairwise_ofFn]
    intro i j hij s hs t ht
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change s.val.1.val < t.val.1.val
    rw [chainList_fst _ hs, chainList_fst _ ht]
    exact hij

private def singleListEquiv : Fin (singleList κ).length ≃ Single κ :=
  Equiv.ofBijective (singleList κ).get <| by
    constructor
    · intro i j hij
      apply (strictMono_singleList κ).injective
      exact congrArg (fun s : Single κ => slotKey s.val) hij
    · rintro ⟨⟨j, i⟩, hi⟩
      apply List.mem_iff_get.mp
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_ofFn.mpr ?_⟩
      obtain ⟨k, hk⟩ := ((κ j).singles.orderIsoOfFin rfl).surjective ⟨i, hi⟩
      refine ⟨k, Subtype.ext ?_⟩
      exact congrArg (fun u : (κ j).singles => (⟨j, u.val⟩ : Slot m)) hk

private theorem pairing_zero {α : Type*} (C : α → α → ℝ) (xs : List α) :
    explicitPartialPairingWickList (fun a b => -C a b) (fun _ (_ : Unit) => 0) xs () =
      wickPairingList C xs := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [explicitPartialPairingWickList_cons, wickPairingList_cons, zero_mul, zero_sub,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : (xs.eraseIdx j).length < n := by
        have := List.length_eraseIdx_add_one j.isLt
        simp only [List.length_cons] at hlen
        omega
      rw [neg_mul, neg_neg, ih _ hlt _ rfl]

variable {κ}

private theorem bad_weight_zero (C : Single κ → Single κ → ℝ)
    (hC : ∀ s t, s.val.1 = t.val.1 → C s t = 0) (π : PartialPairing (Single κ))
    (hπ : ¬ ∀ s, (π s).val.1 ≠ s.val.1) :
    partialPairingWickWeightBy (fun s t : Single κ => slotKey s.val < slotKey t.val)
      (fun s t => -C s t) (fun _ (_ : Unit) => 0) id π () = 0 := by
  push Not at hπ
  obtain ⟨s, hs⟩ := hπ
  unfold partialPairingWickWeightBy
  by_cases h : π s = s
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (PartialPairing.mem_singles.mpr h) rfl)
  apply mul_eq_zero_of_left
  have hne : slotKey s.val ≠ slotKey (π s).val := by
    intro he
    obtain ⟨i, hi⟩ := (singleListEquiv κ).surjective s
    obtain ⟨j, hj⟩ := (singleListEquiv κ).surjective (π s)
    rw [← hj, ← hi] at he
    have hij := (strictMono_singleList κ).injective he
    exact h (hj.symm.trans (hij ▸ hi))
  rcases hne.lt_or_gt with hlt | hgt
  · apply Finset.prod_eq_zero (i := s)
    · exact Finset.mem_filter.mpr ⟨PartialPairing.mem_pairSupport.mpr h, hlt⟩
    · simp only [id_eq, hC _ _ hs.symm, neg_zero]
  · apply Finset.prod_eq_zero (i := π s)
    · refine Finset.mem_filter.mpr ⟨PartialPairing.mem_pairSupport.mpr ?_, ?_⟩
      · rw [PartialPairing.apply_apply]
        exact Ne.symm h
      · simpa using hgt
    · simp only [id_eq, PartialPairing.apply_apply, hC _ _ hs, neg_zero]

/-- The recursive Wick sum for a covariance vanishing on each chain,
indexed by the matchings used to assemble diagrams. -/
theorem pairingSum_cross (C : Single κ → Single κ → ℝ)
    (hC : ∀ s t, s.val.1 = t.val.1 → C s t = 0) :
    wickPairingList C (singleList κ) =
      ∑ π : CrossMatching κ,
        ∏ s ∈ Finset.univ.filter (fun s : Single κ => slotKey s.val < slotKey (π.val s).val),
          C s (π.val s) := by
  rw [← pairing_zero]
  unfold explicitPartialPairingWickList explicitPartialPairingWick
  refine (explicitPartialPairingWickBy_congr (· < ·)
    (fun s t : Single κ => slotKey s.val < slotKey t.val) (singleListEquiv κ)
    (fun _ _ => (strictMono_singleList κ).lt_iff_lt) (fun s t => -C s t)
    (fun _ (_ : Unit) => 0) id ()).symm.trans ?_
  unfold explicitPartialPairingWickBy
  let good := fun π : PartialPairing (Single κ) => ∀ s, (π s).val.1 ≠ s.val.1
  rw [← Finset.sum_filter_of_ne (p := good) (fun π _ h => by
    by_contra hn
    exact h (bad_weight_zero C hC π hn))]
  rw [Finset.sum_subtype (p := good) (Finset.univ.filter good) (by simp)]
  apply Finset.sum_congr rfl
  intro π _
  have hfull := crossMatching_isFull π
  have hs : π.val.singles = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    hfull i (PartialPairing.mem_singles.mp hi)
  have hp : π.val.pairSupport = Finset.univ := by
    ext i
    simp [hfull i]
  simp only [partialPairingWickWeightBy, PartialPairing.representativesBy, hp,
    hs, Finset.prod_empty, mul_one, id_eq, neg_neg]

end

end Anderson4D.Prop36.ChainDiagram
