module

public import Anderson4D.Prop36.HistoryWords

@[expose] public section

/-!
# Finite index set of ranked double-edge merges

Each step records two unordered blocks of representative slots. The same
merge can be realized by many choices of slot endpoints in a linkage chain.
Recording only the blocks gives the multiplicity in the coefficient table.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m)

abbrev BlockMerge (m : Fin r → ℕ) := Sym2 (Finset (Slot m))

def mergeMultiplicity : BlockMerge m → ℕ :=
  Sym2.lift ⟨Γ.edgesBetween, Γ.edgesBetween_comm⟩

def afterMerge (P : Finset (Finset (Slot m))) : BlockMerge m → Finset (Finset (Slot m)) :=
  Sym2.lift ⟨mergeBlocks P, mergeBlocks_comm P⟩

def doubleMerges (P : Finset (Finset (Slot m))) : Finset (BlockMerge m) :=
  (P.sym2.filter (fun z => ¬ z.IsDiag)).filter (fun z => mergeMultiplicity Γ z = 2)

lemma mem_doubleMerges {P : Finset (Finset (Slot m))} {A B : Finset (Slot m)} :
    s(A, B) ∈ doubleMerges Γ P ↔
      ((A ∈ P ∧ B ∈ P) ∧ A ≠ B) ∧ Γ.edgesBetween A B = 2 := by
  rw [doubleMerges, mem_filter, mem_filter, mem_sym2_iff, mergeMultiplicity, Sym2.lift_mk]
  simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff, forall_eq_or_imp, forall_eq]

/-- The admissible continuations from a specified partition. -/
def mergeLists : ℕ → Finset (Finset (Slot m)) → Finset (List (BlockMerge m))
  | 0, _ => {[]}
  | k + 1, P => (doubleMerges Γ P).biUnion fun z =>
      (mergeLists k (afterMerge P z)).image (List.cons z)

lemma mem_mergeLists_cons {P : Finset (Finset (Slot m))} {k : ℕ}
    {z : BlockMerge m} {l : List (BlockMerge m)} :
    z :: l ∈ mergeLists Γ (k + 1) P ↔ z ∈ doubleMerges Γ P ∧
      l ∈ mergeLists Γ k (afterMerge P z) := by
  rw [mergeLists, mem_biUnion]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨l', hl', he⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact ⟨ht, hl'⟩
  · rintro ⟨hz, hl⟩
    exact ⟨z, hz, mem_image_of_mem _ hl⟩

theorem mergeLists_length {k : ℕ} {P : Finset (Finset (Slot m))} {l : List (BlockMerge m)}
    (hl : l ∈ mergeLists Γ k P) : l.length = k := by
  induction k generalizing l P with
  | zero => rw [mergeLists, mem_singleton] at hl; rw [hl, List.length_nil]
  | succ k ih =>
    rw [mergeLists, mem_biUnion] at hl
    obtain ⟨z, _, hz⟩ := hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    rw [List.length_cons, ih ht]

theorem card_mergeLists (k : ℕ) (P : Finset (Finset (Slot m))) :
    (mergeLists Γ k P).card = Γ.histories k P := by
  induction k generalizing P with
  | zero => rw [mergeLists, card_singleton, histories]
  | succ k ih =>
    rw [mergeLists, card_biUnion, histories]
    · have hc (z : BlockMerge m) (s : Finset (List (BlockMerge m))) :
          (s.image (List.cons z)).card = s.card :=
        card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      simp_rw [hc, ih]
      rw [doubleMerges, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      induction z using Sym2.ind with
      | _ A B => rfl
    · intro z _ t _ hzt
      refine disjoint_left.mpr fun l hz ht => ?_
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      obtain ⟨y, _, he⟩ := mem_image.mp ht
      exact hzt (List.cons.inj he).1.symm

/-- All complete ranked histories of the diagram. -/
def rankedMerges := mergeLists Γ (Γ.vertices.card - 1) Γ.singletonPartition

theorem card_rankedMerges : (rankedMerges Γ).card = Γ.bubbleHistories :=
  card_mergeLists Γ _ _

end Anderson4D.Prop36
