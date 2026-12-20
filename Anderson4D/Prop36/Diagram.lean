module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Chain diagrams (blueprint layer D, node D1/D2/D5 definitions)

A diagram on `r` chains of lengths `m : Fin r → ℕ` is a perfect matching of
the *slots* `Σ j, Fin (m j)`.  Within a chain, consecutive slots are joined
by a Green edge.  The matched pairs are the *effective vertices*.

These are the shared public definitions for the corrected Proposition 3.6.

* `ChainDiagram m` — perfect matchings of the slots;
* `ChainDiagram.IsClosedInterval`, `ChainDiagram.Admissible` — no chain
  contains a fully self-paired run of consecutive slots (this includes a
  whole chain);
* `ChainDiagram.vertex` — the effective vertex (matched pair) of a slot,
  represented by the smaller slot of the pair;
* `ChainDiagram.edgesBetween` — number of Green edges between two sets of
  effective vertices;
* `ChainDiagram.bubbleHistories` — `h(Γ)`, the number of *ranked double-edge
  merge histories*: sequences of `|V| - 1` merges of the current blocks of a
  partition of the vertex set, starting from singletons, such that every
  merge joins two blocks connected by exactly two Green edges.

Everything here is purely combinatorial and depends only on Mathlib.
-/

namespace Anderson4D

namespace Prop36

/-- Slots of an `r`-chain diagram with chain lengths `m`. -/
abbrev Slot {r : ℕ} (m : Fin r → ℕ) := Σ j : Fin r, Fin (m j)

/-- A diagram on chains of lengths `m`: a perfect matching of the slots,
as a fixed-point-free involution. -/
@[ext]
structure ChainDiagram {r : ℕ} (m : Fin r → ℕ) where
  /-- The partner of a slot. -/
  partner : Slot m → Slot m
  partner_partner : ∀ s, partner (partner s) = s
  partner_ne : ∀ s, partner s ≠ s

namespace ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ}

instance : DecidableEq (ChainDiagram m) := fun Γ Δ =>
  decidable_of_iff (Γ.partner = Δ.partner)
    ⟨fun h => ChainDiagram.ext h, fun h => h ▸ rfl⟩

/-- Diagrams are the fixed-point-free involutions of the slots. -/
def equivInvolution :
    ChainDiagram m ≃
      {f : Slot m → Slot m // (∀ s, f (f s) = s) ∧ ∀ s, f s ≠ s} where
  toFun Γ := ⟨Γ.partner, Γ.partner_partner, Γ.partner_ne⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (ChainDiagram m) :=
  Fintype.ofEquiv _ equivInvolution.symm

/-- A run `[a, b]` of consecutive slots of chain `j` is *closed* if every
slot of the run is matched inside the run. -/
def IsClosedInterval (Γ : ChainDiagram m) (j : Fin r) (a b : Fin (m j)) : Prop :=
  a ≤ b ∧ ∀ i : Fin (m j), a ≤ i → i ≤ b →
    ∃ i' : Fin (m j), Γ.partner ⟨j, i⟩ = ⟨j, i'⟩ ∧ a ≤ i' ∧ i' ≤ b

/-- A diagram is *admissible* if no chain contains a closed run (in
particular, no chain is matched entirely inside itself).  For the moment
expansion these are exactly the diagrams without renormalised
(extracted) insertions. -/
def Admissible (Γ : ChainDiagram m) : Prop :=
  ∀ j : Fin r, ∀ a b : Fin (m j), ¬ Γ.IsClosedInterval j a b

instance (Γ : ChainDiagram m) (j : Fin r) (a b : Fin (m j)) :
    Decidable (Γ.IsClosedInterval j a b) := by
  unfold IsClosedInterval; infer_instance

instance (Γ : ChainDiagram m) : Decidable Γ.Admissible := by
  unfold Admissible; infer_instance

/-- A linear order on slots (lexicographic: chain, then position), used to
choose a canonical representative of each matched pair. -/
def slotKey (s : Slot m) : Lex (ℕ × ℕ) := toLex (s.1.val, s.2.val)

/-- The effective vertex of a slot: the slot of its matched pair with the
smaller key. -/
def vertex (Γ : ChainDiagram m) (s : Slot m) : Slot m :=
  if slotKey s ≤ slotKey (Γ.partner s) then s else Γ.partner s

/-- The set of effective vertices (one representative slot per pair). -/
def vertices (Γ : ChainDiagram m) : Finset (Slot m) :=
  Finset.univ.image Γ.vertex

/-- The Green edges of the diagram, as pairs of consecutive slots
`(⟨j, i⟩, ⟨j, i+1⟩)`, indexed by `⟨j, i⟩` with `i + 1 < m j`. -/
def greenEdges (_Γ : ChainDiagram m) : Finset (Slot m) :=
  Finset.univ.filter fun s => s.2.val + 1 < m s.1

/-- The successor slot of `s` in its chain (junk `s` at the end). -/
def nextSlot (s : Slot m) : Slot m :=
  if h : s.2.val + 1 < m s.1 then ⟨s.1, ⟨s.2.val + 1, h⟩⟩ else s

/-- Number of Green edges with one endpoint vertex in `A` and the other in
`B` (vertex sets given by representative slots). -/
def edgesBetween (Γ : ChainDiagram m) (A B : Finset (Slot m)) : ℕ :=
  (Γ.greenEdges.filter fun s =>
      (Γ.vertex s ∈ A ∧ Γ.vertex (nextSlot s) ∈ B) ∨
        (Γ.vertex s ∈ B ∧ Γ.vertex (nextSlot s) ∈ A)).card

theorem edgesBetween_comm (Γ : ChainDiagram m) (A B : Finset (Slot m)) :
    Γ.edgesBetween A B = Γ.edgesBetween B A := by
  unfold edgesBetween
  congr 1
  exact Finset.filter_congr fun _ _ => or_comm

/-- Merge two blocks `A`, `B` of a partition `P` (given as a finset of
blocks). -/
def mergeBlocks (P : Finset (Finset (Slot m))) (A B : Finset (Slot m)) :
    Finset (Finset (Slot m)) :=
  insert (A ∪ B) ((P.erase A).erase B)

theorem mergeBlocks_comm (P : Finset (Finset (Slot m))) (A B : Finset (Slot m)) :
    mergeBlocks P A B = mergeBlocks P B A := by
  unfold mergeBlocks
  rw [Finset.union_comm, Finset.erase_right_comm]

/-- The discrete partition of the effective vertices into singletons. -/
def singletonPartition (Γ : ChainDiagram m) : Finset (Finset (Slot m)) :=
  Γ.vertices.image fun v => {v}

/-- Number of ranked double-edge merge histories of length `k` starting at
the partition `P`: sequences of `k` merges, each merging two distinct blocks
joined by exactly two Green edges (unordered pair of blocks per step). -/
def histories (Γ : ChainDiagram m) :
    ℕ → Finset (Finset (Slot m)) → ℕ
  | 0, _ => 1
  | k + 1, P =>
      ∑ z ∈ P.sym2.filter (fun z => ¬ z.IsDiag),
        Sym2.lift
          ⟨fun A B => if Γ.edgesBetween A B = 2 then
              Γ.histories k (mergeBlocks P A B) else 0,
           fun A B => by dsimp only; rw [edgesBetween_comm, mergeBlocks_comm]⟩ z

/-- **`h(Γ)`**: the number of ranked double-edge merge histories that merge
all effective vertices into one block (`|V| - 1` merges).  For a single
vertex this is the empty history, `h = 1`. -/
def bubbleHistories (Γ : ChainDiagram m) : ℕ :=
  Γ.histories (Γ.vertices.card - 1) Γ.singletonPartition

end ChainDiagram

/-- Chain lengths of a two-chain diagram. -/
def twoChains (m₁ m₂ : ℕ) : Fin 2 → ℕ := ![m₁, m₂]

/-- `H(m₁, m₂) = Σ_{Γ admissible on (m₁,m₂)} h(Γ)`. -/
def twoChainHistorySum (m₁ m₂ : ℕ) : ℕ :=
  ∑ Γ : ChainDiagram (twoChains m₁ m₂),
    if Γ.Admissible then Γ.bubbleHistories else 0

end Prop36

end Anderson4D
