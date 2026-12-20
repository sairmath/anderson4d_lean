module

public import Anderson4D.Prop36.Asymp.MergeGeometry
public import Anderson4D.Prop36.Asymp.GreenComparison

@[expose] public section

/-!
# Product of Green kernels along a ranked history

At each step remove precisely the two crossing edges from the remaining
edge set. Future crossing edges survive this removal since the two blocks
now belong to one block. At full rank the count leaves no unused edge.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {P : Finset (Finset (Slot m))} {A B : Finset (Slot m)} {w : Slot m → T4}
  {R δ τ : ℝ} {s : ℕ}

def crossing (Γ : ChainDiagram m) (A B : Finset (Slot m)) : Finset (Slot m) :=
  Γ.greenEdges.filter fun x =>
    Γ.vertex x ∈ A ∧ Γ.vertex (nextSlot x) ∈ B ∨ Γ.vertex x ∈ B ∧ Γ.vertex (nextSlot x) ∈ A

def Remaining (Γ : ChainDiagram m) (P : Finset (Finset (Slot m))) (E : Finset (Slot m)) :=
  ∀ x ∈ Γ.greenEdges, ∀ t, Links Γ P t x (nextSlot x) → x ∈ E

lemma Remaining.sub {E : Finset (Slot m)} (h : Remaining Γ P E)
    (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B) : crossing Γ A B ⊆ E := by
  intro x hx
  obtain ⟨hg, hx⟩ := mem_filter.mp hx
  rcases hx with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact h x hg _ ⟨A, ha, B, hb, hn, hu, hv, rfl⟩
  · exact h x hg _ ⟨B, hb, A, ha, hn.symm, hu, hv, rfl⟩

lemma Remaining.merge {E : Finset (Slot m)} (h : Remaining Γ P E)
    (hp : VertexBlocks Γ P) (ha : A ∈ P) (hb : B ∈ P) :
    Remaining Γ (mergeBlocks P A B) (E \ crossing Γ A B) := by
  intro x hx t ht
  obtain ⟨z, hz⟩ := hp.link_before ha hb ht
  refine mem_sdiff.mpr ⟨h x hx z hz, fun hc => ?_⟩
  obtain ⟨C, hc', D, hd, hn, hu, hv, _⟩ := ht
  have hU : A ∪ B ∈ mergeBlocks P A B := mem_insert_self _ _
  have hp' := hp.merge ha hb
  apply hn
  rcases (mem_filter.mp hc).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (hp'.unique hc' hU hu (mem_union_left _ h1)).trans
      (hp'.unique hU hd (mem_union_right _ h2) hv)
  · exact (hp'.unique hc' hU hu (mem_union_right _ h1)).trans
      (hp'.unique hU hd (mem_union_left _ h2) hv)

def edgeGreen (w : Slot m → T4) (x : Slot m) := greenFn (w x - w (nextSlot x))

lemma squaredPoles_cons (v : Fin (s + 1) → T4) :
    squaredPoles v = pole (v 0) ^ 2 * squaredPoles (fun i : Fin s => v i.succ) :=
  Fin.prod_univ_succ _

def PoleControl (δ τ : ℝ) : Prop :=
  ∀ z u : T4, 0 < radius z → radius z ≤ δ → |radius z - radius u| ≤ δ * radius z →
    (1 - τ) * pole z ≤ greenFn u ∧ greenFn u ≤ (1 + τ) * pole z

private lemma product_compare {ι : Type*} {E : Finset ι} {f : ι → ℝ} {p : ℝ}
    (ht : τ ≤ 1) (hp : 0 ≤ p) (he : E.card = 2)
    (h : ∀ x ∈ E, (1 - τ) * p ≤ f x ∧ f x ≤ (1 + τ) * p) :
    (1 - τ) ^ 2 * p ^ 2 ≤ ∏ x ∈ E, f x ∧ ∏ x ∈ E, f x ≤ (1 + τ) ^ 2 * p ^ 2 := by
  have hn : 0 ≤ (1 - τ) * p := mul_nonneg (sub_nonneg.mpr ht) hp
  have hl := prod_le_prod₀ (s := E) (fun _ _ => hn) (fun x hx => (h x hx).1)
  have hu := prod_le_prod₀ (s := E) (fun x hx => hn.trans (h x hx).1) (fun x hx => (h x hx).2)
  simpa only [prod_const, he, mul_pow] using And.intro hl hu

variable [Nonempty (Slot m)] {l : List (BlockMerge m)}

theorem green_merge_bounds (h : VertexBlocks Γ P) (hl : l ∈ mergeLists Γ s P)
    (hδ : δ ≤ 1 / 8) (ht : τ ≤ 1) (hG : PoleControl δ τ)
    (hd : SmallBlocks Γ P w R) (hs : Spaced δ R (mergeVec s l w))
    {E : Finset (Slot m)} (hE : Remaining Γ P E) (hc : E.card = 2 * s) :
    (1 - τ) ^ (2 * s) * squaredPoles (mergeVec s l w) ≤ ∏ x ∈ E, edgeGreen w x ∧
    ∏ x ∈ E, edgeGreen w x ≤ (1 + τ) ^ (2 * s) * squaredPoles (mergeVec s l w) := by
  induction s generalizing l P R E with
  | zero =>
    rw [Nat.mul_zero, card_eq_zero] at hc
    simp [hc, squaredPoles]
  | succ s ih =>
    cases l with
    | nil => have := mergeLists_length Γ hl; simp at this
    | cons z l =>
      obtain ⟨hz, hl⟩ := (mem_mergeLists_cons Γ).mp hl
      obtain ⟨A, ha, B, hb, hn, he, he2, ha', hb'⟩ := ends_spec h hz
      let a := (mergeEnds z).1
      let b := (mergeEnds z).2
      have hx : Γ.vertex a ∈ A := by rw [vertex_fixed (h.sub _ ha ha')]; exact ha'
      have hy : Γ.vertex b ∈ B := by rw [vertex_fixed (h.sub _ hb hb')]; exact hb'
      let u := w a - w b
      have hr : 0 < radius u := hs.pos 0
      have hd' : 4 * R ≤ δ * radius u := hs.diam 0
      have hcard : (crossing Γ A B).card = 2 := he2
      have hsub := hE.sub ha hb hn
      have hf (x) (hxe : x ∈ crossing Γ A B) :
          (1 - τ) * pole u ≤ edgeGreen w x ∧ edgeGreen w x ≤ (1 + τ) * pole u :=
        hG _ _ hr (hs.small 0) ((hd.between ha hb hx hy (mem_filter.mp hxe).2).trans hd')
      obtain ⟨h1, h2⟩ := product_compare ht (pole_nonneg _) hcard hf
      rw [← he, afterMerge, Sym2.lift_mk] at hl
      have hR : 4 * R ≤ radius u := by nlinarith
      obtain ⟨h3, h4⟩ := ih (h.merge ha hb) hl (hd.merge ha hb hx hy hR) hs.tail
        (hE.merge h ha hb) (by rw [card_sdiff_of_subset hsub, hcard, hc]; omega)
      rw [← prod_sdiff hsub, squaredPoles_cons, Nat.mul_succ, pow_add, pow_add,
        mul_comm (pole _ ^ 2), mul_mul_mul_comm, mul_mul_mul_comm ((1 + τ) ^ (2 * s))]
      exact ⟨mul_le_mul h3 h1 (by positivity) (prod_nonneg fun _ _ => greenFn_nonneg _),
        mul_le_mul h4 h2 (prod_nonneg fun _ _ => greenFn_nonneg _)
          ((prod_nonneg fun _ _ => greenFn_nonneg _).trans h4)⟩

end

end Anderson4D.Prop36
