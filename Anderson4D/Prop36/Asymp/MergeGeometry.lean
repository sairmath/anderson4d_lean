module

public import Anderson4D.Prop36.Asymp.ModelMass
public import Anderson4D.Prop36.Asymp.BubbleShell

@[expose] public section

/-!
# Geometry of separated anchor displacements

A bound on the current block diameters controls the relative error in every
crossing edge. The next diameter bound is twice the current anchor radius.
Induction from the coarsest partition back to the singletons then enforces
the strict comparisons defining a history region.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {P : Finset (Finset (Slot m))} {A B : Finset (Slot m)} {w : Slot m → T4}
  {R δ : ℝ} {s : ℕ}

def SmallBlocks (Γ : ChainDiagram m) (P : Finset (Finset (Slot m))) (w : Slot m → T4)
    (R : ℝ) : Prop :=
  ∀ C ∈ P, ∀ x y, Γ.vertex x ∈ C → Γ.vertex y ∈ C → dist (w x) (w y) ≤ R

structure Spaced (δ R : ℝ) (v : Fin s → T4) : Prop where
  pos : ∀ i, 0 < radius (v i)
  small : ∀ i, radius (v i) ≤ δ
  diam : ∀ i, 4 * R ≤ δ * radius (v i)
  gap : ∀ i j, i < j → 8 * radius (v i) ≤ δ * radius (v j)

lemma Spaced.tail {v : Fin (s + 1) → T4} (h : Spaced δ R v) :
    Spaced δ (2 * radius (v 0)) (fun i : Fin s => v i.succ) where
  pos i := h.pos _
  small i := h.small _
  diam i := by linarith [h.gap 0 i.succ (Fin.succ_pos i)]
  gap i j hij := h.gap _ _ (Fin.succ_lt_succ_iff.mpr hij)

lemma SmallBlocks.cross (h : SmallBlocks Γ P w R) (ha : A ∈ P) (hb : B ∈ P)
    {a b x y : Slot m} (ha' : Γ.vertex a ∈ A) (hb' : Γ.vertex b ∈ B)
    (hx : Γ.vertex x ∈ A) (hy : Γ.vertex y ∈ B) :
    |radius (w a - w b) - radius (w x - w y)| ≤ 4 * R := by
  have h1 := h A ha a x ha' hx
  have h2 := h B hb b y hb' hy
  rw [dist_eq_norm] at h1 h2
  refine (abs_radius_sub_le _ _).trans ((radius_le_two_norm _).trans ?_)
  rw [sub_sub_sub_comm]
  linarith [norm_sub_le (w a - w x) (w b - w y)]

lemma SmallBlocks.between (h : SmallBlocks Γ P w R) (ha : A ∈ P) (hb : B ∈ P)
    {a b x y : Slot m} (ha' : Γ.vertex a ∈ A) (hb' : Γ.vertex b ∈ B)
    (hxy : Γ.vertex x ∈ A ∧ Γ.vertex y ∈ B ∨ Γ.vertex x ∈ B ∧ Γ.vertex y ∈ A) :
    |radius (w a - w b) - radius (w x - w y)| ≤ 4 * R := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h.cross ha hb ha' hb' hx hy
  · have he : radius (w x - w y) = radius (w y - w x) := by
      rw [← neg_sub (w y), radius, torusDistSq_neg, radius]
    rw [he]
    exact h.cross ha hb ha' hb' hy hx

lemma SmallBlocks.merge (h : SmallBlocks Γ P w R) (ha : A ∈ P) (hb : B ∈ P)
    {a b : Slot m} (ha' : Γ.vertex a ∈ A) (hb' : Γ.vertex b ∈ B)
    (hr : 4 * R ≤ radius (w a - w b)) :
    SmallBlocks Γ (mergeBlocks P A B) w (2 * radius (w a - w b)) := by
  have same {C} (hc : C ∈ P) {x y} (hx : Γ.vertex x ∈ C) (hy : Γ.vertex y ∈ C) :
      dist (w x) (w y) ≤ 2 * radius (w a - w b) := by
    linarith [h C hc x y hx hy, radius_nonneg (w a - w b)]
  have cross {x y} (hx : Γ.vertex x ∈ A) (hy : Γ.vertex y ∈ B) :
      dist (w x) (w y) ≤ 2 * radius (w a - w b) := by
    rw [dist_eq_norm]
    exact (norm_le_radius _).trans (by linarith [(abs_le.mp (h.cross ha hb ha' hb' hx hy)).1])
  intro C hc x y hx hy
  rcases mem_mergeBlocks_iff.mp hc with rfl | hc
  · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact same ha hx hy
    · exact cross hx hy
    · rw [dist_comm]; exact cross hy hx
    · exact same hb hx hy
  · exact same hc.2.2 hx hy

variable [Nonempty (Slot m)] {l : List (BlockMerge m)}

theorem history_of_spaced (h : VertexBlocks Γ P) (hc : P.card = s + 1)
    (hl : l ∈ mergeLists Γ s P) (hδ : δ ≤ 1 / 8) (hd : SmallBlocks Γ P w R)
    (hs : Spaced δ R (mergeVec s l w)) :
    w ∈ historyRegion Γ P l ∧
      ∀ x y t, Links Γ P t x y → R < ‖w x - w y‖ := by
  induction s generalizing l P R with
  | zero =>
    rw [mergeLists, mem_singleton] at hl
    subst l
    refine ⟨Set.mem_univ _, fun x y t ht => ?_⟩
    obtain ⟨A, ha, B, hb, hn, _⟩ := ht
    obtain ⟨C, rfl⟩ := card_eq_one.mp hc
    exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  | succ s ih =>
    cases l with
    | nil => have := mergeLists_length Γ hl; simp at this
    | cons z l =>
      obtain ⟨hz, hl⟩ := (mem_mergeLists_cons Γ).mp hl
      obtain ⟨A, ha, B, hb, hn, he, _, ha', hb'⟩ := ends_spec h hz
      let a := (mergeEnds z).1
      let b := (mergeEnds z).2
      have hx : Γ.vertex a ∈ A := by rw [vertex_fixed (h.sub _ ha ha')]; exact ha'
      have hy : Γ.vertex b ∈ B := by rw [vertex_fixed (h.sub _ hb hb')]; exact hb'
      have hr : 0 < radius (w a - w b) := hs.pos 0
      have hR : 4 * R ≤ radius (w a - w b) / 8 := by
        have h0 : 4 * R ≤ δ * radius (w a - w b) := hs.diam 0
        nlinarith
      rw [← he, afterMerge, Sym2.lift_mk] at hl
      obtain ⟨hrg, hsep⟩ := ih (h.merge ha hb) (by have := h.card_merge ha hb hn; omega)
        hl (hd.merge ha hb hx hy (by linarith)) hs.tail
      have other {u v t} (ht : Links Γ P t u v) (hne : t ≠ z) :
          2 * radius (w a - w b) < ‖w u - w v‖ := by
        obtain ⟨j, hj⟩ := h.link_survives ha hb ht (he.symm ▸ hne)
        exact hsep u v j hj
      rw [historyRegion]
      refine ⟨⟨⟨a, b, ⟨A, ha, B, hb, hn, hx, hy, he⟩, ?_⟩, ?_⟩, ?_⟩
      · rintro u v ⟨t, hne, ht⟩
        linarith [other ht hne, norm_le_radius (w a - w b)]
      · rw [← he, afterMerge, Sym2.lift_mk]
        exact hrg
      · intro u v t ht
        by_cases hne : t = z
        · obtain ⟨C, _, D, _, _, hu, hv, het⟩ := ht
          have huv : Γ.vertex u ∈ A ∧ Γ.vertex v ∈ B ∨ Γ.vertex u ∈ B ∧ Γ.vertex v ∈ A := by
            rcases Sym2.eq_iff.mp (het.trans (hne.trans he.symm)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hu, hv⟩
            · exact Or.inr ⟨hu, hv⟩
          linarith [(abs_le.mp (hd.between ha hb hx hy huv)).2, radius_le_two_norm (w u - w v)]
        · linarith [other ht hne]

end Anderson4D.Prop36
