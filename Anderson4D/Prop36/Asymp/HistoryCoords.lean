module

public import Anderson4D.Prop36.Asymp.MergeBlocks
public import Anderson4D.Prop36.Asymp.ShellSeparation

@[expose] public section

/-!
# Haar coordinates for a ranked history

Choose a representative in each nonempty block, and orient each merge once.
Record the displacement between its two representatives. Translating one
child block fixes the next displacement while preserving every difference
within earlier blocks. This proves surjectivity, enough for Haar transport.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram Finset

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {P : Finset (Finset (Slot m))} {A B : Finset (Slot m)} {s : ℕ}

lemma orient_exists (z : BlockMerge m) :
    ∃ t : Finset (Slot m) × Finset (Slot m), s(t.1, t.2) = z := by
  induction z using Sym2.ind with
  | _ A B => exact ⟨(A, B), rfl⟩

def orientMerge (z : BlockMerge m) := Classical.choose (orient_exists z)

lemma orientMerge_spec (z : BlockMerge m) :
    s((orientMerge z).1, (orientMerge z).2) = z := Classical.choose_spec (orient_exists z)

variable [Nonempty (Slot m)]

def blockAnchor (A : Finset (Slot m)) :=
  if h : A.Nonempty then Classical.choose h else Classical.arbitrary (Slot m)

lemma blockAnchor_mem (h : A.Nonempty) : blockAnchor A ∈ A := by
  rw [blockAnchor, dite_eq_left h]
  exact Classical.choose_spec h

def mergeEnds (z : BlockMerge m) :=
  (blockAnchor (orientMerge z).1, blockAnchor (orientMerge z).2)

lemma ends_spec {z : BlockMerge m} (h : VertexBlocks Γ P) (hz : z ∈ doubleMerges Γ P) :
    ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ s(A, B) = z ∧ Γ.edgesBetween A B = 2 ∧
      (mergeEnds z).1 ∈ A ∧ (mergeEnds z).2 ∈ B := by
  have he := orientMerge_spec z
  obtain ⟨⟨⟨ha, hb⟩, hn⟩, hd⟩ := (mem_doubleMerges Γ).mp (he.symm ▸ hz)
  exact ⟨_, ha, _, hb, hn, he, hd, blockAnchor_mem (h.ne _ ha), blockAnchor_mem (h.ne _ hb)⟩

def mergePoint : List (BlockMerge m) → ℕ → Slot m × Slot m
  | [], _ => Classical.arbitrary _
  | z :: _, 0 => mergeEnds z
  | _ :: l, i + 1 => mergePoint l i

def mergeVec (s : ℕ) (l : List (BlockMerge m)) (w : Slot m → T4) (i : Fin s) : T4 :=
  w (mergePoint l i).1 - w (mergePoint l i).2

lemma mergeVec_zero (z : BlockMerge m) (l : List (BlockMerge m)) (w : Slot m → T4) :
    mergeVec (s + 1) (z :: l) w 0 = w (mergeEnds z).1 - w (mergeEnds z).2 := rfl

lemma mergeVec_succ (z : BlockMerge m) (l : List (BlockMerge m))
    (w : Slot m → T4) (i : Fin s) :
    mergeVec (s + 1) (z :: l) w i.succ = mergeVec s l w i := rfl

lemma continuous_mergeVec (s : ℕ) (l : List (BlockMerge m)) :
    Continuous (mergeVec s l) := by unfold mergeVec; fun_prop

/-- Prescribe all remaining merge displacements and the root while keeping
the initial differences within each block. -/
theorem realize_mergeVec {l : List (BlockMerge m)} (h : VertexBlocks Γ P)
    (hl : l ∈ mergeLists Γ s P) (w : Slot m → T4) (d : Fin s → T4)
    (a : Slot m) (t : T4) :
    ∃ v : Slot m → T4, mergeVec s l v = d ∧ v a = t ∧
      ∀ C ∈ P, ∀ x y, Γ.vertex x ∈ C → Γ.vertex y ∈ C → v x - v y = w x - w y := by
  induction s generalizing l P w with
  | zero =>
    refine ⟨fun x => w x + (t - w a), Subsingleton.elim _ _, by simp, ?_⟩
    intro C _ x y _ _
    exact add_sub_add_right_eq_sub _ _ _
  | succ k ih =>
    cases l with
    | nil => have := mergeLists_length Γ hl; simp at this
    | cons z l =>
      obtain ⟨hz, hl⟩ := (mem_mergeLists_cons Γ).mp hl
      obtain ⟨A, ha, B, hb, hn, he, _, hx, hy⟩ := ends_spec h hz
      let x := (mergeEnds z).1
      let y := (mergeEnds z).2
      have hX : Γ.vertex x ∈ A := by rw [vertex_fixed (h.sub _ ha hx)]; exact hx
      have hY : Γ.vertex y ∈ B := by rw [vertex_fixed (h.sub _ hb hy)]; exact hy
      have hY' : Γ.vertex y ∉ A := fun hy' => hn (h.unique ha hb hy' hY)
      let u := fun b => if Γ.vertex b ∈ A then w b + (d 0 - (w x - w y)) else w b
      rw [← he, afterMerge, Sym2.lift_mk] at hl
      obtain ⟨v, hv, ht, hm⟩ := ih (h.merge ha hb) hl u (fun i => d i.succ)
      refine ⟨v, ?_, ht, ?_⟩
      · funext i
        cases i using Fin.cases with
        | zero =>
          change v x - v y = d 0
          rw [hm _ (mem_insert_self _ _) x y (mem_union_left _ hX) (mem_union_right _ hY)]
          simp only [u, ite_eq_left hX, ite_eq_right hY']
          abel
        | succ i => exact congrFun hv i
      · intro C hc b c h1 h2
        obtain ⟨D, hd, hs⟩ := block_expands hc A B
        rw [hm D hd b c (hs h1) (hs h2)]
        by_cases he' : C = A
        · subst C
          simp only [u, ite_eq_left h1, ite_eq_left h2, add_sub_add_right_eq_sub]
        · have h1' : Γ.vertex b ∉ A := fun hb => he' (h.unique hc ha h1 hb)
          have h2' : Γ.vertex c ∉ A := fun hc' => he' (h.unique hc ha h2 hc')
          simp only [u, ite_eq_right h1', ite_eq_right h2']

abbrev HistorySpace (Γ : ChainDiagram m) (s : ℕ) :=
  (Fin s → T4) × (↥Γ.vertices → T4) × T4

def historyCoords (Γ : ChainDiagram m) (s : ℕ) (l : List (BlockMerge m)) (a : Slot m) :
    (Slot m → T4) →+ HistorySpace Γ s where
  toFun w := (mergeVec s l w, (fun x : ↥Γ.vertices => w x - w (Γ.partner x)), w a)
  map_zero' := by simp [mergeVec, funext_iff]
  map_add' := by
    intro x y
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    all_goals simp only [mergeVec, Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel

lemma continuous_historyCoords (Γ : ChainDiagram m) (s : ℕ) (l : List (BlockMerge m))
    (a : Slot m) : Continuous (historyCoords Γ s l a) := by
  simp only [historyCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact (continuous_mergeVec s l).prodMk (Continuous.prodMk (by fun_prop) (continuous_apply a))

theorem surjective_historyCoords {l : List (BlockMerge m)} (hl : l ∈ rankedMerges Γ)
    (a : Slot m) : Function.Surjective (historyCoords Γ (Γ.vertices.card - 1) l a) := by
  rintro ⟨d, u, t⟩
  let w := fun x : Slot m => if h : x ∈ Γ.vertices then u ⟨x, h⟩ else 0
  obtain ⟨v, hv, ht, hm⟩ := realize_mergeVec (singleton_blocks Γ) hl w d a t
  refine ⟨v, Prod.ext hv (Prod.ext (funext fun x => ?_) ht)⟩
  change v x - v (Γ.partner x) = u x
  obtain ⟨h1, h2⟩ := partner_vertex x.property
  rw [hm _ (mem_image_of_mem _ x.property) _ _ (mem_singleton.mpr (vertex_fixed x.property))
    (mem_singleton.mpr h1)]
  simp only [w, dite_eq_left x.property, dite_eq_right h2, sub_zero]

abbrev offsetMeasure (Γ : ChainDiagram m) := Measure.pi fun _ : ↥Γ.vertices => paperMeasure

abbrev historyMeasure (Γ : ChainDiagram m) (s : ℕ) :=
  (displacementMeasure s).prod ((offsetMeasure Γ).prod paperMeasure)

theorem measurePreserving_historyCoords {l : List (BlockMerge m)} (hl : l ∈ rankedMerges Γ)
    (a : Slot m) : MeasurePreserving (historyCoords Γ (Γ.vertices.card - 1) l a) volume
      (historyMeasure Γ (Γ.vertices.card - 1)) := by
  let _ : BorelSpace T4 := Pi.borelSpace
  let _ : paperMeasure.IsAddHaarMeasure := by rw [paperMeasure_eq_volume, volume_pi]; infer_instance
  let _ : MeasurableAdd T4 := inferInstance
  let _ : (offsetMeasure Γ).IsAddHaarMeasure := by unfold offsetMeasure; infer_instance
  let _ : ((offsetMeasure Γ).prod paperMeasure).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : (displacementMeasure (Γ.vertices.card - 1)).IsAddHaarMeasure :=
    by unfold displacementMeasure; infer_instance
  let _ : (historyMeasure Γ (Γ.vertices.card - 1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [volume_pi, ← paperMeasure_eq_volume]
  have hsrc : (Measure.pi fun _ : Slot m => paperMeasure).IsAddHaarMeasure := by infer_instance
  apply AddMonoidHom.measurePreserving (continuous_historyCoords _ _ _ _)
    (surjective_historyCoords hl a)
  have hu {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [SFinite ν] :
      μ.prod ν Set.univ = μ Set.univ * ν Set.univ := by rw [← Set.univ_prod_univ, Measure.prod_prod]
  have := twice_card_vertices Γ
  have := Fintype.card_pos (α := Slot m)
  simp only [historyMeasure, hu, displacementMeasure, offsetMeasure, Measure.pi_univ, prod_const,
    card_univ, Fintype.card_fin, Fintype.card_coe, ← pow_succ, ← pow_add]
  congr 1
  omega

end

end Anderson4D.Prop36
