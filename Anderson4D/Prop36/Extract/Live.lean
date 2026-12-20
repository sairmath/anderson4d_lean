module

public import Anderson4D.Prop36.Extract.Schedule

@[expose] public section

/-!
# Edges of a chain with gaps

A live edge is indexed by its target. The last target is the external
point y. Removing a whole interval changes the predecessor only at its
successor, provided this successor is still live.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset

variable {m n : ℕ} {A B : Finset (Fin m)} {p : Fin m × Fin m}

def live (A : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (A.image Fin.castSucc)

@[simp] theorem mem_live (i : Fin m) : i.castSucc ∈ live A ↔ i ∈ A := by
  simp [live]

@[simp] theorem last_live : Fin.last m ∈ live A := mem_insert_self _ _

@[simp] theorem live_univ : live (univ : Finset (Fin m)) = univ := by
  apply eq_univ_of_forall
  intro k
  exact Fin.lastCases last_live (fun i => (mem_live i).mpr (mem_univ _)) k

theorem live_split (h : B ⊆ A) :
    live A = B.image Fin.castSucc ∪ live (A \ B) := by
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp
  · simp only [mem_union, mem_live, mem_image, Fin.castSucc_inj, exists_eq_right, mem_sdiff]
    grind

theorem live_disjoint : Disjoint (B.image Fin.castSucc) (live (A \ B)) := by
  rw [disjoint_left]
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  exact fun hn => (mem_sdiff.mp ((mem_live i).mp hn)).2 hi

def leftOf (A : Finset (Fin m)) (k : Fin (m + 1)) :=
  A.filter (fun i => i.val < k.val)

def prev (A : Finset (Fin m)) (x : T4) (v : Fin m → T4) (k : Fin (m + 1)) : T4 :=
  if h : (leftOf A k).Nonempty then v ((leftOf A k).max' h) else x

def target (y : T4) (v : Fin m → T4) : Fin (m + 1) → T4 := Fin.lastCases y v

@[simp] theorem target_cast (y : T4) (v : Fin m → T4) (i : Fin m) :
    target y v i.castSucc = v i := by simp [target]

@[simp] theorem target_last (y : T4) (v : Fin m → T4) :
    target y v (Fin.last m) = y := by simp [target]

variable (x y : T4) (v : Fin m → T4)

theorem prev_of_max {k : Fin (m + 1)} {i : Fin m} (hi : i ∈ A) (hl : i.val < k.val)
    (h : ∀ j ∈ A, j.val < k.val → j ≤ i) : prev A x v k = v i := by
  have hm : i ∈ leftOf A k := mem_filter.mpr ⟨hi, hl⟩
  have hn : (leftOf A k).Nonempty := ⟨i, hm⟩
  rw [prev, dite_eq_left hn]
  congr 1
  have ht := mem_filter.mp (max'_mem _ hn)
  exact le_antisymm (h _ ht.1 ht.2) (le_max' _ _ hm)

theorem prev_univ (k : Fin (m + 1)) : prev univ x v k = assemble x y v k.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [prev, leftOf]
  · rw [show i.succ.castSucc = varIdx i from Fin.ext rfl, assemble_varIdx]
    exact prev_of_max x v (mem_univ i) (by simp) fun j _ h => Nat.le_of_lt_succ h

theorem target_eq (k : Fin (m + 1)) : target y v k = assemble x y v k.succ := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [target_last, show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl, assemble_last]
  · rw [target_cast, show i.castSucc.succ = varIdx i from Fin.ext rfl, assemble_varIdx]

theorem prev_first (hp : p.1 ≤ p.2) : prev A x v p.1.castSucc =
    prev (A \ trace A p) x v p.2.succ := by
  have h : leftOf A p.1.castSucc = leftOf (A \ trace A p) p.2.succ := by
    ext i
    simp only [leftOf, mem_filter, mem_sdiff, trace, mem_relIcc, Fin.val_castSucc, Fin.val_succ]
    grind [Fin.le_def, Fin.lt_def]
  unfold prev
  simp_rw [h]

theorem prev_tail (ht : p.2.succ ∈ live (A \ trace A p)) (k : Fin (m + 1))
    (hk : k ∈ live (A \ trace A p)) (hne : k ≠ p.2.succ) :
    prev A x v k = prev (A \ trace A p) x v k := by
  by_cases hl : k.val ≤ p.1.val
  · have h : leftOf A k = leftOf (A \ trace A p) k := by
      ext i
      simp only [leftOf, mem_filter, mem_sdiff, trace, mem_relIcc]
      grind [Fin.le_def]
    unfold prev
    simp_rw [h]
  have hr : p.2.val + 1 < k.val := by
    have hk' : k.val ≠ p.2.val + 1 := fun h => hne (Fin.ext h)
    by_contra! hh
    have he : (⟨k.val, by omega⟩ : Fin m).castSucc = k := Fin.ext rfl
    rw [← he, mem_live, mem_sdiff] at hk
    exact hk.2 (mem_relIcc.mpr ⟨hk.1, Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩)
  let t : Fin m := ⟨p.2.val + 1, by omega⟩
  have hte : t.castSucc = p.2.succ := Fin.ext rfl
  rw [← hte, mem_live] at ht
  have hn : (leftOf A k).Nonempty :=
    ⟨t, mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hr⟩⟩
  have hi := mem_filter.mp (max'_mem _ hn)
  have hge := le_max' _ t (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hr⟩ : t ∈ leftOf A k)
  rw [prev, dite_eq_left hn]
  symm
  apply prev_of_max x v (mem_sdiff.mpr ⟨hi.1, ?_⟩) hi.2
  · exact fun j hj hj' => le_max' _ _ (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hj'⟩)
  intro h
  have he := hge.trans (mem_relIcc.mp h).2.2
  exact Nat.not_succ_le_self _ he

theorem prev_inside (e : Fin (n + 1) ≃o ↥(trace A p)) (i : Fin n) :
    prev A x v (e i.succ).val.castSucc = v (e i.castSucc) := by
  have h1 := mem_relIcc.mp (e i.castSucc).property
  have h2 := mem_relIcc.mp (e i.succ).property
  apply prev_of_max x v h1.1 (show e i.castSucc < e i.succ from
    e.lt_iff_lt.mpr Fin.castSucc_lt_succ)
  intro j hj hl
  by_contra! hn
  have hb : j ∈ trace A p := mem_relIcc.mpr
    ⟨hj, h1.2.1.trans hn.le, le_trans (Fin.le_def.mpr (Nat.le_of_lt hl)) h2.2.2⟩
  obtain ⟨k, rfl'⟩ := e.surjective ⟨j, hb⟩
  have h3 : i.castSucc < k := e.lt_iff_lt.mp (by rw [rfl']; exact hn)
  have h4 : k < i.succ := e.lt_iff_lt.mp (by rw [rfl']; exact hl)
  exact Nat.not_lt_of_ge (Nat.le_of_lt_succ h4) h3

end

end Anderson4D.Prop36.Extract
