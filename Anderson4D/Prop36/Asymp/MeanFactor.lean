module

public import Anderson4D.Prop36.Asymp.MeanPath
public import Anderson4D.Prop36.Asymp.MeanReduction

@[expose] public section

/-!
# Factorization of an active chain at its first scheduled block

The incoming edges of the removed slots supply one external kernel and
all internal kernels of a primitive segment. Its outgoing edge is a
difference, so it contributes no extra live kernel to the segment.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A : Finset (Fin m)}
    {p : Fin m × Fin m} {ps : List (Fin m × Fin m)}

@[to_additive]
theorem prod_targets {M : Type} [CommMonoid M] (A : Finset (Fin m)) (f : ℕ → M) :
    ∏ i ∈ targets A, f i = f m * ∏ i ∈ A, f i.val := by
  have hn : m ∉ A.image Fin.val := by
    simp only [mem_image, not_exists, not_and]
    exact fun i _ => i.isLt.ne
  rw [targets, prod_insert hn, prod_image Fin.val_injective.injOn]

@[to_additive]
theorem prod_step {M : Type} [CommMonoid M] (h : Step κ A p)
    (hn : 1 ≤ n) (e : Fin (2 * n) ≃o traceOf A p)
    (f : ℕ → M) :
    ∏ i ∈ targets A, f i = (∏ i ∈ targets (restOf A p), f i) *
      (f p.1.val * ∏ j, f (e (primitiveEdgeRight n hn j)).val.val) := by
  let k := 2 * n - 1
  let u : Fin (k + 1) ≃ Fin (2 * n) := finCongr (by unfold k; omega)
  have hu : ∏ i : Fin (2 * n), f (e i).val.val =
      f p.1.val * ∏ j, f (e (primitiveEdgeRight n hn j)).val.val := by
    rw [← Equiv.prod_comp u, Fin.prod_univ_succ,
      show (e (u 0)).val = p.1 from (h.endpoints hn e).1]
    rfl
  rw [prod_targets, prod_targets,
    ← prod_sdiff (relIcc_subset_active A p.1 p.2), ← mul_assoc,
    prod_subtype (traceOf A p) (fun _ => Iff.rfl), ← Equiv.prod_comp e.toEquiv, OrderIso.coe_toEquiv, hu]

abbrev Kernels := ℕ → ℝ → T4 → ℝ

def edge (x y : T4) (w : Fin m → T4) (A : Finset (Fin m))
    (ps : List (Fin m × Fin m)) (G : Kernels) (ε : ℝ) (t : ℕ) : ℝ :=
  if t ∈ ps.map (fun q => q.2.val + 1) then 1
  else G t ε (prev x w A t - dest y w t)

def delta (y : T4) (w : Fin m → T4) (p : Fin m × Fin m) : ℝ :=
  greenFn (w p.2 - dest y w (p.2.val + 1)) - greenFn (w p.1 - dest y w (p.2.val + 1))

def activeFn (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) (A : Finset (Fin m))
    (ps : List (Fin m × Fin m)) (G : Kernels) : SectionFn (Fin m) :=
  fun ε x y w => (∏ i ∈ targets A, edge x y w A ps G ε i) *
    (ps.map (delta y w)).prod * covariances ρ ε κ A w

def outside (ρ : SmoothCutoff) (κ : PartialPairing (Fin m)) (A : Finset (Fin m))
    (ps : List (Fin m × Fin m)) (G : Kernels) (t : ℕ) : SectionFn (Fin m) :=
  fun ε x y w => (∏ i ∈ (targets A).erase t, edge x y w A ps G ε i) *
    (ps.map (delta y w)).prod * covariances ρ ε κ A w

def interior (hn : 1 ≤ n) (e : Fin (2 * n) ≃o traceOf A p) (G : Kernels)
    (j : Fin (2 * n - 1)) := G (e (primitiveEdgeRight n hn j)).val.val

theorem active_split (ρ : SmoothCutoff) (hp : Step κ A p)
    (ho : ∀ q ∈ ps, p.2 < q.2) (hr : p.2.val + 1 ∈ targets (restOf A p))
    (hn : 1 ≤ n) (e : Fin (2 * n) ≃o traceOf A p)
    {τ : PartialPairing (Fin (2 * n))} (ht : τ.IsFull)
    (he : ∀ i, (e (τ i)).val = κ (e i).val)
    (G : Kernels) (ε : ℝ) (x y : T4) (w : Fin m → T4) :
    activeFn ρ κ A (p :: ps) G ε x y w =
      outside ρ κ (restOf A p) ps G (p.2.val + 1) ε x y w *
        segment ρ hn τ (interior hn e G) (G p.1.val) ε
          (prev x w (restOf A p) (p.2.val + 1)) (dest y w (p.2.val + 1))
          (fun i => w (e i)) := by
  let t := p.2.val + 1
  let B := restOf A p
  let f := edge x y w A (p :: ps) G ε
  have ha : (∏ i ∈ targets B, f i) =
      ∏ i ∈ (targets B).erase t, edge x y w B ps G ε i := by
    rw [← mul_prod_erase _ f hr]
    have ht : f t = 1 := by simp [f, edge, t]
    rw [ht, one_mul]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    unfold t at hne
    simp only [f, B, edge, List.map_cons, List.mem_cons, hne, false_or,
      prev_outside x w hp hr hi hne]
  have hb (i : Fin m) (hi : i ≤ p.2) : f i.val = G i.val ε (prev x w A i.val - w i) := by
    have hn' : i.val ∉ (p :: ps).map (fun q => q.2.val + 1) := by
      simp only [List.map_cons, List.mem_cons, List.mem_map]
      rintro (h|⟨q, hq, heq⟩)
      · omega
      · have := ho q hq
        omega
    unfold f
    rw [edge, ite_eq_right hn', dest_val]
  have hc : covariances ρ ε κ A w = covariances ρ ε κ B w *
      primitiveCovarianceProduct ρ ε n τ (fun i => w (e i)) := by
    rw [← covariances_ordered ρ ε e ht he]
    exact (prod_sdiff (relIcc_subset_active A p.1 p.2)).symm
  have hd : (∏ j, f (e (primitiveEdgeRight n hn j)).val.val) =
      primitiveChainProduct n hn (fun j => interior hn e G j ε) (fun i => w (e i)) := by
    refine prod_congr rfl fun j _ => ?_
    rw [hb _ (mem_relIcc.mp (e _).property).2.2, prev_internal x w hn e]
    rfl
  obtain ⟨h₁, h₂⟩ := hp.endpoints hn e
  rw [activeFn, prod_step hp hn e f, ha, hd, hb _ hp.paired.le, prev_entry x w hp,
    hc, List.map_cons, List.prod_cons, segment, h₁, h₂, primitiveIntegrand]
  unfold outside delta B t
  ring

theorem active_update (ρ : SmoothCutoff) (κ : PartialPairing (Fin m))
    (ho : ∀ q ∈ ps, p.2 < q.2) (hr : p.2.val + 1 ∈ targets A) (G : Kernels)
    (F : ℝ → T4 → ℝ) (ε : ℝ) (x y : T4) (w : Fin m → T4) :
    activeFn ρ κ A ps (Function.update G (p.2.val + 1) F) ε x y w =
      outside ρ κ A ps G (p.2.val + 1) ε x y w *
        F ε (prev x w A (p.2.val + 1) - dest y w (p.2.val + 1)) := by
  let t := p.2.val + 1
  have ht : t ∉ ps.map (fun q => q.2.val + 1) := by
    intro h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    have := ho q hq
    unfold t at he
    omega
  let f := edge x y w A ps (Function.update G t F) ε
  have heq : f t = F ε (prev x w A t - dest y w t) := by
    simp [f, edge, ht]
  have hh : (∏ i ∈ (targets A).erase t, f i) =
      ∏ i ∈ (targets A).erase t, edge x y w A ps G ε i := by
    refine prod_congr rfl fun i hi => ?_
    simp only [f, edge, Function.update_of_ne (mem_erase.mp hi).1]
  rw [activeFn, ← mul_prod_erase _ f hr, heq, hh, outside]
  unfold t
  ring

end

end Anderson4D.Prop36.Extract.SingleChain
