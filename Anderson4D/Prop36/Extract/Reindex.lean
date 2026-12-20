module

public import Anderson4D.Prop36.Extract.Schedule
public import Anderson4D.Prop36.Extract.Generated

@[expose] public section

/-!
# Reindexing a sparse primitive interval

An increasing enumeration of the slots transports the pairing to a
one-chain diagram and identifies the covariance product exactly.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset ChainDiagram

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A B : Finset (Fin m)}
  {p : Fin m × Fin m}

def asBlock (σ : PartialPairing (Fin n)) (hf : σ.IsFull) : Block n where
  partner s := pos (σ s.2)
  partner_partner s := by
    obtain ⟨i, rfl⟩ := pos_surjective s
    exact congrArg pos (σ.involutive i)
  partner_ne s h := by
    obtain ⟨i, rfl⟩ := pos_surjective s
    exact hf i (eq_of_heq (Sigma.mk.inj h).2)

theorem internal_asBlock (σ : PartialPairing (Fin n)) (hf : σ.IsFull) (i : Fin n) :
    (asBlock σ hf).internal 0 i = σ i :=
  (asBlock σ hf).internal_of_partner rfl

def restrictPair (κ : PartialPairing (Fin m)) (e : Fin n ≃o ↥B)
    (hB : ∀ i ∈ B, κ i ∈ B) : PartialPairing (Fin n) where
  toFun i := e.symm ⟨κ (e i), hB _ (e i).property⟩
  involutive i := by
    apply e.injective
    apply Subtype.ext
    simp

theorem restrictPair_apply (e : Fin n ≃o ↥B) (hB : ∀ i ∈ B, κ i ∈ B) (i : Fin n) :
    (e (restrictPair κ e hB i)).val = κ (e i) := by simp [restrictPair]

theorem transport_interval (e : Fin n ≃o ↥B) (hB : ∀ i ∈ B, κ i ∈ B)
    {a b : Fin n} (hle : a ≤ b) (hf : IsFullyPairedOn (restrictPair κ e hB) (Icc a b)) :
    IsRelFullyPaired κ B (e a) (e b) := by
  refine ⟨(e a).property, (e b).property, e.le_iff_le.mpr hle, ?_⟩
  have h (i : Fin m) (hi : i ∈ relIcc B (e a) (e b)) :
      ∃ j ∈ Icc a b, (e j).val = i := by
    obtain ⟨hm, hl, hr⟩ := mem_relIcc.mp hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hm⟩
    refine ⟨j, mem_Icc.mpr ⟨e.le_iff_le.mp ?_, e.le_iff_le.mp ?_⟩, congrArg Subtype.val hj⟩
    · rw [hj]; exact hl
    · rw [hj]; exact hr
  constructor
  · intro i hi he
    obtain ⟨j, hj, rfl⟩ := h i hi
    exact hf.ne_of_mem hj (e.injective (Subtype.ext ((restrictPair_apply e hB j).trans he)))
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := h i hi
    obtain ⟨hl, hr⟩ := mem_Icc.mp (hf.apply_mem hj)
    rw [← restrictPair_apply e hB]
    exact mem_relIcc.mpr ⟨(e _).property, e.le_iff_le.mpr hl, e.le_iff_le.mpr hr⟩

theorem Piece.reindex (h : Piece κ A p) (e : Fin n ≃o ↥(trace A p)) :
    ∃ Γ : Block n, IsPrimitive (Γ.internal 0) ∧
      ∀ i, (e (Γ.internal 0 i)).val = κ (e i) := by
  have hb := h.valid.isFullyPairedOn
  let σ := restrictPair κ e hb.2
  have hf : σ.IsFull := fun i hi => hb.ne_of_mem (e i).property
    ((restrictPair_apply e hb.2 i).symm.trans (congrArg (fun j => (e j).val) hi))
  have he : (asBlock σ hf).internal 0 = σ := PartialPairing.ext (internal_asBlock σ hf)
  refine ⟨asBlock σ hf, ?_, fun i => by rw [he]; exact restrictPair_apply e hb.2 i⟩
  rw [he]
  intro a b hab hi
  have hh := h.primitive _ _ (transport_interval e hb.2 hab hi)
  apply eq_univ_of_forall
  intro i
  have hm := mem_relIcc.mp (hh.symm ▸ (e i).property :
    (e i).val ∈ relIcc (trace A p) (e a) (e b))
  exact mem_Icc.mpr ⟨e.le_iff_le.mp hm.2.1, e.le_iff_le.mp hm.2.2⟩

theorem Piece.ends (h : Piece κ A p) (e : Fin (n + 1) ≃o ↥(trace A p)) :
    (e 0).val = p.1 ∧ (e (Fin.last n)).val = p.2 := by
  refine ⟨le_antisymm ?_ (mem_relIcc.mp (e 0).property).2.1,
    le_antisymm (mem_relIcc.mp (e (Fin.last n)).property).2.2 ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨p.1, h.valid.left_mem_relIcc⟩
    have he := e.le_iff_le.mpr (Fin.zero_le i)
    rw [hi] at he
    exact he
  · obtain ⟨i, hi⟩ := e.surjective ⟨p.2, h.valid.right_mem_relIcc⟩
    have he := e.le_iff_le.mpr (Fin.le_last i)
    rw [hi] at he
    exact he

def cov (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin m)) (v : Fin m → T4)
    (i : Fin m) : ℂ :=
  if i < κ i then ρ.etaEpsT4 ε (v i - v (κ i)) else 1

theorem cov_prod (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin m)) (v : Fin m → T4) :
    ∏ i, cov ρ ε κ v i = ∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
      (ρ.etaEpsT4 ε (v i - v (κ i)) : ℂ) := by
  have he : κ.pairSupport.filter (fun i => i < κ i) = univ.filter (fun i => i < κ i) := by
    ext i
    simp only [mem_filter, PartialPairing.mem_pairSupport, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.ne', h⟩⟩
  rw [he, prod_filter]
  rfl

theorem cov_reindex (ρ : SmoothCutoff) (ε : ℝ) (v : Fin m → T4)
    (e : Fin n ≃o ↥B) {σ : PartialPairing (Fin n)} (he : ∀ i, (e (σ i)).val = κ (e i)) :
    ∏ i ∈ B, cov ρ ε κ v i =
      ∏ i, cov ρ ε σ (fun j => v (e j)) i := by
  rw [prod_subtype B (fun _ => Iff.rfl), ← Equiv.prod_comp e.toEquiv]
  apply prod_congr rfl
  intro i _
  have h : (e i).val < κ (e i) ↔ i < σ i := by rw [← he]; exact e.lt_iff_lt
  simp only [cov, OrderIso.coe_toEquiv, he, h]

theorem cov_block (ρ : SmoothCutoff) (ε : ℝ) (v : Fin m → T4)
    (e : Fin n ≃o ↥B) (Γ : Block n) (he : ∀ i, (e (Γ.internal 0 i)).val = κ (e i)) :
    ∏ i ∈ B, cov ρ ε κ v i = etaProduct ρ ε Γ (fun s => v (e s.2)) := by
  rw [cov_reindex ρ ε v e he, cov_prod, etaProduct, Fin.prod_univ_one]
  have hx : Γ.crossReps = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun s hs => (mem_filter.mp hs).2.1 (Subsingleton.elim _ _)
  rw [hx, prod_empty, mul_one]

end

end Anderson4D.Prop36.Extract
