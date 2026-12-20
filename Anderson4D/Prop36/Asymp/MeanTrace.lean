module

public import Anderson4D.Prop36.Asymp.MeanPlan
public import Anderson4D.Continuum.PrimitiveEstimate

@[expose] public section

/-!
# Transport a sparse extraction to one term of (4.2)

Increasing enumeration preserves relative primitivity and the choice
of the lower endpoint of every covariance pair.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract.SingleChain

noncomputable section

open Finset

variable {m n : ℕ} {κ : PartialPairing (Fin m)} {A B : Finset (Fin m)}
    {p : Fin m × Fin m}

private def restricted (hf : IsFullyPairedOn κ B) : PartialPairing B where
  toFun i := ⟨κ i, hf.apply_mem i.property⟩
  involutive i := Subtype.ext (κ.apply_apply i.val)

private theorem restricted_full (hf : IsFullyPairedOn κ B) : (restricted hf).IsFull :=
  fun i hi => hf.ne_of_mem i.property (congrArg Subtype.val hi)

private theorem transport_primitive (h : Step κ A p) (e : Fin n ≃o relIcc A p.1 p.2)
    (τ : PartialPairing (Fin n)) (he : ∀ i, (e (τ i)).val = κ (e i).val) :
    IsPrimitive τ := by
  intro a b hab hab'
  have hf := h.paired.isFullyPairedOn
  have hi : IsRelFullyPaired κ (relIcc A p.1 p.2) (e a).val (e b).val := by
    refine ⟨(e a).property, (e b).property, e.monotone hab, ?_⟩
    refine ⟨fun _ hx => hf.ne_of_mem (mem_relIcc.mp hx).1, ?_⟩
    intro i hx
    obtain ⟨hm, hl, hr⟩ := mem_relIcc.mp hx
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hm⟩
    have hj' : (e j).val = i := congrArg Subtype.val hj
    rw [← hj'] at hl hr ⊢
    have hjm : j ∈ Icc a b :=
      mem_Icc.mpr ⟨e.le_iff_le.mp hl, e.le_iff_le.mp hr⟩
    obtain ⟨hu, hv⟩ := mem_Icc.mp (hab'.apply_mem hjm)
    rw [← he]
    exact mem_relIcc.mpr ⟨(e _).property, e.monotone hu, e.monotone hv⟩
  have hall := h.primitive _ _ hi
  apply eq_univ_of_forall
  intro i
  have hx := mem_relIcc.mp (hall.symm ▸ (e i).property :
    (e i).val ∈ relIcc (relIcc A p.1 p.2) (e a).val (e b).val)
  exact mem_Icc.mpr ⟨e.le_iff_le.mp hx.2.1, e.le_iff_le.mp hx.2.2⟩

/-- Reindex the sparse block in increasing order. -/
theorem Step.enumerate (h : Step κ A p) :
    ∃ n : ℕ, 1 ≤ n ∧ #(relIcc A p.1 p.2) = 2 * n ∧
      ∃ (e : Fin (2 * n) ≃o relIcc A p.1 p.2) (τ : PartialPairing (Fin (2 * n))),
        τ ∈ primitiveFullPairings n ∧ ∀ i, (e (τ i)).val = κ (e i).val := by
  let S := relIcc A p.1 p.2
  have hf := h.paired.isFullyPairedOn
  have hr := restricted_full hf
  have heven : Even #S := by simpa only [Fintype.card_coe] using hr.even_card
  have heq : #S = 2 * (#S / 2) := (Nat.two_mul_div_two_of_even heven).symm
  let e : Fin (2 * (#S / 2)) ≃o S := S.orderIsoOfFin heq
  let τ := PartialPairing.congr e.symm.toEquiv (restricted hf)
  have he (i) : (e (τ i)).val = κ (e i).val := by
    change (e (e.symm (restricted hf (e i)))).val = _
    rw [e.apply_symm_apply]
    rfl
  have hc : 2 ≤ #S := h.paired.two_le_card
  have ht : τ.IsFull := by
    intro i hi
    have hx := he i
    rw [hi] at hx
    exact hf.ne_of_mem (e i).property hx.symm
  exact ⟨#S / 2, by omega, heq, e, τ, mem_primitiveFullPairings.mpr
    ⟨ht, transport_primitive h e τ he⟩, he⟩

theorem Step.endpoints (h : Step κ A p) (hn : 1 ≤ n)
    (e : Fin (2 * n) ≃o relIcc A p.1 p.2) :
    (e ⟨0, by omega⟩).val = p.1 ∧ (e (primitiveLast n hn)).val = p.2 := by
  obtain ⟨a, ha⟩ := e.surjective ⟨p.1, h.paired.left_mem_relIcc⟩
  obtain ⟨b, hb⟩ := e.surjective ⟨p.2, h.paired.right_mem_relIcc⟩
  constructor
  · refine le_antisymm ?_ (mem_relIcc.mp (e _).property).2.1
    have hl := e.monotone (show (⟨0, by omega⟩ : Fin (2 * n)) ≤ a from Nat.zero_le _)
    rw [ha] at hl
    exact hl
  · refine le_antisymm (mem_relIcc.mp (e _).property).2.2 ?_
    have hr := e.monotone (show b ≤ primitiveLast n hn by change b.val ≤ 2 * n - 1; omega)
    rw [hb] at hr
    exact hr

def covariances (ρ : SmoothCutoff) (ε : ℝ) (κ : PartialPairing (Fin m))
    (A : Finset (Fin m)) (w : Fin m → T4) : ℝ :=
  ∏ i ∈ A, if i < κ i then ρ.etaEpsT4 ε (w i - w (κ i)) else 1

theorem covariances_ordered (ρ : SmoothCutoff) (ε : ℝ)
    (e : Fin (2 * n) ≃o B) {τ : PartialPairing (Fin (2 * n))} (ht : τ.IsFull)
    (he : ∀ i, (e (τ i)).val = κ (e i).val) (w : Fin m → T4) :
    covariances ρ ε κ B w =
      primitiveCovarianceProduct ρ ε n τ (fun i => w (e i)) := by
  rw [covariances, prod_subtype B (fun _ => Iff.rfl), ← Equiv.prod_comp e.toEquiv,
    primitiveCovarianceProduct, PartialPairing.isFull_iff_pairSupport_eq_univ.mp ht, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  have hi : (e i).val < (e (τ i)).val ↔ i < τ i := e.lt_iff_lt
  simp only [OrderIso.coe_toEquiv, ← he, hi]

end

end Anderson4D.Prop36.Extract.SingleChain
