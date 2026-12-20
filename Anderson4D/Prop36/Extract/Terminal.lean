module

public import Anderson4D.Prop36.Extract.Reduction

@[expose] public section

/-!
# Reading off a nonempty surviving path

The two exterior edges terminate at the first surviving slot and
the right endpoint of the chain. All other edges form the new path.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Finset MeasureTheory

variable {m n : ℕ} {A : Finset (Fin m)} {κ : PartialPairing (Fin m)} {ρ : SmoothCutoff}

def first {α : Type} (e : Fin (n + 1) ≃o ↥A) (d : Fin (m + 1) → α) :=
  d (e 0).val.castSucc

def middle {α : Type} (e : Fin (n + 1) ≃o ↥A) (d : Fin (m + 1) → α) (i : Fin n) :=
  d (e i.succ).val.castSucc

theorem live_sum (e : Fin (n + 1) ≃o ↥A) (d : Fin (m + 1) → ℕ) :
    ∑ i ∈ live A, d i = d (Fin.last m) + (first e d + ∑ i, middle e d i) := by
  rw [live, sum_insert (by simp), sum_image (fun i _ j _ h => Fin.castSucc_inj.mp h),
    sum_subtype A (fun _ => Iff.rfl), ← Equiv.sum_comp e.toEquiv, Fin.sum_univ_succ]
  rfl

theorem prev_zero (e : Fin (n + 1) ≃o ↥A) (x : T4) (v : Fin m → T4) :
    prev A x v (e 0).val.castSucc = x := by
  apply dite_eq_right
  rintro ⟨i, hi⟩
  obtain ⟨hm, hl⟩ := mem_filter.mp hi
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hm⟩
  have hh := e.le_iff_le.mpr (Fin.zero_le k)
  rw [hk] at hh
  exact (not_lt_of_ge (show (e 0).val ≤ i from hh)) hl

theorem prev_last (e : Fin (n + 1) ≃o ↥A) (x : T4) (v : Fin m → T4) :
    prev A x v (Fin.last m) = v (e (Fin.last n)) := by
  apply prev_of_max x v (e (Fin.last n)).property (e (Fin.last n)).val.isLt
  intro j hj _
  obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
  have hh := e.le_iff_le.mpr (Fin.le_last i)
  rw [hi] at hh
  exact hh

theorem prev_middle (e : Fin (n + 1) ≃o ↥A) (x : T4) (v : Fin m → T4) (i : Fin n) :
    prev A x v (e i.succ).val.castSucc = v (e i.castSucc) := by
  apply prev_of_max x v (e i.castSucc).property
    (show e i.castSucc < e i.succ from e.lt_iff_lt.mpr Fin.castSucc_lt_succ)
  intro j hj hl
  obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
  have hh : k < i.succ := e.lt_iff_lt.mp (by rw [hk]; exact hl)
  have h := e.le_iff_le.mpr (show k ≤ i.castSucc from Nat.le_of_lt_succ hh)
  rw [hk] at h
  exact h

def spine (ρ : SmoothCutoff) (ε : ℝ) (σ : PartialPairing (Fin (n + 1)))
    (G : Fin n → Kernel) (z : Fin (n + 1) → T4) : ℂ :=
  (∏ i, G i ε (z i.castSucc - z i.succ)) * ∏ i, cov ρ ε σ z i

def strand (ρ : SmoothCutoff) (ε : ℝ) (σ : PartialPairing (Fin (n + 1)))
    (L R : Kernel) (G : Fin n → Kernel) (x y : T4) (z : Fin (n + 1) → T4) : ℂ :=
  L ε (x - z 0) * (R ε (y - z (Fin.last n)) * spine ρ ε σ G z)

theorem terminal_weight (ε : ℝ) (x y : T4) (v : Fin m → T4)
    {d : Fin (m + 1) → ℕ} {H : Fin (m + 1) → Kernel} (hb : Budget ρ A [] d H)
    (e : Fin (n + 1) ≃o ↥A) {σ : PartialPairing (Fin (n + 1))}
    (he : ∀ i, (e (σ i)).val = κ (e i)) :
    weight ρ ε κ A H [] [] x y v =
      strand ρ ε σ (first e H) (H (Fin.last m)) (middle e H) x y (fun i => v (e i)) := by
  rw [weight, cov_reindex ρ ε v e he]
  simp only [mask, List.map_nil, List.not_mem_nil, ite_false, List.prod_nil, mul_one]
  rw [live, prod_insert (by simp), prod_image (fun i _ j _ h => Fin.castSucc_inj.mp h),
    prod_subtype A (fun _ => Iff.rfl), ← Equiv.prod_comp e.toEquiv, Fin.prod_univ_succ,
    edge, prev_last e, target_last, ← (hb.gen _).even ε, neg_sub]
  simp only [OrderIso.coe_toEquiv, edge, target_cast, prev_zero e, prev_middle e,
    strand, spine, first, middle]
  ring

theorem terminal_integral (ε : ℝ) (x y : T4)
    {d : Fin (m + 1) → ℕ} {H : Fin (m + 1) → Kernel} (hb : Budget ρ A [] d H)
    (e : Fin (n + 1) ≃o ↥A) {σ : PartialPairing (Fin (n + 1))}
    (he : ∀ i, (e (σ i)).val = κ (e i)) (D : (Fin (n + 1) → T4) → ℂ) :
    (∫ u, tested ρ ε κ A H [] x y (fun v => D (fun i => v (e i))) u ∂pointsMeasure ↥A) =
      ∫ z, strand ρ ε σ (first e H) (H (Fin.last m)) (middle e H) x y z * D z
        ∂pointsMeasure (Fin (n + 1)) := by
  have hp := (measurePreserving_piCongrLeft (fun _ : ↥A => paperMeasure) e.toEquiv).symm
  refine Eq.trans ?_ (hp.integral_comp' (fun z =>
    strand ρ ε σ (first e H) (H (Fin.last m)) (middle e H) x y z * D z))
  apply integral_congr_ae
  filter_upwards with u
  have h (i) : pad A u (e i) = u (e i) := pad_eq u (e i).property
  rw [tested, terminal_weight ε x y _ hb e he]
  simp_rw [h]
  rfl

end

end Anderson4D.Prop36.Extract
