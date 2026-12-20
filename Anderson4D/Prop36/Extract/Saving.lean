module

public import Anderson4D.Prop36.Extract.Terminal
public import Anderson4D.Prop36.Extract.Survivor
public import Anderson4D.Prop36.Extract.Matching

@[expose] public section

/-!
# Counting the logarithms saved on the surviving paths

Every edge with positive degree saves one logarithm. The two exterior
symbols are recorded separately as scalar multiples of Green modes.
-/

set_option warningAsError true
set_option maxHeartbeats 900000

namespace Anderson4D.Prop36.Extract

noncomputable section

open Filter Topology Finset

def scalar (H : Kernel) (k : Z4) (ε : ℝ) := symbol (H ε) k / (resolvent k : ℂ)

def Growth (a : ℝ → ℂ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ ≤ C * |Real.log ε| ^ d

theorem resolvent_pos (k : Z4) : 0 < resolvent k := by
  have := freqSq_nonneg k
  unfold resolvent
  positivity

theorem scalar_mode (H : Kernel) (k : Z4) (ε : ℝ) (z : T4) :
    symbol (H ε) k * charT4 k z = scalar H k ε * translatedGreenMode k z := by
  have h : (resolvent k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (resolvent_pos k).ne'
  rw [scalar, mode_eq]
  field_simp

theorem EdgeBound.scalar {H : Kernel} {d : ℕ} (h : EdgeBound H d) (k : Z4) :
    Growth (Extract.scalar H k) d := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with ε hh
  rw [Extract.scalar, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (resolvent_pos k), div_le_iff₀ (resolvent_pos k)]
  exact hh.2 k

theorem Growth.mul {a b : ℝ → ℂ} {d e : ℕ} (ha : Growth a d) (hb : Growth b e) :
    Growth (fun ε => a ε * b ε) (d + e) := by
  obtain ⟨C, hc, h⟩ := ha
  obtain ⟨D, hd, h'⟩ := hb
  refine ⟨C * D, mul_nonneg hc hd, ?_⟩
  filter_upwards [h, h'] with ε hi hj
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hi hj (norm_nonneg _) (by positivity)

theorem Growth.prod {I : Type} [Fintype I] {a : I → ℝ → ℂ} {d : I → ℕ}
    (h : ∀ i, Growth (a i) (d i)) : Growth (fun ε => ∏ i, a i ε) (∑ i, d i) := by
  choose C hC hc using h
  refine ⟨∏ i, C i, prod_nonneg fun i _ => hC i, ?_⟩
  filter_upwards [eventually_all.mpr hc] with ε he
  rw [norm_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he i)

variable {r : ℕ} {m n : Fin r → ℕ} {Γ : ChainDiagram m} {ρ : SmoothCutoff}
    (e : Enum Γ (orders n)) (d : ∀ j, Fin (m j + 1) → ℕ)

def cost (Γ : ChainDiagram m) (d : ∀ j, Fin (m j + 1) → ℕ) :=
  ∑ j, ∑ i ∈ live (finalActive (Γ.internal j)), d j i

def exteriorCost := ∑ j, ((d j (Fin.last (m j)) - 1) + (first (e j) (d j) - 1))

theorem saving {H : ∀ j, Fin (m j + 1) → Kernel}
    (hb : ∀ j, Budget ρ (finalActive (Γ.internal j)) [] (d j) (H j))
    (hn : ¬ Γ.Admissible) :
    (∑ j, m j) = (∑ j, orders n j) + 2 * cost Γ d ∧
    exteriorCost e d + (∑ j, ∑ i, (middle (e j) (d j) i - 1)) < cost Γ d := by
  have hc (j) : #(finalActive (Γ.internal j)) = orders n j := by
    simpa using (Fintype.card_congr (e j).toEquiv).symm
  constructor
  · rw [cost, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← hc]; exact (hb j).count.symm
  rw [exteriorCost, ← sum_add_distrib, cost]
  have hz (j) := live_sum (e j) (fun i => d j i - 1)
  simp only [first, middle, ← add_assoc] at hz ⊢
  simp_rw [← hz]
  apply sum_lt_sum (fun j _ => sum_le_sum fun _ _ => Nat.sub_le _ _)
  rw [ChainDiagram.admissible_iff_extract_eq_nil, not_forall] at hn
  obtain ⟨j, hj⟩ := hn
  refine ⟨j, mem_univ _, sum_lt_sum (fun _ _ => Nat.sub_le _ _) ?_⟩
  have hlt := finalActive_lt hj
  have hh := (hb j).count
  by_contra! h
  have he : ∑ i ∈ live (finalActive (Γ.internal j)), d j i = 0 :=
    sum_eq_zero fun i hi => by have := h i hi; omega
  omega

end

end Anderson4D.Prop36.Extract
