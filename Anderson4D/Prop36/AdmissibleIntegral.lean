module

public import Anderson4D.Prop36.Moment

@[expose] public section

/-!
# Fourier boundary factors for admissible diagrams

In the absence of extractions, the external integrations remove the
two end Green kernels of each chain. The remaining spatial integral runs
only over slots. Its amplitude is a continuous product of translated
Fourier modes, with the four-point profile on the two-chain diagonal.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory ChainDiagram

variable {r : ℕ} {m : Fin r → ℕ}

private theorem chain_green {n : ℕ} (hn : 1 ≤ n) (x y : T4) (z : Fin n → T4) :
    (∏ i : Fin (n + 1), greenFn (assemble x y z i.castSucc - assemble x y z i.succ)) =
      greenFn (x - z ⟨0, hn⟩) * greenFn (y - z ⟨n - 1, by omega⟩) *
        ∏ i : Fin n, if h : i.val + 1 < n then greenFn (z i - z ⟨i.val + 1, h⟩) else 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have h0 : (0 : Fin (n + 2)).succ = varIdx (0 : Fin (n + 1)) := Fin.ext rfl
    have hl : (Fin.last n).succ.castSucc = varIdx (Fin.last n) := Fin.ext rfl
    have hl' : (Fin.last n).succ.succ = Fin.last (n + 2) := Fin.ext rfl
    rw [Fin.prod_univ_succ, Fin.castSucc_zero, assemble_zero, h0, assemble_varIdx,
      Fin.prod_univ_castSucc, hl, hl', assemble_varIdx, assemble_last,
      ← greenFn_memE.neg_invariant (z (Fin.last n) - y), neg_sub]
    have hi (i : Fin n) : i.castSucc.succ.castSucc = varIdx i.castSucc := Fin.ext rfl
    have hi' (i : Fin n) : i.castSucc.succ.succ = varIdx i.succ := Fin.ext rfl
    simp_rw [hi, hi', assemble_varIdx]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    have he (i : Fin n) : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
    simp only [he, dite_true, Fin.val_last, lt_self_iff_false, dite_false, mul_one]
    change greenFn (x - z 0) * ((∏ i : Fin n, greenFn (z i.castSucc - z i.succ)) *
      greenFn (y - z (Fin.last n))) = greenFn (x - z 0) * greenFn (y - z (Fin.last n)) *
        (∏ i : Fin n, greenFn (z i.castSucc - z i.succ))
    ac_rfl

/-- Product of the actual Green kernels, excluding the external edges. -/
def greenProduct (Γ : ChainDiagram m) (v : Slot m → T4) : ℂ :=
  ∏ s ∈ Γ.greenEdges, (greenFn (v s - v (nextSlot s)) : ℂ)

private theorem greenProduct_eq (Γ : ChainDiagram m) (v : Slot m → T4) :
    greenProduct Γ v =
      ∏ j, ((∏ i : Fin (m j), if h : i.val + 1 < m j then
        greenFn (v ⟨j, i⟩ - v ⟨j, ⟨i.val + 1, h⟩⟩) else 1 : ℝ) : ℂ) := by
  rw [greenProduct, greenEdges, Finset.prod_filter, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val + 1 < m j <;> simp [nextSlot, h]

/-- Product of the covariance weights, first within and then across chains. -/
def etaProduct (ρ : SmoothCutoff) (ε : ℝ) (Γ : ChainDiagram m) (v : Slot m → T4) : ℂ :=
  (∏ j, ∏ i ∈ (Γ.internal j).pairSupport.filter (fun i => i < Γ.internal j i),
    (ρ.etaEpsT4 ε (v ⟨j, i⟩ - v ⟨j, Γ.internal j i⟩) : ℂ)) *
    ∏ s ∈ Γ.crossReps, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ)

variable (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4)

/-- The two end slots on each nonempty chain. -/
def startSlot (hm : ∀ j, 1 ≤ m j) (j : Fin r) : Slot m := ⟨j, ⟨0, hm j⟩⟩

/-- Last internal slot of a nonempty chain. -/
def endSlot (hm : ∀ j, 1 ≤ m j) (j : Fin r) : Slot m :=
  ⟨j, ⟨m j - 1, by have := hm j; omega⟩⟩

/-- The smooth external amplitude left after integration. -/
def boundaryModes (hm : ∀ j, 1 ≤ m j) (modes : Fin r → Z4 × Z4) (v : Slot m → T4) : ℂ :=
  (∏ j, translatedGreenMode (modes j).1 (v (startSlot hm j))) *
    ∏ j, translatedGreenMode (modes j).2 (v (endSlot hm j))

theorem continuous_boundaryModes : Continuous (boundaryModes hm modes) := by
  unfold boundaryModes
  simp_rw [translatedGreenMode_eq]
  apply Continuous.mul <;> apply continuous_finsetProd <;> intro j _ <;>
    exact ((continuous_charT4 _).comp (continuous_apply _)).mul continuous_const

private theorem diagramTerm_admissible (ρ : SmoothCutoff) (ε : ℝ) {Γ : ChainDiagram m}
    (hΓ : Γ.Admissible) (x y : Fin r → T4) (v : Slot m → T4) :
    diagramTerm ρ ε m modes Γ (x, y, v) =
      (∏ j, greenModeFactor (modes j).1 (v (startSlot hm j)) (x j)) *
      (∏ j, greenModeFactor (modes j).2 (v (endSlot hm j)) (y j)) *
      greenProduct Γ v * etaProduct ρ ε Γ v := by
  rw [diagramTerm, etaProduct, greenProduct_eq, ← mul_assoc]
  congr 1
  rw [internalTerm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [detIntegrand, (Γ.admissible_iff_extract_eq_nil.mp hΓ) j,
    List.map_nil, List.not_mem_nil, ite_false, List.prod_nil, mul_one,
    assemble_varIdx, chain_green (hm j), Complex.ofReal_mul, Complex.ofReal_prod,
    greenModeFactor, startSlot, endSlot]
  ring

private theorem integral_spatial_reverse (f : Positions m → ℂ)
    (hf : Integrable f (spatialMeasure m)) :
    (∫ p, f p ∂spatialMeasure m) =
      ∫ v, ∫ y, ∫ x, f (x, y, v) ∂pointsMeasure (Fin r) ∂pointsMeasure (Fin r)
        ∂pointsMeasure (Slot m) := by
  rw [integral_prod_symm _ hf]
  exact integral_prod_symm _ hf.integral_prod_right

/-- Slot integral for a diagram with no extracted intervals. -/
theorem diagramValue_admissible (ρ : SmoothCutoff) {ε : ℝ}
    (hε : 0 < ε) {Γ : ChainDiagram m} (hΓ : Γ.Admissible) :
    diagramValue ρ ε m modes Γ =
      ∫ v, boundaryModes hm modes v * greenProduct Γ v * etaProduct ρ ε Γ v
        ∂pointsMeasure (Slot m) := by
  have h := fieldMomentLaw canonicalNoiseModel ρ hε
  have hi := integrable_diagramTerm modes h (flatIntegrable_of_fieldMomentLaw m h) Γ
  refine (integral_spatial _ hi).symm.trans ((integral_spatial_reverse _ hi).trans ?_)
  apply integral_congr_ae
  filter_upwards with v
  simp_rw [diagramTerm_admissible hm modes ρ ε hΓ]
  have hmode (k : Fin r → Z4) (a : Fin r → T4) :
      (∫ x, ∏ j, greenModeFactor (k j) (a j) (x j) ∂pointsMeasure (Fin r)) =
        ∏ j, translatedGreenMode (k j) (a j) :=
    integral_fintype_prod_eq_prod (fun j => greenModeFactor (k j) (a j))
      (μ := fun _ => paperMeasure)
  simp only [integral_mul_const, integral_const_mul, hmode, boundaryModes]

/-- At complete spatial coincidence the boundary integral gives precisely
the Fourier coefficient in C4, with the paper's Haar normalization. -/
theorem integral_boundaryModes_diagonal {a b : ℕ}
    (h : ∀ j, 1 ≤ twoChains a b j) (u v : Z4 × Z4) :
    (∫ z, boundaryModes h ![u, v] (fun _ => z) ∂paperMeasure) =
      fourPointHCoeff u.1 u.2 v.1 v.2 := by
  rw [fourPointHCoeff_eq_profileGram]
  apply integral_congr_ae
  filter_upwards with z
  simp only [boundaryModes, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    fourPointModeProfile_eq_mul_translated]
  ring

end

end Anderson4D.Prop36
