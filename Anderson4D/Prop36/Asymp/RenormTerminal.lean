module

public import Anderson4D.Prop36.Asymp.RenormForest
public import Anderson4D.Prop36.Asymp.RenormInsert
public import Anderson4D.Prop36.AdmissibleBound

@[expose] public section

/-!
# Fourier domination for the surviving chains

For any terminal matching, assign an integrable translation invariant kernel
to each surviving internal edge. The two external edges of each chain enter
through their coefficients at the given modes. Comparison with the same
diagram of Green kernels costs just the product of the Fourier bounds.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset ChainDiagram

section Weights

variable {V : Type} [Fintype V] {f g : (V → T4) → ℂ} {B : ℝ}

theorem ModeBound.weightedMode (h : ModeBound f g B) (i : V) (q : Z4)
    {c : ℂ} {A : ℝ} (hA : 0 ≤ A) (hc : ‖c‖ ≤ A * greenModeWeight q) :
    ModeBound (fun v => (charT4 q (v i) * c) * f v)
      (fun v => translatedGreenMode q (v i) * g v) (A * B) := by
  obtain ⟨k, hk⟩ := exists_pointMode i q
  have hs := (h.scale (greenModeWeight_nonneg _) hA hc).shift k
  simp only [hk, ← mul_assoc] at hs
  simp only [translatedGreenMode_eq]
  exact hs

theorem ModeBound.prod {I : Type} (h : ModeBound f g B) (s : Finset I)
    (L R : I → (V → T4) → ℂ) (D : I → ℝ)
    (step : ∀ i ∈ s, ∀ {f g : (V → T4) → ℂ} {b : ℝ}, ModeBound f g b →
      ModeBound (fun v => L i v * f v) (fun v => R i v * g v) (D i * b)) :
    ModeBound (fun v => (∏ i ∈ s, L i v) * f v) (fun v => (∏ i ∈ s, R i v) * g v)
      ((∏ i ∈ s, D i) * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    simp only [prod_insert hi, mul_assoc]
    exact step i (mem_insert_self _ _) (ih fun j hj => step j (mem_insert_of_mem hj))

end Weights

variable {r : ℕ} {m : Fin r → ℕ} (hm : ∀ j, 1 ≤ m j) (u : Fin r → Z4 × Z4)
  (Γ : ChainDiagram m)

/-- The roots are the last slots, including those in chains of length one. -/
def slotForest : EdgeForest (Slot m) where
  links := Γ.greenEdges
  parent := nextSlot
  rank i := m i.1 - i.2.val
  decreases := by
    intro i hi
    have h : i.2.val + 1 < m i.1 := (mem_filter.mp hi).2
    rw [nextSlot, dite_eq_left h]
    change m i.1 - (i.2.val + 1) < m i.1 - i.2.val
    omega

/-- Boundary integral with the two Green coefficients replaced. -/
def terminalModes (L R : Fin r → ℂ) (v : Slot m → T4) : ℂ :=
  (∏ j, charT4 (u j).1 (v (startSlot hm j)) * L j) *
    ∏ j, charT4 (u j).2 (v (endSlot hm j)) * R j

/-- Surviving slot integral after the external positions have been integrated. -/
def terminalIntegral (ρ : SmoothCutoff) (ε : ℝ) (L R : Fin r → ℂ) (F : Slot m → T4 → ℝ) : ℂ :=
  ∫ v, terminalModes hm u L R v * (slotForest Γ).density F v * etaProduct ρ ε Γ v
    ∂pointsMeasure (Slot m)

variable {Γ} {ρ : SmoothCutoff} {ε : ℝ} {L R : Fin r → ℂ} {F : Slot m → T4 → ℝ}
  {A B : Fin r → ℝ} {D : Slot m → ℝ}

lemma ModeBound.etaProduct_mul {f g : (Slot m → T4) → ℂ} {b : ℝ}
    (h : ModeBound f g b) (ρ : SmoothCutoff) (hε : 0 < ε) (Γ : ChainDiagram m) :
    ModeBound (fun v => f v * etaProduct ρ ε Γ v)
      (fun v => g v * etaProduct ρ ε Γ v) b := by
  let W := fun (i : Slot m) (v : Slot m → T4) =>
    (ρ.etaEpsT4 ε (v i - v (Γ.partner i)) : ℂ)
  have ht := h.prod Γ.etaReps W W (fun _ => 1)
    (fun i _ _ _ _ h' => by rw [one_mul]; exact h'.covariance ρ hε i (Γ.partner i))
  simp only [prod_const_one, one_mul] at ht
  simp_rw [etaProduct_eq_prod, mul_comm (f _), mul_comm (g _)]
  exact ht

/-- The full Fourier comparison before taking the zero coefficient.
The matching can be arbitrary, even at this fixed positive scale. -/
theorem terminal_modeBound (ρ : SmoothCutoff) (hε : 0 < ε)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j, ‖L j‖ ≤ A j * greenModeWeight (u j).1)
    (hR : ∀ j, ‖R j‖ ≤ B j * greenModeWeight (u j).2)
    (hF : ∀ i ∈ Γ.greenEdges, Integrable (F i) paperMeasure)
    (hD : ∀ i ∈ Γ.greenEdges, 0 ≤ D i)
    (hb : ∀ i ∈ Γ.greenEdges, ∀ q, ‖edgeCoeff (F i) q‖ ≤ D i * greenModeWeight q) :
    ModeBound
      (fun v => terminalModes hm u L R v * (slotForest Γ).density F v * etaProduct ρ ε Γ v)
      (fun v => boundaryModes hm u v * greenProduct Γ v * etaProduct ρ ε Γ v)
      ((∏ j, A j) * (∏ j, B j) * ∏ i ∈ Γ.greenEdges, D i) := by
  have hs := (slotForest Γ).modeBound hF hD hb
  have ht := hs.prod univ
    (fun j v => charT4 (u j).2 (v (endSlot hm j)) * R j)
    (fun j v => translatedGreenMode (u j).2 (v (endSlot hm j))) B
    (fun j _ _ _ _ h => h.weightedMode _ _ (hB j) (hR j))
  have hu := ht.prod univ
    (fun j v => charT4 (u j).1 (v (startSlot hm j)) * L j)
    (fun j v => translatedGreenMode (u j).1 (v (startSlot hm j))) A
    (fun j _ _ _ _ h => h.weightedMode _ _ (hA j) (hL j))
  apply ModeBound.etaProduct_mul _ ρ hε Γ
  simp only [terminalModes, boundaryModes, mul_assoc]
  exact hu

/-- F4 with exactly the reference value consumed by the two-kind engine. -/
theorem norm_terminalIntegral_le (ρ : SmoothCutoff) (hε : 0 < ε) (ha : Γ.Admissible)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j, ‖L j‖ ≤ A j * greenModeWeight (u j).1)
    (hR : ∀ j, ‖R j‖ ≤ B j * greenModeWeight (u j).2)
    (hF : ∀ i ∈ Γ.greenEdges, Integrable (F i) paperMeasure)
    (hD : ∀ i ∈ Γ.greenEdges, 0 ≤ D i)
    (hb : ∀ i ∈ Γ.greenEdges, ∀ q, ‖edgeCoeff (F i) q‖ ≤ D i * greenModeWeight q) :
    ‖terminalIntegral hm u Γ ρ ε L R F‖ ≤
      ((∏ j, A j) * (∏ j, B j) * ∏ i ∈ Γ.greenEdges, D i) *
      ‖diagramValue ρ ε m u Γ‖ := by
  rw [diagramValue_admissible hm u ρ hε ha]
  exact (terminal_modeBound hm u ρ hε hA hB hL hR hF hD hb).integral

end

end Anderson4D.Prop36
