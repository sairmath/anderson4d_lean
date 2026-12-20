module

public import Anderson4D.Prop36.Asymp.Concentration

@[expose] public section

/-!
# Removing the Fourier modes from the leading term

The admissible spatial kernel is invariant under a common translation
of every slot. Its marginal at any chosen slot is therefore Haar measure
times the mass per unit volume. Together with concentration this leaves
a single mode-independent mass limit for each diagram.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) (ρ : SmoothCutoff)

lemma slotWeightFn_shift (ε : ℝ) (w : Slot m → T4) (z : T4) :
    slotWeightFn Γ ρ ε (w + fun _ => z) = slotWeightFn Γ ρ ε w := by
  simp only [slotWeightFn, greenProduct, etaProduct_eq_vertices, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Mass per unit volume, before dividing by the logarithms. -/
def slotMass (ε : ℝ) : ℂ :=
  (∫ w, slotWeightFn Γ ρ ε w) / (↑(paperMeasure.real Set.univ) : ℂ)

lemma paperMass_ne_zero : (↑(paperMeasure.real Set.univ) : ℂ) ≠ 0 := by
  rw [paperMeasure_eq_volume, measureReal_def]
  exact Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos volume_univ_T4_ne_zero volume_univ_T4_ne_top).ne'

/-- The marginal at a single slot has constant density. -/
theorem integral_slot_marginal (a : Slot m) {ε : ℝ}
    (hi : Integrable (slotWeightFn Γ ρ ε)) {f : T4 → ℂ} (hf : Continuous f) :
    (∫ w, f (w a) * slotWeightFn Γ ρ ε w) =
      slotMass Γ ρ ε * ∫ z, f z ∂paperMeasure := by
  let F := fun z : T4 => fun w : Slot m → T4 => f (w a + z) * slotWeightFn Γ ρ ε w
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm : Continuous (fun p : T4 × (Slot m → T4) => f (p.2 a + p.1)) := by fun_prop
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) :=
    (hi.comp_snd (volume : Measure T4)).bdd_mul hm.aestronglyMeasurable
      (.of_forall fun p => hM _ (Set.mem_univ _))
  have hleft (z : T4) : (∫ w, F z w) = ∫ w, f (w a) * slotWeightFn Γ ρ ε w := by
    rw [← integral_add_right_eq_self (fun w => f (w a) * slotWeightFn Γ ρ ε w)
      (fun _ => z)]
    simp only [F, Pi.add_apply, slotWeightFn_shift]
  have hright (w : Slot m → T4) :
      (∫ z, F z w) = (∫ z, f z) * slotWeightFn Γ ρ ε w := by
    unfold F
    rw [integral_mul_const, integral_add_left_eq_self]
  have he := integral_integral_swap hprod
  simp_rw [hleft, hright] at he
  rw [integral_const, Complex.real_smul, integral_const_mul, ← paperMeasure_eq_volume] at he
  rw [slotMass, div_mul_eq_mul_div, eq_div_iff paperMass_ne_zero, mul_comm]
  exact he.trans (mul_comm _ _)

/-- Any continuous test has the same leading integral as its restriction
to the diagonal averaged against Haar measure. -/
theorem tendsto_slot_test_sub (hΓ : Γ.Admissible) (hv : 2 ≤ Γ.vertices.card)
    (a : Slot m) {F : (Slot m → T4) → ℂ} (hF : Continuous F) :
    Tendsto (fun ε => (↑|Real.log ε| : ℂ)⁻¹ ^ (Γ.vertices.card - 1) *
      ((∫ w, F w * slotWeightFn Γ ρ ε w) -
        slotMass Γ ρ ε * ∫ z, F (fun _ => z) ∂paperMeasure)) (𝓝[>] 0) (𝓝 0) := by
  have : Nonempty (Slot m) := ⟨a⟩
  let f := fun z : T4 => F (fun _ => z)
  have hf : Continuous f := by unfold f; fun_prop
  have hG : Continuous (fun w : Slot m → T4 => F w - f (w a)) := by fun_prop
  refine (tendsto_diagonal_error Γ ρ hΓ hv hG (fun z => sub_self _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le zero_lt_one] with ε hε hε1
  have hi := integrable_slotWeightFn Γ ρ hΓ hε hε1
  have hint {G : (Slot m → T4) → ℂ} (hG : Continuous G) :
      Integrable fun w => G w * slotWeightFn Γ ρ ε w := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    exact hi.bdd_mul hG.aestronglyMeasurable (.of_forall fun w => hM w (Set.mem_univ _))
  simp_rw [sub_mul]
  rw [integral_sub (hint hF) (hint (G := fun w => f (w a)) (hf.comp (continuous_apply a))),
    integral_slot_marginal Γ ρ a hi hf]

variable {a b : ℕ} (D : ChainDiagram (twoChains a b))

/-- The only remaining scalar limit in LB1 for diagrams with at least two pairs. -/
def scaledMass (ε : ℝ) : ℂ :=
  (↑|Real.log ε| : ℂ)⁻¹ ^ ((a + b) / 2 - 1) * slotMass D ρ ε

def leadingMass : ℂ :=
  (((1 / (8 * Real.pi ^ 2)) ^ ((a + b) / 2 - 1) /
    ((a + b) / 2 - 1).factorial : ℝ) : ℂ) * (D.bubbleHistories : ℂ)

theorem tendsto_scaledDiagram_sub_mass (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : D.Admissible)
    (hv : 2 ≤ D.vertices.card) (u v : Z4 × Z4) :
    Tendsto (fun ε => scaledDiagram ρ u v D ε -
      scaledMass ρ D ε * fourPointHCoeff u.1 u.2 v.1 v.2) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ j, 1 ≤ twoChains a b j := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have ht := tendsto_slot_test_sub D ρ hd hv (startSlot hm 0) (continuous_boundaryModes hm ![u, v])
  simp only [card_twoChain_vertices, integral_boundaryModes_diagonal] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [scaledDiagram, scaledMass, diagramValue_eq_volume D hm _ ρ hε hd, mul_sub, mul_assoc]
  rfl

theorem tendsto_scaledDiagram_of_mass (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : D.Admissible)
    (hv : 2 ≤ D.vertices.card)
    (h : Tendsto (scaledMass ρ D) (𝓝[>] 0) (𝓝 (leadingMass D))) (u v : Z4 × Z4) :
    Tendsto (scaledDiagram ρ u v D) (𝓝[>] 0) (𝓝 (leadingTerm u v D)) := by
  have ht := (tendsto_scaledDiagram_sub_mass ρ D ha hb hd hv u v).add
    (h.mul_const (fourPointHCoeff u.1 u.2 v.1 v.2))
  simpa only [leadingMass, leadingTerm, sub_add_cancel, zero_add] using ht

end

end Anderson4D.Prop36
