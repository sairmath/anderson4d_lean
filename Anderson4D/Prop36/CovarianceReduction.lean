module

public import Anderson4D.Prop36.Moment
public import Anderson4D.Continuum.LogAsymptotics

@[expose] public section

/-!
# Reduction of C4 to the two classes of diagram limits

Remove the coupling entirely from the analytic problem. At total order
`2v` the spatial integral is divided by `|log ε|^(v-1)`. The leading
constant for each admissible diagram is its history count times
`(8π²)^{-(v-1)} / (v-1)!`. At odd total order the covariance vanishes
identically at every positive scale.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology

theorem ChainDiagram.even_sum {r : ℕ} {m : Fin r → ℕ} (Γ : ChainDiagram m) :
    Even (∑ j, m j) := by
  let π : PartialPairing (Slot m) := ⟨Γ.partner, Γ.partner_partner⟩
  have h : π.IsFull := Γ.partner_ne
  simpa only [Slot, Fintype.card_sigma, Fintype.card_fin] using h.even_card

theorem integral_prod_pmCoeff_eq_zero_of_not_even
    (M : NoiseModel) (ρ : SmoothCutoff) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    {r : ℕ} (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4) (hodd : ¬ Even (∑ j, m j)) :
    (∫ ω, ∏ j, pmCoeff M ρ lam ε (m j) (modes j).1 (modes j).2 ω) = 0 := by
  let : IsEmpty (ChainDiagram m) := ⟨fun Γ => hodd Γ.even_sum⟩
  rw [integral_prod_pmCoeff M ρ lam hε m modes]
  simp

variable {M : NoiseModel} {ρ : SmoothCutoff} {lam : ℝ} {a b : ℕ}
  (u v : Z4 × Z4)

private theorem two_sum (a b : ℕ) : ∑ j, twoChains a b j = a + b := by
  simp [twoChains, Fin.sum_univ_two]

/-- A spatial diagram with its expected logarithmic growth divided out. -/
def scaledDiagram (ρ : SmoothCutoff) (u v : Z4 × Z4)
    (Γ : ChainDiagram (twoChains a b)) (ε : ℝ) : ℂ :=
  ((↑|Real.log ε| : ℂ)⁻¹) ^ ((a + b) / 2 - 1) *
    diagramValue ρ ε (twoChains a b) ![u, v] Γ

/-- The universal shell factor times the number of merge histories. -/
def leadingTerm (u v : Z4 × Z4) (Γ : ChainDiagram (twoChains a b)) : ℂ :=
  (((1 / (8 * Real.pi ^ 2)) ^ ((a + b) / 2 - 1) /
    ((a + b) / 2 - 1).factorial : ℝ) : ℂ) *
    (Γ.bubbleHistories : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2

private theorem normalized_pair (M : NoiseModel) (ρ : SmoothCutoff)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 0 < lam) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (lamEps lam ε : ℂ)⁻¹ ^ 2 *
        (∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω) =
      ((lam ^ 2 : ℝ) : ℂ) ^ ((a + b) / 2 - 1) *
        ∑ Γ : ChainDiagram (twoChains a b), scaledDiagram ρ u v Γ ε := by
  filter_upwards [eventually_lamEps_ne_zero hlam, self_mem_nhdsWithin] with ε hne hε
  have he := integral_prod_pmCoeff M ρ lam hε (twoChains a b) ![u, v]
  rw [two_sum] at he
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  change (∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω) = _ at he
  rw [he, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Γ _
  have ht := Γ.even_sum
  rw [two_sum] at ht
  obtain ⟨n, hn⟩ := ht
  have hexp : a + b = 2 + 2 * ((a + b) / 2 - 1) := by omega
  have hnz : (lamEps lam ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hs : (lamEps lam ε : ℂ) ^ 2 = ((lam ^ 2 : ℝ) : ℂ) * (↑|Real.log ε| : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, lamEps, div_pow, Real.sq_sqrt (abs_nonneg _),
      Complex.ofReal_div, div_eq_mul_inv]
  have hp := congrArg (fun k : ℕ => (lamEps lam ε : ℂ) ^ k) hexp
  rw [hp, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hnz),
    one_mul, hs, mul_pow, scaledDiagram, mul_assoc]

private theorem sum_leadingTerm (ha : 1 ≤ a) (hb : 1 ≤ b) (lam : ℝ) :
    ((lam ^ 2 : ℝ) : ℂ) ^ ((a + b) / 2 - 1) *
      (∑ Γ : ChainDiagram (twoChains a b), if Γ.Admissible then leadingTerm u v Γ else 0) =
      (coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2 := by
  by_cases he : Even (a + b)
  · rw [coeffTable, ite_eq_left ⟨ha, hb, he⟩, twoChainHistorySum]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Γ _
    by_cases hadm : Γ.Admissible
    · unfold leadingTerm
      simp only [hadm, ite_true]
      push_cast
      simp only [div_pow]
      ring
    · simp [hadm]
  · let : IsEmpty (ChainDiagram (twoChains a b)) :=
      ⟨fun Γ => he ((two_sum a b) ▸ Γ.even_sum)⟩
    simp [coeffTable, he]

/-- After the admissible limits are known, the exact remaining C4
condition is decay of the sum over diagrams with extractions. -/
theorem covariance_iff_extracted_sum (M : NoiseModel) (hlam : 0 < lam)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hgood : ∀ Γ : ChainDiagram (twoChains a b), Γ.Admissible →
      Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ))) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) ↔
    Tendsto (fun ε => ∑ Γ ∈ Finset.univ.filter
      (fun Γ : ChainDiagram (twoChains a b) => ¬ Γ.Admissible), scaledDiagram ρ u v Γ ε)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℂ := ((lam ^ 2 : ℝ) : ℂ) ^ ((a + b) / 2 - 1)
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  let S := Finset.univ.filter (fun Γ : ChainDiagram (twoChains a b) => Γ.Admissible)
  have ht : Tendsto (fun ε => ∑ Γ ∈ S, scaledDiagram ρ u v Γ ε)
      (𝓝[>] 0) (𝓝 (∑ Γ ∈ S, leadingTerm u v Γ)) :=
    tendsto_finsetSum _ fun Γ hΓ => hgood Γ (Finset.mem_filter.mp hΓ).2
  have he (ε : ℝ) := Finset.sum_filter_add_sum_filter_not Finset.univ
    ChainDiagram.Admissible (fun Γ : ChainDiagram (twoChains a b) => scaledDiagram ρ u v Γ ε)
  rw [← sum_leadingTerm u v ha hb lam, ← Finset.sum_filter]
  constructor
  · intro h
    have ht' : Tendsto (fun ε => c * ∑ Γ : ChainDiagram (twoChains a b), scaledDiagram ρ u v Γ ε)
        (𝓝[>] 0) (𝓝 (c * ∑ Γ ∈ S, leadingTerm u v Γ)) :=
      h.congr' (normalized_pair u v M ρ ha hb hlam)
    have hs := (ht'.const_mul c⁻¹).sub ht
    simp only [inv_mul_cancel_left₀ hc] at hs
    rw [sub_self] at hs
    exact hs.congr' (Eventually.of_forall fun ε => sub_eq_iff_eq_add'.mpr (he ε).symm)
  · intro h
    have hs := (ht.add h).const_mul c
    rw [add_zero] at hs
    refine hs.congr' ?_
    filter_upwards [normalized_pair u v M ρ ha hb hlam] with ε hε
    exact (congrArg (c * ·) (he ε)).trans hε.symm

/-- C4 at fixed orders and modes from the leading limits for admissible
diagrams and the vanishing limits for diagrams with extractions. -/
theorem covariance_of_diagram_limits (M : NoiseModel) (hlam : 0 < lam)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hgood : ∀ Γ : ChainDiagram (twoChains a b), Γ.Admissible →
      Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 (leadingTerm u v Γ)))
    (hbad : ∀ Γ : ChainDiagram (twoChains a b), ¬ Γ.Admissible →
      Tendsto (scaledDiagram ρ u v Γ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) := by
  apply (covariance_iff_extracted_sum u v M hlam ha hb hgood).mpr
  let S := Finset.univ.filter (fun Γ : ChainDiagram (twoChains a b) => ¬ Γ.Admissible)
  have hs : Tendsto (fun ε => ∑ Γ ∈ S, scaledDiagram ρ u v Γ ε)
      (𝓝[>] 0) (𝓝 (∑ _ ∈ S, (0 : ℂ))) :=
    tendsto_finsetSum _ fun Γ hΓ => hbad Γ (Finset.mem_filter.mp hΓ).2
  rwa [Finset.sum_const_zero] at hs

theorem covariance_of_not_even (M : NoiseModel) (ρ : SmoothCutoff) (hlam : 0 < lam)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : ¬ Even (a + b)) :
    Tendsto (fun ε => (lamEps lam ε : ℂ)⁻¹ ^ 2 *
      ∫ ω, pmCoeff M ρ lam ε a u.1 u.2 ω * pmCoeff M ρ lam ε b v.1 v.2 ω)
      (𝓝[>] 0) (𝓝 ((coeffTable lam a b : ℂ) * fourPointHCoeff u.1 u.2 v.1 v.2)) := by
  have h (Γ : ChainDiagram (twoChains a b)) : False := ho ((two_sum a b) ▸ Γ.even_sum)
  exact covariance_of_diagram_limits u v M hlam ha hb
    (fun Γ _ => (h Γ).elim) (fun Γ _ => (h Γ).elim)

end

end Anderson4D.Prop36
