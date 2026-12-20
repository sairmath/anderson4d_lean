module

public import Anderson4D.Prop36.Asymp.LabelLimit

@[expose] public section

/-!
# Independent radial coordinates for the leading model

Take one displacement per merge, with increasing radii and dyadic gaps
at least Δ away from both endpoints and between scales. The product of
squared poles has integral equal to the ordered-label count times the
single-shell mass to the number of merges. The normalized limit is the
universal constant for a single ranked history.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Filter Topology Real

variable {s N Δ : ℕ}

/-- Compressed labels, in order from largest radius to smallest. -/
abbrev ShellRanks (s N Δ : ℕ) :=
  {f : Fin s → Fin (N - (s + 1) * Δ) // StrictMono f}

/-- Actual dyadic label of the i-th merge, in order from smallest radius to largest. -/
def mergeLevel (f : ShellRanks s N Δ) (i : Fin s) : ℕ :=
  (f.val i.rev).val + (i.rev.val + 1) * Δ

lemma mergeLevel_bounds (f : ShellRanks s N Δ) (i : Fin s) :
    Δ ≤ mergeLevel f i ∧ mergeLevel f i + Δ < N := by
  have h := (f.val i.rev).isLt
  have h1 := Nat.mul_le_mul_right Δ (show 1 ≤ i.rev.val + 1 by omega)
  have h2 := Nat.mul_le_mul_right Δ (show i.rev.val + 1 ≤ s from i.rev.isLt)
  have h3 : (s + 1) * Δ = s * Δ + Δ := by ring
  unfold mergeLevel
  rw [one_mul] at h1
  omega

lemma mergeLevel_gap (f : ShellRanks s N Δ) {i j : Fin s} (h : i < j) :
    mergeLevel f j + Δ < mergeLevel f i := by
  have hr : j.rev < i.rev := Fin.rev_lt_rev.mpr h
  have hm : (f.val j.rev).val < (f.val i.rev).val := f.property hr
  have hh := Nat.mul_le_mul_right Δ (show j.rev.val + 1 + 1 ≤ i.rev.val + 1 by omega)
  rw [Nat.add_mul, one_mul] at hh
  unfold mergeLevel
  omega

def poleShell (k : ℕ) : Set T4 := shell (scale (k + 1)) (scale k)

lemma measurableSet_poleShell (k : ℕ) : MeasurableSet (poleShell k) := measurableSet_torusShell _ _

lemma integral_poleShell {k : ℕ} (hk : 0 < k) :
    ∫ z in poleShell k, pole z ^ 2 ∂paperMeasure = log 2 / (8 * π ^ 2) := by
  have hs : scale k < π :=
    (scale_anti (show 1 ≤ k from hk)).trans_lt (by unfold scale; nlinarith [pi_pos])
  rw [poleShell, integral_shell_pole_sq (scale_pos _) (scale_anti (Nat.le_succ _)) hs,
    scale_succ, div_div_eq_mul_div, mul_div_cancel_left₀ _ (scale_pos k).ne']

def shellBox (f : ShellRanks s N Δ) : Set (Fin s → T4) :=
  {z | ∀ i, z i ∈ poleShell (mergeLevel f i)}

lemma measurableSet_shellBox (f : ShellRanks s N Δ) : MeasurableSet (shellBox f) := by
  refine measurableSet_setOfPred.mpr (Measurable.forall fun i => ?_)
  exact measurableSet_setOfPred.mp ((measurable_pi_apply i) (measurableSet_poleShell _))

lemma shellBox_unique {f g : ShellRanks s N Δ} {z : Fin s → T4}
    (hf : z ∈ shellBox f) (hg : z ∈ shellBox g) : f = g := by
  have he (i : Fin s) : mergeLevel f i = mergeLevel g i := by
    rcases lt_trichotomy (mergeLevel f i) (mergeLevel g i) with h | h | h
    · exact ((hf i).1.not_ge ((hg i).2.trans (scale_anti h))).elim
    · exact h
    · exact ((hg i).1.not_ge ((hf i).2.trans (scale_anti h))).elim
  apply Subtype.ext
  funext i
  have h := he i.rev
  simp only [mergeLevel, Fin.rev_rev, Nat.add_right_cancel_iff] at h
  exact Fin.ext h

def squaredPoles (z : Fin s → T4) : ℝ := ∏ i, pole (z i) ^ 2

abbrev displacementMeasure (s : ℕ) := Measure.pi fun _ : Fin s => paperMeasure

private lemma box_indicator (f : ShellRanks s N Δ) :
    (shellBox f).indicator squaredPoles = fun z =>
      ∏ i, (poleShell (mergeLevel f i)).indicator (fun x => pole x ^ 2) (z i) := by
  funext z
  by_cases hz : z ∈ shellBox f
  · rw [Set.indicator_of_mem hz]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i) (fun x => pole x ^ 2)).symm
  · rw [Set.indicator_of_notMem hz]
    obtain ⟨i, hi⟩ := not_forall.mp hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma integrableOn_shellBox (f : ShellRanks s N Δ) :
    IntegrableOn squaredPoles (shellBox f) (displacementMeasure s) := by
  rw [← integrable_indicator_iff (measurableSet_shellBox f), box_indicator]
  exact Integrable.fintype_prod (μ := fun _ => paperMeasure)
    (f := fun i => (poleShell (mergeLevel f i)).indicator (fun x => pole x ^ 2)) fun _ =>
      (integrableOn_shell_pole_sq (scale_pos _)).integrable_indicator (measurableSet_poleShell _)

theorem integral_shellBox (f : ShellRanks s N Δ) (hΔ : 0 < Δ) :
    ∫ z in shellBox f, squaredPoles z ∂displacementMeasure s = (log 2 / (8 * π ^ 2)) ^ s := by
  rw [← integral_indicator (measurableSet_shellBox f), box_indicator,
    integral_fintype_prod_eq_prod (μ := fun _ => paperMeasure)
      (fun i => (poleShell (mergeLevel f i)).indicator (fun x => pole x ^ 2))]
  have he (i : Fin s) : 0 < mergeLevel f i := hΔ.trans_le (mergeLevel_bounds f i).1
  simp only [integral_indicator (measurableSet_poleShell _), integral_poleShell (he _),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The disjoint union of ordered boxes. -/
def shellModel (s N Δ : ℕ) := ⋃ f : ShellRanks s N Δ, shellBox f

theorem integral_shellModel (s N : ℕ) (hΔ : 0 < Δ) :
    ∫ z in shellModel s N Δ, squaredPoles z ∂displacementMeasure s =
      ((N - (s + 1) * Δ).choose s : ℝ) * (log 2 / (8 * π ^ 2)) ^ s := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ShellRanks s N Δ)) :
      Set (ShellRanks s N Δ)) shellBox :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ hf hg => hne (shellBox_unique hf hg)
  have h := integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_shellBox _) hd
    (fun _ _ => integrableOn_shellBox _)
  simpa only [Finset.mem_univ, Set.iUnion_true, integral_shellBox _ hΔ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ShellRanks, card_strictMono_fin, shellModel] using h

theorem tendsto_shellModel {A : ℝ} (hA : 0 < A) (s : ℕ) (hΔ : 0 < Δ) :
    Tendsto (fun ε => (∫ z in shellModel s (etaCut A ε) Δ,
        squaredPoles z ∂displacementMeasure s) / |log ε| ^ s)
      (𝓝[>] 0) (𝓝 ((1 / (8 * π ^ 2)) ^ s / s.factorial)) := by
  have ht := (tendsto_choose_levels hA s ((s + 1) * Δ)).mul_const ((log 2 / (8 * π ^ 2)) ^ s)
  rw [div_mul_eq_mul_div, ← mul_pow, one_div, ← mul_div_assoc,
    inv_mul_cancel₀ (log_pos one_lt_two).ne'] at ht
  refine ht.congr' ?_
  filter_upwards with ε
  rw [integral_shellModel s _ hΔ, div_mul_eq_mul_div]

end

end Anderson4D.Prop36
