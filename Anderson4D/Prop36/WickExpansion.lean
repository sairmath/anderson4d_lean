module

public import Anderson4D.Prop36.BlockIntegral
public import Anderson4D.Prop36.PairBlocks
public import Anderson4D.Prop36.Moment

@[expose] public section

/-!
# The exact Wick subtraction on chain diagrams

Each raw pair moment allows both connected and disconnected diagrams.
Consequently the coefficient in the Wick sum counts *all* compatible
full pairings of chains. The count is one on admissible diagrams that
split into pairs. Diagrams containing isolated chains need not have
multiplicity one.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory

variable {r : ℕ} {m : Fin r → ℕ}

namespace ChainDiagram

/-- Number of full chain pairings compatible with all cross edges. -/
def wickCount (Γ : ChainDiagram m) : ℕ :=
  ((Finset.univ.filter fun κ : PartialPairing (Fin r) => κ.IsFull).filter Γ.Respects).card

theorem wickCount_eq_one {Γ : ChainDiagram m} (h : Γ.Admissible) (hm : ∀ i, 1 ≤ m i)
    {κ : PartialPairing (Fin r)} (hk : κ.IsFull) (hc : Γ.Respects κ) : Γ.wickCount = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨κ, ?_⟩
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hp => respects_unique h hm hp.2 hc, fun he => he ▸ ⟨hk, hc⟩⟩

end ChainDiagram

variable (M : NoiseModel) (ρ : SmoothCutoff) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
  (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)

include hε in
open scoped Classical in
theorem ChainBlocks.prod_moment {B : Type} [Fintype B] (P : ChainBlocks r B) :
    (∏ b, ∫ ω, ∏ i, pmCoeff M ρ lam ε (m (P.idx b i))
      (modes (P.idx b i)).1 (modes (P.idx b i)).2 ω) =
    (lamEps lam ε : ℂ) ^ (∑ j, m j) *
      ∑ Γ : ChainDiagram m, if P.Closed Γ then diagramValue ρ ε m modes Γ else 0 := by
  have h (b : B) := integral_prod_pmCoeff M ρ lam hε (m ∘ P.idx b) (modes ∘ P.idx b)
  change (∏ b, ∫ ω, ∏ i, pmCoeff M ρ lam ε ((m ∘ P.idx b) i)
    ((modes ∘ P.idx b) i).1 ((modes ∘ P.idx b) i).2 ω) = _
  simp_rw [h]
  rw [Finset.prod_mul_distrib, P.prod_sum_diagramValue ρ ε modes m,
    Finset.prod_pow_eq_pow_sum, ← Equiv.sum_comp P.enum m, Fintype.sum_sigma]
  rfl

include hε in
theorem prod_pair_moment {κ : PartialPairing (Fin r)} (hk : κ.IsFull) :
    (∏ i ∈ κ.pairSupport.filter (fun i => i < κ i),
      ∫ ω, pmCoeff M ρ lam ε (m i) (modes i).1 (modes i).2 ω *
        pmCoeff M ρ lam ε (m (κ i)) (modes (κ i)).1 (modes (κ i)).2 ω) =
    (lamEps lam ε : ℂ) ^ (∑ j, m j) *
      ∑ Γ : ChainDiagram m, if Γ.Respects κ then diagramValue ρ ε m modes Γ else 0 := by
  have he := ChainBlocks.prod_moment M ρ lam hε m modes (ChainBlocks.pairs hk)
  simp only [ChainBlocks.closed_pairs_iff] at he
  rw [← he, Finset.prod_subtype _ (fun _ => Iff.rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards with ω
  exact (Fin.prod_univ_two (fun j => pmCoeff M ρ lam ε
    (m ((ChainBlocks.pairs hk).idx i j)) (modes ((ChainBlocks.pairs hk).idx i j)).1
    (modes ((ChainBlocks.pairs hk).idx i j)).2 ω)).symm

include hε in
theorem prop36WickSum_eq_diagrams (family : Fin r → (Z4 × Z4) × ℕ) :
    prop36WickSum M ρ lam ε family =
      (lamEps lam ε : ℂ) ^ (∑ j, (family j).2) *
        ∑ Γ : ChainDiagram (fun i => (family i).2),
          (Γ.wickCount : ℂ) * diagramValue ρ ε _ (fun i => (family i).1) Γ := by
  let n := fun i => (family i).2
  let u := fun i => (family i).1
  unfold prop36WickSum
  trans ∑ κ ∈ Finset.univ.filter (fun κ : PartialPairing (Fin r) => κ.IsFull),
    (lamEps lam ε : ℂ) ^ (∑ j, n j) *
      ∑ Γ : ChainDiagram n, if Γ.Respects κ then diagramValue ρ ε n u Γ else 0
  · exact Finset.sum_congr rfl fun _ hk => prod_pair_moment M ρ lam hε n u
      (Finset.mem_filter.mp hk).2
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro Γ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- One normalized term in the moment expansion. -/
def normalizedDiagram (ρ : SmoothCutoff) (lam : ℝ) {r : ℕ} {m : Fin r → ℕ}
    (modes : Fin r → Z4 × Z4) (Γ : ChainDiagram m) (ε : ℝ) : ℂ :=
  (lamEps lam ε : ℂ)⁻¹ ^ r * ((lamEps lam ε : ℂ) ^ (∑ j, m j) *
    diagramValue ρ ε m modes Γ)

include hε in
theorem wick_subtraction (family : Fin r → (Z4 × Z4) × ℕ) :
    (lamEps lam ε : ℂ)⁻¹ ^ r *
      ((∫ ω, ∏ j, pmCoeff M ρ lam ε (family j).2
        (family j).1.1 (family j).1.2 ω) - prop36WickSum M ρ lam ε family) =
    ∑ Γ : ChainDiagram (fun i => (family i).2),
      (1 - (Γ.wickCount : ℂ)) * normalizedDiagram ρ lam (fun i => (family i).1) Γ ε := by
  have h := integral_prod_pmCoeff M ρ lam hε (fun i => (family i).2) (fun i => (family i).1)
  rw [h, prop36WickSum_eq_diagrams M ρ lam hε, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Γ _
  unfold normalizedDiagram
  ring

end

end Anderson4D.Prop36
