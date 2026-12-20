module

public import Anderson4D.Prop36.Diagram
public import Anderson4D.DetParametrix.Core.Kernels

@[expose] public section

/-!
# Admissible slot integrals for Proposition 3.6

For chain lengths `m`, modes `(αⱼ, βⱼ)` and diagram `Γ`, integrate in the order
`∫ x, ∫ y, ∫ v` with the three products of `paperMeasure` on chains, chains and slots.
The integrand is

`(∏ j, charT4 αⱼ xⱼ * charT4 βⱼ yⱼ * ↑(∏ e, greenFn (tⱼ[e] - tⱼ[e+1]))) *
 ∏ s ∈ Γ.vertices, ↑(ρ.etaEpsT4 ε (v s - v (Γ.partner s)))`,

where `tⱼ = assemble xⱼ yⱼ (fun i => v ⟨j,i⟩)`. The chain includes both exterior
edges. Each covariance is counted once, oriented from the smaller slot.
There is no coupling factor. The moment expansion supplies `lamEps lam ε ^ (∑ j, m j)`.

`eq_slotIntegral_of_extract_nil` rewrites the moment expansion into this form.
It takes the internal pairings and cross representatives as parameters so it
can be used independently of the construction of the moment expansion.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

noncomputable section

open MeasureTheory Finset

variable {r : ℕ} {m : Fin r → ℕ}

/-- Product along the whole path from `x` through `v` to `y`. -/
def pathGreen {n : ℕ} (x y : T4) (v : Fin n → T4) : ℝ :=
  ∏ e : Fin (n + 1), greenFn (assemble x y v e.castSucc - assemble x y v e.succ)

/-- The unrenormalized slot integral, used for admissible diagrams. -/
def slotIntegral (ρ : SmoothCutoff) (ε : ℝ) (m : Fin r → ℕ) (modes : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) : ℂ :=
  ∫ x : Fin r → T4, ∫ y : Fin r → T4, ∫ v : Slot m → T4,
    (∏ j, charT4 (modes j).1 (x j) * charT4 (modes j).2 (y j) *
      (pathGreen (x j) (y j) (fun i => v ⟨j, i⟩) : ℂ)) *
    ∏ s ∈ Γ.vertices, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ)
    ∂(Measure.pi fun _ => paperMeasure) ∂(Measure.pi fun _ => paperMeasure)
    ∂(Measure.pi fun _ => paperMeasure)

lemma slot_mem_vertices_iff (Γ : ChainDiagram m) (s : Slot m) :
    s ∈ Γ.vertices ↔ ChainDiagram.slotKey s ≤ ChainDiagram.slotKey (Γ.partner s) := by
  rw [ChainDiagram.vertices, mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    unfold ChainDiagram.vertex
    split
    · assumption
    · rw [Γ.partner_partner]
      exact le_of_not_ge (by assumption)
  · exact fun hs => ⟨s, mem_univ _, ite_eq_left hs⟩

/-- Internal pairs of the chain expansion give exactly the same-chain vertices. -/
lemma sameChain_vertices (Γ : ChainDiagram m) (κ : ∀ j, PartialPairing (Fin (m j)))
    (hk : ∀ j i k, Γ.partner ⟨j, i⟩ = ⟨j, k⟩ ↔ κ j i = k ∧ i ≠ k) :
    Γ.vertices.filter (fun s => s.1 = (Γ.partner s).1) =
      univ.sigma (fun j => (κ j).pairSupport.filter fun i => i < κ j i) := by
  ext ⟨j, i⟩
  simp only [mem_filter, mem_sigma, mem_univ, true_and, PartialPairing.mem_pairSupport,
    slot_mem_vertices_iff]
  constructor
  · rintro ⟨hle, he⟩
    obtain ⟨k, hpair⟩ : ∃ k, Γ.partner ⟨j, i⟩ = ⟨j, k⟩ := by
      revert he
      cases Γ.partner ⟨j, i⟩ with
      | mk j' k =>
        intro he
        change j = j' at he
        subst j'
        exact ⟨k, rfl⟩
    obtain ⟨heq, hne⟩ := (hk j i k).mp hpair
    rw [hpair] at hle
    rw [heq]
    refine ⟨hne.symm, lt_of_le_of_ne ?_ hne⟩
    simpa [ChainDiagram.slotKey, Prod.Lex.toLex_le_toLex] using hle
  · rintro ⟨hne, hlt⟩
    rw [(hk j i _).mpr ⟨rfl, hne.symm⟩]
    exact ⟨(Prod.Lex.toLex_le_toLex).mpr (.inr ⟨rfl, hlt.le⟩), rfl⟩

/-- The expansion integrand with empty extractions, including all character factors.
No change of integration order or almost-everywhere convention is needed. -/
theorem eq_slotIntegral_of_extract_nil
    (ρ : SmoothCutoff) (ε : ℝ) (modes : Fin r → Z4 × Z4)
    (Γ : ChainDiagram m) (κ : ∀ j, PartialPairing (Fin (m j))) (C : Finset (Slot m))
    (hk : ∀ j i k, Γ.partner ⟨j, i⟩ = ⟨j, k⟩ ↔ κ j i = k ∧ i ≠ k)
    (hc : C = Γ.vertices.filter (fun s => s.1 ≠ (Γ.partner s).1))
    (he : ∀ j, extract (κ j) = []) :
    (∫ x : Fin r → T4, ∫ y : Fin r → T4, ∫ v : Slot m → T4,
      (∏ j, charT4 (modes j).1 (x j) * charT4 (modes j).2 (y j) *
          (detIntegrand ρ ε (m j) (κ j)
            (assemble (x j) (y j) (fun i => v ⟨j, i⟩)) : ℂ)) *
        ∏ s ∈ C, (ρ.etaEpsT4 ε (v s - v (Γ.partner s)) : ℂ)
      ∂(Measure.pi fun _ => paperMeasure) ∂(Measure.pi fun _ => paperMeasure)
      ∂(Measure.pi fun _ => paperMeasure)) = slotIntegral ρ ε m modes Γ := by
  subst C
  unfold slotIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← prod_filter_mul_prod_filter_not Γ.vertices (fun s => s.1 = (Γ.partner s).1),
    sameChain_vertices Γ κ hk, prod_sigma, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp only [detIntegrand, he, List.map_nil, List.not_mem_nil, ↓reduceIte, List.prod_nil,
    mul_one, assemble_varIdx, Complex.ofReal_mul, Complex.ofReal_prod, pathGreen, ← mul_assoc]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [(hk j i _).mpr ⟨rfl, (mem_filter.mp hi).2.ne⟩]

end

end Anderson4D.Prop36
