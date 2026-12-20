module

public import Mathlib

/-!
# Deng–Shen, Theorem 1.1 for finite families of Fourier modes

On the four-dimensional torus take white noise and a smooth symmetric mollifier.
For sufficiently small λ > 0, use coupling λ / √|log ε| and subtract the explicit
pairing counterterm from the potential. As ε decreases to zero, the difference
between the resolvent and the free Green operator, divided by the coupling,
converges in law on every finite list of Fourier modes to a centered Gaussian.

The last section gives the quantifiers and Gaussian covariance. The preceding
sections specify the random variable, including the value on singular samples.
Integrals and infinite sums use Mathlib's convention of zero off their domains
of integrability and summability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.proofsInPublic true

namespace Anderson4D
noncomputable section

open MeasureTheory ProbabilityTheory ComplexConjugate
open scoped ENNReal InnerProductSpace Topology

/-! ## Geometry, mollification and white noise -/

/-- Spatial dimension. -/
abbrev dim : ℕ := 4

/-- Integer Fourier lattice. -/
abbrev Z4 := Fin dim → ℤ

/-- Real coordinates with the maximum norm. -/
abbrev R4 := Fin dim → ℝ

/-- Invariance under coordinate permutations and independent sign changes. -/
structure MemEClassR4 (f : R4 → ℝ) : Prop where
  perm_invariant : ∀ (σ : Equiv.Perm (Fin dim)) (x : R4), f (x ∘ σ) = f x
  even_coord : ∀ (i : Fin dim) (x : R4), f (Function.update x i (-(x i))) = f x

/-- Smooth nonnegative mollifier of mass one with an explicit support bound. -/
structure SmoothCutoff where
  toFun : R4 → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ∀ n : ℕ, ContDiff ℝ n toFun
  nonneg : ∀ x, 0 ≤ toFun x
  support_subset : Function.support toFun ⊆ Metric.ball 0 radius
  memE : MemEClassR4 toFun
  integral_one : ∫ x, toFun x = 1

instance : CoeFun SmoothCutoff (fun _ => R4 → ℝ) := ⟨SmoothCutoff.toFun⟩

/-- Fourier white noise on a probability space. Every real linear combination of finitely
many real and imaginary parts is centered Gaussian. Opposite frequencies are conjugates. -/
structure NoiseModel where
  Ω : Type
  /-- Measure structure (volume = the probability measure `ℙ`). -/
  [measureSpace : MeasureSpace Ω]
  [isProb : IsProbabilityMeasure (volume : Measure Ω)]
  /-- Complex Fourier coefficients of the noise. -/
  g : Z4 → Ω → ℂ
  measurable_g : ∀ k, Measurable (g k)
  /-- Reality of the noise: `g_{-k} = conj (g k)` pointwise. -/
  reality : ∀ k ω, g (-k) ω = conj (g k ω)
  /-- Covariance identity `E[g_k g_l] = 1_{k = -l}` (DESIGN §5.1). -/
  cov_pair : ∀ k l : Z4, ∫ ω, g k ω * g l ω = if k = -l then 1 else 0
  /-- Covariance identity `E[g_k conj (g_l)] = 1_{k = l}`. -/
  cov_conj : ∀ k l : Z4, ∫ ω, g k ω * conj (g l ω) = if k = l then 1 else 0
  /-- Joint (centered) Gaussianity, via real one-dimensional linear
  combinations: every finite real linear combination of real and
  imaginary parts is a centered real Gaussian. -/
  gaussian_lincomb : ∀ (s : Finset Z4) (a b : Z4 → ℝ), ∃ v : NNReal,
    Measure.map (fun ω => ∑ k ∈ s, (a k * (g k ω).re + b k * (g k ω).im))
      (volume : Measure Ω) = gaussianReal 0 v

attribute [instance] NoiseModel.measureSpace NoiseModel.isProb

/-- Involution of the slot indices. Fixed points are unpaired. -/
structure PartialPairing (ι : Type*) where
  /-- The underlying involutive map. -/
  toFun : ι → ι
  /-- The map is an involution. -/
  involutive : Function.Involutive toFun

namespace PartialPairing

variable {ι : Type*}
set_option backward.proofsInPublic false in
instance : FunLike (PartialPairing ι) ι ι where
  coe := PartialPairing.toFun
  coe_injective := fun κ₁ κ₂ h => by cases κ₁; cases κ₂; congr

/-- Indices in two-cycles. Both endpoints are included. -/
def pairSupport [Fintype ι] [DecidableEq ι] (κ : PartialPairing ι) : Finset ι :=
  Finset.univ.filter fun i => κ i ≠ i

/-- A full pairing has no fixed point. -/
def IsFull (κ : PartialPairing ι) : Prop := ∀ i, κ i ≠ i

instance [Fintype ι] [DecidableEq ι] : DecidablePred (IsFull (ι := ι)) := fun κ =>
  decidable_of_iff (∀ i, κ i ≠ i) Iff.rfl

/-- A partial pairing is the same data as an involutive self-map. -/
def equivInvolutive : PartialPairing ι ≃ {f : ι → ι // Function.Involutive f} where
  toFun κ := ⟨κ.toFun, κ.involutive⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (Function.Involutive : (α → α) → Prop) := fun f =>
  decidable_of_iff (∀ x, f (f x) = x) Iff.rfl

instance [Fintype ι] [DecidableEq ι] : Fintype (PartialPairing ι) :=
  Fintype.ofEquiv _ equivInvolutive.symm

end PartialPairing

namespace Palomar

/-- Product of four circles of circumference 2π. -/
abbrev T4 := Fin dim → AddCircle (2 * Real.pi)

scoped instance twoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Character exp(i k·x). -/
def charT4 (k : Z4) (x : T4) : ℂ := ∏ i, AddCircle.fourier (k i) (x i)

@[simp] lemma charT4_zero (x : T4) : charT4 0 x = 1 := by simp [charT4]

/-- Haar measure of mass one. -/
def haarT4 : Measure T4 := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure haarT4 := by
  unfold haarT4; infer_instance

/-- Lebesgue measure of mass (2π)⁴ on the torus. -/
def paperMeasure : Measure T4 :=
  (ENNReal.ofReal ((2 * Real.pi) ^ (dim : ℕ))) • haarT4

/-- Euclidean Fourier transform with phase −i x·ξ and no prefactor. -/
abbrev fourierR4 (f : R4 → ℝ) (ξ : R4) : ℂ :=
  ∫ x : R4, Complex.exp (-Complex.I * (∑ i, x i * ξ i)) * (f x : ℂ)

namespace SmoothCutoff

variable (ρ : SmoothCutoff)

/-- Self-convolution of the even mollifier. -/
abbrev eta (x : R4) : ℝ := ∫ y : R4, ρ y * ρ (x - y)

/-- Fourier multiplier of convolution at length ε. -/
abbrev symbol (ε : ℝ) (k : Z4) : ℂ := fourierR4 ρ (fun i => ε * (k i : ℝ))

end SmoothCutoff

/-- Weak coupling at scale ε. -/
def lamEps (lam ε : ℝ) : ℝ := lam / Real.sqrt |Real.log ε|

/-- Largest half-order in the counterterm. -/
def truncOrder (ε : ℝ) : ℕ := ⌊|Real.log ε|⌋₊

namespace NoiseModel

variable (M : NoiseModel)

/-- Convert the orthonormal Haar convention to white noise for Lebesgue measure. -/
def whiteNoiseFourierScale : ℝ :=
  (2 * Real.pi) ^ (-2 : ℤ)

/-- Noise coefficient after applying the mollifier symbol. -/
def mollifiedRandomCoeff
    (ρ : SmoothCutoff) (ε : ℝ) (k : Z4) (ω : M.Ω) : ℂ :=
  SmoothCutoff.symbol ρ ε k * M.g k ω

end NoiseModel

/-! ## The Green kernel and its four-point integral -/

/-- Coordinate representatives in [−π, π). -/
def torusLift (z : T4) : R4 := fun i =>
  ((AddCircle.equivIco (2 * Real.pi) (-Real.pi)) (z i) : ℝ)

/-- Squared Euclidean length of the lift translated by 2πk. -/
def latticeDistSq (z : T4) (k : Z4) : ℝ :=
  ∑ i, (torusLift z i + 2 * Real.pi * (k i : ℝ)) ^ 2

/-- Periodized Euclidean heat kernel for Lebesgue measure. -/
def heatKernelT4 (t : ℝ) (z : T4) : ℝ :=
  ∑' k : Z4, (4 * Real.pi * t) ^ (-2 : ℤ) * Real.exp (-latticeDistSq z k / (4 * t))

/-- Free Green function for 1 − Δ via the heat semigroup. -/
abbrev greenFn (z : T4) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * heatKernelT4 t z

/-- Four Green functions integrated against the same spatial point, equation (3.25). -/
abbrev fourPointH (x₁ y₁ x₂ y₂ : T4) : ℝ :=
  ∫ z, greenFn (x₁ - z) * greenFn (y₁ - z) * greenFn (x₂ - z) *
    greenFn (y₂ - z) ∂paperMeasure

/-- Four-point coefficient with positive Fourier phases in all four arguments. -/
abbrev fourPointHCoeff (α₁ β₁ α₂ β₂ : Z4) : ℂ :=
  ∫ x₁, ∫ y₁, ∫ x₂, ∫ y₂,
    charT4 α₁ x₁ * charT4 β₁ y₁ * charT4 α₂ x₂ * charT4 β₂ y₂ *
      (fourPointH x₁ y₁ x₂ y₂ : ℂ)
    ∂paperMeasure ∂paperMeasure ∂paperMeasure ∂paperMeasure

/-! ## Pairings and extraction in the surviving order (Definition 3.1) -/

variable {m : ℕ}

/-- The subset has no unpaired index and contains each partner. -/
def IsFullyPairedOn (κ : PartialPairing (Fin m)) (B : Finset (Fin m)) : Prop :=
  (∀ i ∈ B, κ i ≠ i) ∧ ∀ i ∈ B, κ i ∈ B

instance (κ : PartialPairing (Fin m)) (B : Finset (Fin m)) :
    Decidable (IsFullyPairedOn κ B) :=
  decidable_of_iff ((∀ i ∈ B, κ i ≠ i) ∧ ∀ i ∈ B, κ i ∈ B) Iff.rfl

/-- Indices in the closed interval that are still active. -/
def relIcc (active : Finset (Fin m)) (a b : Fin m) : Finset (Fin m) :=
  active.filter fun i => a ≤ i ∧ i ≤ b

/-- Both endpoints survive and all surviving indices between them pair internally. -/
def IsRelFullyPaired (κ : PartialPairing (Fin m)) (active : Finset (Fin m))
    (a b : Fin m) : Prop :=
  a ∈ active ∧ b ∈ active ∧ a ≤ b ∧ IsFullyPairedOn κ (relIcc active a b)

instance (κ : PartialPairing (Fin m)) (active : Finset (Fin m)) (a b : Fin m) :
    Decidable (IsRelFullyPaired κ active a b) :=
  decidable_of_iff
    (a ∈ active ∧ b ∈ active ∧ a ≤ b ∧ IsFullyPairedOn κ (relIcc active a b))
    Iff.rfl

theorem radix_le_left {N c₁ c₂ r₁ r₂ : ℕ} (hr₂ : r₂ < N)
    (h : c₁ * N + r₁ ≤ c₂ * N + r₂) : c₁ ≤ c₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : c₂ * N + N ≤ c₁ * N := by
    have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
    rwa [Nat.succ_mul] at h2
  have h3 : c₂ * N + r₂ < c₂ * N + N := Nat.add_lt_add_left hr₂ _
  exact absurd ((h3.trans_le h1).trans_le ((Nat.le_add_right _ r₁).trans h))
    (lt_irrefl _)

theorem radix_eq {N c₁ c₂ r₁ r₂ : ℕ} (hr₁ : r₁ < N) (hr₂ : r₂ < N)
    (h : c₁ * N + r₁ = c₂ * N + r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  have hc : c₁ = c₂ := le_antisymm (radix_le_left hr₂ h.le) (radix_le_left hr₁ h.ge)
  subst hc
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Lexicographic key, first by number of active slots, then by left and right endpoints. -/
def candKey (active : Finset (Fin m)) (a b : Fin m) : ℕ :=
  (relIcc active a b).card * ((m + 1) * (m + 1)) + ((a : ℕ) * (m + 1) + (b : ℕ))

theorem candKey_inner_lt (a b : Fin m) :
    (a : ℕ) * (m + 1) + (b : ℕ) < (m + 1) * (m + 1) :=
  calc (a : ℕ) * (m + 1) + (b : ℕ)
      < (a : ℕ) * (m + 1) + (m + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_of_lt b.isLt) _
    _ = ((a : ℕ) + 1) * (m + 1) := by ring
    _ ≤ (m + 1) * (m + 1) :=
        mul_le_mul_left (Nat.succ_le_of_lt (Nat.lt_succ_of_lt a.isLt)) _

theorem candKey_inj {active : Finset (Fin m)} {a₁ b₁ a₂ b₂ : Fin m}
    (h : candKey active a₁ b₁ = candKey active a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold candKey at h
  obtain ⟨-, hinner⟩ := radix_eq (candKey_inner_lt a₁ b₁) (candKey_inner_lt a₂ b₂) h
  obtain ⟨ha, hb⟩ := radix_eq (Nat.lt_succ_of_lt b₁.isLt)
    (Nat.lt_succ_of_lt b₂.isLt) hinner
  exact ⟨Fin.ext ha, Fin.ext hb⟩

/-- Endpoint pairs of fully paired intervals in the surviving order. -/
def relCands (κ : PartialPairing (Fin m)) (active : Finset (Fin m)) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => IsRelFullyPaired κ active p.1 p.2

@[simp]
theorem mem_relCands {κ : PartialPairing (Fin m)} {active : Finset (Fin m)}
    {p : Fin m × Fin m} :
    p ∈ relCands κ active ↔ IsRelFullyPaired κ active p.1 p.2 := by
  simp [relCands]

theorem relCands_nonempty_iff {κ : PartialPairing (Fin m)}
    {active : Finset (Fin m)} :
    (relCands κ active).Nonempty ↔ ∃ a b, IsRelFullyPaired κ active a b := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, mem_relCands.mp hp⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨(a, b), mem_relCands.mpr hab⟩

/-- The minimal selection key over all candidates. -/
def minCandKey (κ : PartialPairing (Fin m)) (active : Finset (Fin m))
    (h : ∃ a b, IsRelFullyPaired κ active a b) : ℕ :=
  ((relCands κ active).image fun p => candKey active p.1 p.2).min'
    ((relCands_nonempty_iff.mpr h).image _)

theorem exists_unique_minKey_cand (κ : PartialPairing (Fin m))
    (active : Finset (Fin m)) (h : ∃ a b, IsRelFullyPaired κ active a b) :
    ∃! p, p ∈ relCands κ active ∧
      candKey active p.1 p.2 = minCandKey κ active h := by
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((relCands κ active).image fun p => candKey active p.1 p.2)
      ((relCands_nonempty_iff.mpr h).image _))
  refine ⟨p, ⟨hp, hpk⟩, ?_⟩
  rintro q ⟨-, hqk⟩
  obtain ⟨h1, h2⟩ := candKey_inj (hqk.trans hpk.symm)
  exact Prod.ext h1 h2

/-- **Relative Def 3.1(2) selector.**  The candidate `(a, b)` with
lexicographically minimal `((relIcc active a b).card, a, b)`. -/
def selectRel (κ : PartialPairing (Fin m)) (active : Finset (Fin m))
    (h : ∃ a b, IsRelFullyPaired κ active a b) : Fin m × Fin m :=
  Finset.choose _ _ (exists_unique_minKey_cand κ active h)

/-- With each unit of fuel, record and remove the shortest, then leftmost, paired interval. -/
def extractAux (κ : PartialPairing (Fin m)) :
    ℕ → Finset (Fin m) → List (Fin m × Fin m)
  | 0, _ => []
  | fuel + 1, active =>
    if h : ∃ a b, IsRelFullyPaired κ active a b then
      selectRel κ active h ::
        extractAux κ fuel
          (active \ relIcc active (selectRel κ active h).1 (selectRel κ active h).2)
    else []

/-- Extract until no interval remains. Each step removes at least one of the m indices. -/
def extract (κ : PartialPairing (Fin m)) : List (Fin m × Fin m) :=
  extractAux κ m Finset.univ

/-! ## Counterterm at every even order (equations (3.10)–(3.12)) -/

section
variable (ρ : SmoothCutoff) (lam ε : ℝ)

/-- Periodization of the rescaled noise covariance. -/
def SmoothCutoff.etaEpsT4 (z : T4) : ℝ :=
  ∑' k : Z4, ε⁻¹ ^ (dim : ℕ) *
    SmoothCutoff.eta ρ fun i => ε⁻¹ * (torusLift z i + 2 * Real.pi * (k i : ℝ))

/-- Insert the two boundary positions around the interior tuple. -/
def assemble {m : ℕ} (x y : T4) (v : Fin m → T4) : Fin (m + 2) → T4 :=
  fun j =>
    if _h0 : j.val = 0 then x
    else if _hm : j.val = m + 1 then y
    else v ⟨j.val - 1, by have := j.isLt; omega⟩

/-- Replace the outgoing Green factor by its difference across the extracted interval.
At the final slot there is no outgoing edge and the factor is one. -/
def diffFactorJ {n : ℕ} (xtJ : Fin n → T4) (p : Fin n × Fin n) : ℝ :=
  if h : p.2.val + 1 < n then
    greenFn (xtJ p.2 - xtJ ⟨p.2.val + 1, h⟩) -
      greenFn (xtJ p.1 - xtJ ⟨p.2.val + 1, h⟩)
  else 1

/-- Chain kernel with one difference per extracted interval and one covariance per pair. -/
def detJintegrand (q : ℕ) (σ : PartialPairing (Fin (2 * q)))
    (xtJ : Fin (2 * q) → T4) : ℝ :=
  letI : LawfulBEq ℕ := { rfl := Nat.beq_refl _, eq_of_beq := Nat.eq_of_beq_eq_true }
  (∏ e : Fin (2 * q - 1),
      if e.val ∈ ((extract σ).map fun p => p.2.val) then 1
      else if h : e.val + 1 < 2 * q then
        greenFn (xtJ ⟨e.val, Nat.lt_of_succ_lt h⟩ - xtJ ⟨e.val + 1, h⟩)
      else 1) *
    ((extract σ).map (diffFactorJ xtJ)).prod *
    ∏ i ∈ σ.pairSupport.filter (fun i => i < σ i),
      SmoothCutoff.etaEpsT4 ρ ε (xtJ i - xtJ (σ i))

/-- J kernel with fixed endpoints, including all coupling factors. Set to zero at order zero. -/
abbrev detJ : (q : ℕ) → PartialPairing (Fin (2 * q)) → T4 → T4 → ℝ
  | 0, _, _, _ => 0
  | q' + 1, σ, z, w =>
      lamEps lam ε ^ (2 * (q' + 1)) *
        ∫ v : Fin (2 * q') → T4,
          detJintegrand ρ ε (q' + 1) σ (fun j =>
            assemble z w v (Fin.cast (by omega : 2 * (q' + 1) = 2 * q' + 2) j))
          ∂(Measure.pi fun _ => paperMeasure)

/-- Full pairings that cannot be split at a proper prefix. -/
def IsNonSplit {q : ℕ} (σ : PartialPairing (Fin (2 * q))) : Prop :=
  σ.IsFull ∧
    ¬∃ p ∈ Finset.range (2 * q), p + 1 < 2 * q ∧
      IsFullyPairedOn σ (Finset.univ.filter fun i : Fin (2 * q) => i.val ≤ p)

instance {q : ℕ} (σ : PartialPairing (Fin (2 * q))) :
    Decidable (IsNonSplit σ) :=
  decidable_of_iff (σ.IsFull ∧
    ¬∃ p ∈ Finset.range (2 * q), p + 1 < 2 * q ∧
      IsFullyPairedOn σ (Finset.univ.filter fun i : Fin (2 * q) => i.val ≤ p))
    Iff.rfl

/-- Integrate each nonsplit kernel with the right endpoint pinned at zero. -/
abbrev renormC2q (q : ℕ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter
      (fun σ : PartialPairing (Fin (2 * q)) => IsNonSplit σ),
    ∫ z, detJ ρ lam ε q σ z 0 ∂paperMeasure

/-- The specified scalar counterterm summed through the logarithmic truncation order. -/
def renormCEps : ℝ :=
  ∑ q ∈ Finset.Icc 1 (truncOrder ε), renormC2q ρ lam ε q

end

/-! ## Fourier realization of the free Green operator

The orthogonality and density proofs identify the Hilbert basis without making a
basis choice an extra input of the theorem. -/

open Set Algebra Submodule

@[simp] theorem charT4_add (k l : Z4) (x : T4) :
    charT4 (k + l) x = charT4 k x * charT4 l x := by
  simp only [charT4, Pi.add_apply, AddCircle.fourier_add, Finset.prod_mul_distrib]

@[simp] theorem charT4_neg (k : Z4) (x : T4) :
    charT4 (-k) x = conj (charT4 k x) := by
  simp only [charT4, Pi.neg_apply, AddCircle.fourier_neg, map_prod]

@[simp] theorem conj_charT4 (k : Z4) (x : T4) :
    conj (charT4 k x) = charT4 (-k) x := by
  rw [charT4_neg]

theorem continuous_charT4 (k : Z4) : Continuous (charT4 k) := by
  unfold charT4
  fun_prop

lemma integral_fourier (k : ℤ) :
    ∫ x : AddCircle (2 * Real.pi), AddCircle.fourier k x ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right hk]
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := AddCircle.haarAddCircle)
      (AddCircle.fourier_add_half_inv_index hk Real.two_pi_pos)

/-- One-dimensional Fourier orthogonality under probability Haar measure. -/
theorem fourier_orthogonality (n m : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
        AddCircle.fourier n x * conj (AddCircle.fourier m x) ∂AddCircle.haarAddCircle =
      if n = m then 1 else 0 := by
  have h : ∀ x : AddCircle (2 * Real.pi),
      AddCircle.fourier n x * conj (AddCircle.fourier m x) = AddCircle.fourier (n + -m) x := fun x => by
    rw [AddCircle.fourier_add, AddCircle.fourier_neg]
  rw [funext h, integral_fourier]
  exact ite_congr (propext add_neg_eq_zero) (fun _ => rfl) (fun _ => rfl)

lemma prod_ite_apply_eq (k l : Z4) :
    (∏ i, if k i = l i then (1 : ℂ) else 0) =
      if k = l then 1 else 0 := by
  rcases eq_or_ne k l with rfl | h
  · simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Product-character orthogonality under the probability Haar measure. -/
theorem charT4_orthogonality (k l : Z4) :
    ∫ x : T4, charT4 k x * conj (charT4 l x) ∂haarT4 =
      if k = l then 1 else 0 := by
  have h : ∀ x : T4, charT4 k x * conj (charT4 l x) =
      ∏ i, (AddCircle.fourier (k i) (x i) * conj (AddCircle.fourier (l i) (x i))) := fun x => by
    unfold charT4
    rw [map_prod, Finset.prod_mul_distrib]
  calc
    ∫ x : T4, charT4 k x * conj (charT4 l x) ∂haarT4 =
        ∫ x : T4, ∏ i, (AddCircle.fourier (k i) (x i) *
          conj (AddCircle.fourier (l i) (x i)))
          ∂(Measure.pi fun _ => AddCircle.haarAddCircle) := by
            exact integral_congr_ae (Filter.Eventually.of_forall h)
    _ = ∏ i, ∫ t, AddCircle.fourier (k i) t * conj (AddCircle.fourier (l i) t)
          ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_fintype_prod_eq_prod
        fun i t => AddCircle.fourier (k i) t * conj (AddCircle.fourier (l i) t)
    _ = ∏ i, if k i = l i then (1 : ℂ) else 0 := by
      exact Finset.prod_congr rfl fun _ _ => fourier_orthogonality _ _
    _ = if k = l then 1 else 0 := prod_ite_apply_eq k l

/-- Continuous representative of a character. -/
def charT4Continuous (k : Z4) : C(T4, ℂ) where
  toFun := charT4 k
  continuous_toFun := continuous_charT4 k

@[simp] theorem charT4Continuous_apply (k : Z4) (x : T4) :
    charT4Continuous k x = charT4 k x := rfl

@[simp] theorem charT4Continuous_zero : charT4Continuous 0 = 1 := by
  ext x
  simp

@[simp] theorem charT4Continuous_add (k l : Z4) :
    charT4Continuous (k + l) = charT4Continuous k * charT4Continuous l := by
  ext x
  exact charT4_add k l x

@[simp] theorem star_charT4Continuous (k : Z4) :
    star (charT4Continuous k) = charT4Continuous (-k) := by
  ext x
  change conj (charT4 k x) = charT4 (-k) x
  exact conj_charT4 k x

/-- The star subalgebra generated by the Fourier characters. -/
def torusFourierSubalgebra : StarSubalgebra ℂ C(T4, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range charT4Continuous)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range charT4Continuous) ≤
      star (Algebra.adjoin ℂ (Set.range charT4Continuous))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k, ?_⟩
    simpa only [starRingEnd_apply] using (star_charT4Continuous k).symm

/-- The algebra generated by the Fourier characters is already their
complex linear span. -/
theorem torusFourierSubalgebra_coe :
    torusFourierSubalgebra.toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range charT4Continuous) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans
    (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · exact charT4Continuous_zero
  · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, charT4Continuous_add k l⟩

/-- A character supported in a single coordinate reads that coordinate
through the standard circle embedding. -/
theorem charT4Continuous_single (x : T4) (i : Fin dim) :
    charT4Continuous (Pi.single i 1) x = AddCircle.fourier 1 (x i) := by
  simp_rw [charT4Continuous_apply, charT4]
  have hprod := Finset.prod_mul_prod_compl {i}
    (fun j => AddCircle.fourier ((Pi.single i (1 : ℤ) : Z4) j) (x j))
  rw [Finset.prod_singleton, Finset.prod_congr rfl (fun j hj => ?_)] at hprod
  · rw [← hprod, Finset.prod_const_one, mul_one, Pi.single_eq_same]
  · rw [Finset.mem_compl, Finset.mem_singleton] at hj
    simp only [Pi.single_eq_of_ne hj, AddCircle.fourier_zero]

/-- Fourier characters separate points of `T4`. -/
theorem torusFourierSubalgebra_separatesPoints :
    torusFourierSubalgebra.SeparatesPoints := by
  classical
  intro x y hxy
  rw [ne_eq, funext_iff, not_forall] at hxy
  obtain ⟨i, hi⟩ := hxy
  refine ⟨_, ⟨charT4Continuous (Pi.single i 1),
    Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only
  rw [charT4Continuous_single, charT4Continuous_single, AddCircle.fourier_one,
    AddCircle.fourier_one, ne_eq, Circle.coe_inj]
  contrapose hi
  exact AddCircle.injective_toCircle (ne_of_gt (by positivity)) hi

/-- The character-generated star subalgebra is uniformly dense in the
continuous functions on `T4`. -/
theorem torusFourierSubalgebra_closure_eq_top :
    torusFourierSubalgebra.topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    torusFourierSubalgebra_separatesPoints

/-- The complex linear span of the Fourier characters is uniformly dense in
the continuous functions on `T4`. -/
theorem span_charT4Continuous_closure_eq_top :
    (Submodule.span ℂ (Set.range charT4Continuous)).topologicalClosure = ⊤ := by
  rw [← torusFourierSubalgebra_coe]
  exact congr_arg
    (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    torusFourierSubalgebra_closure_eq_top

/-- A Fourier character as an element of `Lᵖ(T4, haarT4)`. -/
abbrev charT4Lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Z4) :
    Lp ℂ p haarT4 :=
  ContinuousMap.toLp (E := ℂ) p haarT4 ℂ (charT4Continuous k)

/-- For finite `p`, the Fourier characters have dense span in
`Lᵖ(T4, haarT4)`. -/
theorem span_charT4Lp_closure_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range (@charT4Lp p _))).topologicalClosure = ⊤ := by
  have h := (ContinuousMap.toLp_denseRange ℂ haarT4 ℂ hp).topologicalClosure_map_submodule
    span_charT4Continuous_closure_eq_top
  rw [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp] at h
  exact h

/-- The Fourier characters form an orthonormal family in `L²(T4, haarT4)`. -/
theorem orthonormal_charT4 : Orthonormal ℂ (charT4Lp (p := 2)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [MeasureTheory.ContinuousMap.inner_toLp haarT4
    (charT4Continuous k) (charT4Continuous l)]
  exact (charT4_orthogonality l k).trans
    (ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))

/-- The product Fourier characters as a Hilbert basis of `L²(T4, haarT4)`. -/
def torusFourierBasis : HilbertBasis Z4 ℂ (Lp ℂ 2 haarT4) :=
  HilbertBasis.mk orthonormal_charT4
    (span_charT4Lp_closure_eq_top (by simp)).ge

/-- Square-summable complex Fourier sequences. -/
abbrev TorusL2Sequence := lp (fun _ : Z4 => ℂ) 2

/-- Coordinatewise multiplication by a uniformly bounded symbol on
`ℓ²(Z4)`. -/
def torusDiagonalCLM (symbol : Z4 → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hsymbol : ∀ k, ‖symbol k‖ ≤ C) :
    TorusL2Sequence →L[ℂ] TorusL2Sequence :=
  lp.mapCLM 2
    (fun k => symbol k • ContinuousLinearMap.id ℂ ℂ) hC (by
      intro k
      simpa [norm_smul, ContinuousLinearMap.norm_id] using hsymbol k)

/-- The bounded `L²` Fourier multiplier obtained by conjugating the
coefficient-space diagonal map by the product-torus Fourier basis. -/
def torusL2MultiplierCLM
    (symbol : Z4 → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hsymbol : ∀ k, ‖symbol k‖ ≤ C) :
    Lp ℂ 2 haarT4 →L[ℂ] Lp ℂ 2 haarT4 :=
  torusFourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((torusDiagonalCLM symbol C hC hsymbol).comp
      torusFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The Hilbert space used by the bounded resolvent realization. -/
abbrev TorusL2 := Lp ℂ 2 haarT4

/-! ## The Green Fourier multiplier -/

/-- Fourier symbol of `(1 - Δ)⁻¹` on the four-dimensional torus. -/
def greenL2Symbol (k : Z4) : ℂ :=
  ((1 + ∑ i, (k i : ℝ) ^ 2)⁻¹ : ℝ)

theorem greenL2Symbol_norm_le_one (k : Z4) :
    ‖greenL2Symbol k‖ ≤ 1 := by
  have hk : 0 ≤ ∑ i, (k i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ)
  have hpos : 0 < 1 + ∑ i, (k i : ℝ) ^ 2 := by linarith
  simp only [greenL2Symbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_le_one₀ hpos).2 (by linarith)

/-- Free resolvent as a bounded Fourier multiplier. -/
def greenL2Op : TorusL2 →L[ℂ] TorusL2 :=
  torusL2MultiplierCLM greenL2Symbol 1 zero_le_one
    greenL2Symbol_norm_le_one

/-! ## Multiplication on the same Hilbert space -/

theorem memLp_bounded_mul
    (m : T4 → ℂ) (C : ℝ)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C)
    (f : TorusL2) :
    MemLp (fun x => m x * f x) 2 haarT4 := by
  apply (Lp.memLp f).of_le_mul
  · exact hm.mul (Lp.aestronglyMeasurable f)
  · filter_upwards [hC] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

/-- Multiplication by a measurable function bounded by `C`, as a linear
map on torus `L²`. -/
def boundedMultiplicationLM
    (m : T4 → ℂ) (C : ℝ)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C) :
    TorusL2 →ₗ[ℂ] TorusL2 where
  toFun f :=
    (memLp_bounded_mul m C hm hC f).toLp
      (fun x => m x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards
      [(memLp_bounded_mul m C hm hC (f + g)).coeFn_toLp,
        (memLp_bounded_mul m C hm hC f).coeFn_toLp,
        (memLp_bounded_mul m C hm hC g).coeFn_toLp,
        Lp.coeFn_add f g,
        Lp.coeFn_add
          ((memLp_bounded_mul m C hm hC f).toLp
            (fun x => m x * f x))
          ((memLp_bounded_mul m C hm hC g).toLp
            (fun x => m x * g x))] with x hfg hf hg hadd hout
    rw [hfg, hout, hadd]
    change m x * (f x + g x) =
      (memLp_bounded_mul m C hm hC f).toLp
          (fun x => m x * f x) x +
        (memLp_bounded_mul m C hm hC g).toLp
          (fun x => m x * g x) x
    rw [hf, hg]
    ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards
      [(memLp_bounded_mul m C hm hC (c • f)).coeFn_toLp,
        (memLp_bounded_mul m C hm hC f).coeFn_toLp,
        Lp.coeFn_smul c f,
        Lp.coeFn_smul c
          ((memLp_bounded_mul m C hm hC f).toLp
            (fun x => m x * f x))] with x hcf hf hsmul hout
    rw [hcf, hsmul]
    change m x * (c * f x) =
      ((RingHom.id ℂ) c •
        (memLp_bounded_mul m C hm hC f).toLp
          (fun x => m x * f x)) x
    rw [show (RingHom.id ℂ) c = c by rfl, hout]
    change m x * (c * f x) =
      c * (memLp_bounded_mul m C hm hC f).toLp
        (fun x => m x * f x) x
    rw [hf]
    ring

@[simp] theorem boundedMultiplicationLM_apply_ae
    (m : T4 → ℂ) (C : ℝ)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C)
    (f : TorusL2) :
    boundedMultiplicationLM m C hm hC f =ᵐ[haarT4]
      fun x => m x * f x :=
  (memLp_bounded_mul m C hm hC f).coeFn_toLp

theorem norm_boundedMultiplicationLM_apply_le
    (m : T4 → ℂ) (C : ℝ)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C)
    (f : TorusL2) :
    ‖boundedMultiplicationLM m C hm hC f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards
    [boundedMultiplicationLM_apply_ae m C hm hC f, hC] with x hmul hx
  rw [hmul, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

/-- Multiplication by an essentially bounded function, as a continuous
linear map on torus `L²`. -/
def boundedMultiplicationCLM
    (m : T4 → ℂ) (C : ℝ) (_hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C) :
    TorusL2 →L[ℂ] TorusL2 :=
  LinearMap.mkContinuous
    (boundedMultiplicationLM m C hm hC) C
    (norm_boundedMultiplicationLM_apply_le m C hm hC)

@[simp] theorem boundedMultiplicationCLM_apply_ae
    (m : T4 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C)
    (f : TorusL2) :
    boundedMultiplicationCLM m C hC0 hm hC f =ᵐ[haarT4]
      fun x => m x * f x :=
  boundedMultiplicationLM_apply_ae m C hm hC f

theorem boundedMultiplicationCLM_norm_le
    (m : T4 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m haarT4)
    (hC : ∀ᵐ x ∂haarT4, ‖m x‖ ≤ C) :
    ‖boundedMultiplicationCLM m C hC0 hm hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0
    (norm_boundedMultiplicationLM_apply_le m C hm hC)

/-- Multiplication by a continuous torus function. -/
def continuousMultiplicationOp (m : C(T4, ℂ)) :
    TorusL2 →L[ℂ] TorusL2 :=
  boundedMultiplicationCLM m ‖m‖ (norm_nonneg m)
    m.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => m.norm_coe_le_norm x)

@[simp] theorem continuousMultiplicationOp_apply_ae
    (m : C(T4, ℂ)) (f : TorusL2) :
    continuousMultiplicationOp m f =ᵐ[haarT4]
      fun x => m x * f x :=
  boundedMultiplicationCLM_apply_ae m ‖m‖ (norm_nonneg m)
    m.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => m.norm_coe_le_norm x) f

theorem continuousMultiplicationOp_norm_le (m : C(T4, ℂ)) :
    ‖continuousMultiplicationOp m‖ ≤ ‖m‖ :=
  boundedMultiplicationCLM_norm_le m ‖m‖ (norm_nonneg m)
    m.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => m.norm_coe_le_norm x)

/-- Linearity of the continuous-function multiplication construction. -/
def continuousMultiplicationLM :
    C(T4, ℂ) →ₗ[ℂ] (TorusL2 →L[ℂ] TorusL2) where
  toFun := continuousMultiplicationOp
  map_add' m n := by
    apply ContinuousLinearMap.ext
    intro f
    change continuousMultiplicationOp (m + n) f =
      continuousMultiplicationOp m f + continuousMultiplicationOp n f
    apply Lp.ext
    filter_upwards
      [continuousMultiplicationOp_apply_ae (m + n) f,
        continuousMultiplicationOp_apply_ae m f,
        continuousMultiplicationOp_apply_ae n f,
        Lp.coeFn_add
          (continuousMultiplicationOp m f)
          (continuousMultiplicationOp n f)] with x hmn hm hn hadd
    rw [hmn, hadd]
    change (m x + n x) * f x =
      continuousMultiplicationOp m f x +
        continuousMultiplicationOp n f x
    rw [hm, hn]
    ring
  map_smul' c m := by
    apply ContinuousLinearMap.ext
    intro f
    change continuousMultiplicationOp (c • m) f =
      c • continuousMultiplicationOp m f
    apply Lp.ext
    filter_upwards
      [continuousMultiplicationOp_apply_ae (c • m) f,
        continuousMultiplicationOp_apply_ae m f,
        Lp.coeFn_smul c (continuousMultiplicationOp m f)] with x hcm hm hsmul
    rw [hcm, hsmul]
    change (c * m x) * f x = c * continuousMultiplicationOp m f x
    rw [hm]
    ring

/-- Continuous dependence of the `L²` multiplication operator on its
continuous multiplier. -/
def continuousMultiplicationCLM :
    C(T4, ℂ) →L[ℂ] (TorusL2 →L[ℂ] TorusL2) :=
  LinearMap.mkContinuous continuousMultiplicationLM 1 fun m => by
    change ‖continuousMultiplicationOp m‖ ≤ 1 * ‖m‖
    simpa using continuousMultiplicationOp_norm_le m

/-! ## Random resolvent and normalized Fourier observations -/

/-- One continuous-function-valued Fourier summand of the mollified
noise. -/
def mollifiedNoiseContinuousTerm
    (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ)
    (k : Z4) (ω : M.Ω) : C(T4, ℂ) :=
  ((NoiseModel.whiteNoiseFourierScale : ℂ) *
      NoiseModel.mollifiedRandomCoeff M ρ ε k ω) •
    charT4Continuous k

/-- Mollified white noise as a series in the uniform norm. -/
def xiEpsContinuousMap
    (M : NoiseModel) (ρ : SmoothCutoff) (ε : ℝ)
    (ω : M.Ω) : C(T4, ℂ) :=
  ∑' k : Z4, mollifiedNoiseContinuousTerm M ρ ε k ω

/-- Random potential λ_ε ξ_ε − C_ε. -/
def measurableMollifiedPotential
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (ω : M.Ω) : C(T4, ℂ) :=
  (lamEps lam ε : ℂ) • xiEpsContinuousMap M ρ ε ω -
    ContinuousMap.const T4 (renormCEps ρ lam ε : ℂ)

/-- Multiplication by the potential on the torus. -/
def measurableMollifiedPotentialL2Op
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (ω : M.Ω) :
    TorusL2 →L[ℂ] TorusL2 :=
  continuousMultiplicationCLM
    (measurableMollifiedPotential M ρ lam ε ω)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bounded operator `K = G ∘ M`. -/
def Kop (G M : H →L[ℂ] H) : H →L[ℂ] H :=
  G * M

/-- Potential multiplication followed by the free Green operator. -/
def measurableAndersonK
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (ω : M.Ω) :
    TorusL2 →L[ℂ] TorusL2 :=
  Kop greenL2Op (measurableMollifiedPotentialL2Op M ρ lam ε ω)

/-- Recentered Fredholm inverse (1 − K)⁻¹G − G, set to zero if 1 − K is singular. -/
def measurableFredholmRecenteredInverse
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (ω : M.Ω) :
    TorusL2 →L[ℂ] TorusL2 := by
  classical
  exact
    if IsUnit (1 - measurableAndersonK M ρ lam ε ω) then
      Ring.inverse (1 - measurableAndersonK M ρ lam ε ω) *
          greenL2Op -
        greenL2Op
    else 0

/-- Matrix element with row −α and column β, hence two positive Fourier phases. -/
def torusFourierMatrixCoeff
    (A : TorusL2 →L[ℂ] TorusL2) (α β : Z4) : ℂ :=
  ⟪torusFourierBasis (-α), A (torusFourierBasis β)⟫_ℂ

/-- Total mass of the paper's four-dimensional torus measure. -/
def paperTorusVolume : ℝ :=
  (2 * Real.pi) ^ dim

/-- Rescaled fluctuation of a mode pair in Lebesgue normalization. -/
def measurableFredholmModeHcoeff
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (α β : Z4) (ω : M.Ω) : ℂ :=
  ((paperTorusVolume : ℂ) * (lamEps lam ε : ℂ)⁻¹) *
    torusFourierMatrixCoeff
      (measurableFredholmRecenteredInverse M ρ lam ε ω)
      α β

/-- Joint vector in real coordinates, with false for real and true for imaginary. -/
def measurableFredholmFiniteModeVector
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (s : ℕ) (modes : Fin s → Z4 × Z4) (ω : M.Ω) :
    EuclideanSpace ℝ (Fin s × Bool) :=
  WithLp.toLp 2 fun p =>
    match p.2 with
    | false =>
        (measurableFredholmModeHcoeff
          M ρ lam ε (modes p.1).1 (modes p.1).2 ω).re
    | true =>
        (measurableFredholmModeHcoeff
          M ρ lam ε (modes p.1).1 (modes p.1).2 ω).im

/-- Pushforward of the sample probability by the finite vector. -/
def measurableFredholmFiniteModeLaw
    (M : NoiseModel) (ρ : SmoothCutoff) (lam ε : ℝ)
    (s : ℕ) (modes : Fin s → Z4 × Z4) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin s × Bool)) :=
  MeasureTheory.ProbabilityMeasure.map
    (⟨(volume : Measure M.Ω), inferInstance⟩ :
      ProbabilityMeasure M.Ω)
    (measurableFredholmFiniteModeVector M ρ lam ε s modes)

/-! ## Gaussian limit and statement -/

/-- The scalar multiplying the four-point covariance in paper (1.3). -/
def limitPrefactor (lam : ℝ) : ℝ :=
  2 * Real.pi ^ 2 / (2 * Real.pi ^ 2 - lam ^ 2)

/-- Complex pseudo-covariance `E[Zᵢ Zⱼ]` of the proposed limit. -/
def limitPseudoCov (lam : ℝ) {s : ℕ}
    (modes : Fin s → Z4 × Z4) (i j : Fin s) : ℂ :=
  (limitPrefactor lam : ℂ) *
    fourPointHCoeff
      (modes i).1 (modes i).2 (modes j).1 (modes j).2

/-- Complex covariance `E[Zᵢ conj Zⱼ]`, obtained by adjoining the
conjugate (negated) mode. -/
def limitConjCov (lam : ℝ) {s : ℕ}
    (modes : Fin s → Z4 × Z4) (i j : Fin s) : ℂ :=
  (limitPrefactor lam : ℂ) *
    fourPointHCoeff
      (modes i).1 (modes i).2 (-(modes j).1) (-(modes j).2)

/-- Covariance of real and imaginary coordinates, allowing repeated modes. -/
def limitCovMatrix (lam : ℝ) {s : ℕ}
    (modes : Fin s → Z4 × Z4) :
    Matrix (Fin s × Bool) (Fin s × Bool) ℝ :=
  fun p q =>
    let P := limitPseudoCov lam modes p.1 q.1
    let Q := limitConjCov lam modes p.1 q.1
    match p.2, q.2 with
    | false, false => (P + Q).re / 2
    | false, true => (P - Q).im / 2
    | true, false => (P + Q).im / 2
    | true, true => (Q - P).re / 2

/-- Centered Gaussian with this covariance, extended by a point mass at zero for λ² ≥ 2π². -/
def gaussianLimitLaw (lam : ℝ) {s : ℕ}
    (modes : Fin s → Z4 × Z4) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin s × Bool)) :=
  if _h : lam ^ 2 < 2 * Real.pi ^ 2 then
    ⟨multivariateGaussian 0 (limitCovMatrix lam modes),
      inferInstance⟩
  else
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

open Filter

/-- For sufficiently small positive λ, weak convergence as ε tends to zero from above.
The same threshold works for all finite families of modes. -/
def MainLawStatement (M : NoiseModel) (ρ : SmoothCutoff) : Prop :=
  ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam ∈ Set.Ioo 0 lam₀ →
    ∀ (s : ℕ) (modes : Fin s → Z4 × Z4),
      Tendsto
        (fun ε : ℝ => measurableFredholmFiniteModeLaw
          M ρ lam ε s modes)
        (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
        (𝓝 (gaussianLimitLaw lam modes))

end Palomar

set_option warningAsError false in
/-- Deng–Shen Theorem 1.1 in finite-dimensional distributions for every model and cutoff. -/
theorem theorem11 : ∀ (M : NoiseModel) (ρ : SmoothCutoff), Palomar.MainLawStatement M ρ := by
  sorry

end
end Anderson4D
