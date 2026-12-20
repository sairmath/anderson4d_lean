module

public import Anderson4D.Prop36.Asymp.ShellModel

@[expose] public section

/-!
# Characterizing the independent shell region

Recover the compressed label sequence from the two end margins and
the successive gap conditions. This permits direct use of the shell
model as an upper bound on separated displacements.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

variable {s N Δ : ℕ}

/-- The forward gap estimates on an arbitrary label sequence are sufficient
to recover a compressed index. -/
theorem exists_mergeLevel {n : Fin s → ℕ} (hb : ∀ i, Δ ≤ n i ∧ n i + Δ < N)
    (hg : ∀ i j, i < j → n j + Δ < n i) :
    ∃ f : ShellRanks s N Δ, mergeLevel f = n := by
  let a : Fin s → ℤ := fun i => (n i.rev : ℤ) - ((i.val + 1) * Δ : ℕ)
  have ha : StrictMono a := by
    cases s with
    | zero => exact fun i => Fin.elim0 i
    | succ s =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have h := hg i.succ.rev i.castSucc.rev (Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ)
      simp only [a, Fin.val_castSucc, Fin.val_succ]
      have hc : (i.val + 1 + 1) * Δ = (i.val + 1) * Δ + Δ := by ring
      omega
  have hbound (i : Fin s) : 0 ≤ a i ∧ a i < (N : ℤ) - ((s + 1) * Δ : ℕ) := by
    have hs := i.isLt
    let lo : Fin s := ⟨0, by omega⟩
    let hi : Fin s := ⟨s - 1, by omega⟩
    refine ⟨le_trans ?_ (ha.monotone (show lo ≤ i by exact Nat.zero_le _)),
      lt_of_le_of_lt (ha.monotone (show i ≤ hi by change i.val ≤ s - 1; omega)) ?_⟩
    · have := (hb lo.rev).1
      simp only [a, show lo.val = 0 from rfl, zero_add, one_mul]
      omega
    · have := (hb hi.rev).2
      have hh : hi.val + 1 = s := by change s - 1 + 1 = s; omega
      simp only [a, hh]
      have hc : (s + 1) * Δ = s * Δ + Δ := by ring
      omega
  let f : Fin s → Fin (N - (s + 1) * Δ) := fun i =>
    ⟨(a i).toNat, by have := hbound i; omega⟩
  have hf : StrictMono f := by
    intro i j hij
    change (a i).toNat < (a j).toNat
    have := (hbound i).1
    have := ha hij
    omega
  refine ⟨⟨f, hf⟩, ?_⟩
  funext i
  change (a i.rev).toNat + (i.rev.val + 1) * Δ = n i
  have h := (hbound i.rev).1
  simp only [a, Fin.rev_rev] at h ⊢
  omega

theorem mem_shellModel_iff {z : Fin s → T4} :
    z ∈ shellModel s N Δ ↔ ∃ n : Fin s → ℕ,
      (∀ i, Δ ≤ n i ∧ n i + Δ < N) ∧ (∀ i j, i < j → n j + Δ < n i) ∧
      ∀ i, z i ∈ poleShell (n i) := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hz
    exact ⟨_, mergeLevel_bounds f, fun _ _ h => mergeLevel_gap f h, hf⟩
  · rintro ⟨n, hb, hg, hn⟩
    obtain ⟨f, rfl⟩ := exists_mergeLevel hb hg
    exact Set.mem_iUnion.mpr ⟨f, hn⟩

end Anderson4D.Prop36
