module

public import Anderson4D.Prop36.Asymp.MergeGeometry
public import Anderson4D.Prop36.Asymp.ShellCover

@[expose] public section

/-!
# Converting dyadic gaps into relative errors

A single fixed gap controls the largest radius, each ratio of consecutive
radii and the size of a covariance pair relative to the first radius.
-/

set_option warningAsError true

namespace Anderson4D.Prop36

open Finset Filter Topology

variable {r : ℕ} {m : Fin r → ℕ} {Γ : ChainDiagram m}
  {ρ : SmoothCutoff} {w : Slot m → T4} {A ε δ : ℝ}

lemma smallBlocks_singletons (hε : 0 < ε) (hw : etaWeight Γ ρ ε w ≠ 0) :
    SmallBlocks Γ Γ.singletonPartition w (4 * ρ.radius * ε) := by
  have h (x : Slot m) : dist (w (Γ.vertex x)) (w x) ≤ 2 * ρ.radius * ε := by
    have hR := ρ.radius_pos
    rcases vertex_or_partner Γ x with hx | hx
    · rw [hx, dist_self]; positivity
    · have hx' : Γ.partner x ∈ Γ.vertices := hx ▸
        (show Γ.vertex x ∈ Γ.vertices from mem_image_of_mem _ (mem_univ x))
      have hn : ρ.etaEpsT4 ε (w (Γ.partner x) - w (Γ.partner (Γ.partner x))) ≠ 0 :=
        fun he => hw (prod_eq_zero hx' he)
      rw [Γ.partner_partner] at hn
      rw [hx, dist_eq_norm]
      exact (ρ.norm_lt_two_radius_mul_of_etaEpsT4_ne_zero hε hn).le
  intro C hc x y hx hy
  obtain ⟨a, _, rfl⟩ := mem_image.mp hc
  have he := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  have hx' := h x
  rw [he, dist_comm] at hx'
  linarith [h y, dist_triangle (w x) (w (Γ.vertex y)) (w y)]

theorem exists_shell_spacing (ρ : SmoothCutoff) (hδ : 0 < δ) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ {A : ℝ}, 1 ≤ A → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {s : ℕ} {z : Fin s → T4}, z ∈ shellModel s (etaCut A ε) Δ →
        Spaced δ (4 * ρ.radius * ε) z := by
  let C := 16 * ρ.radius + 8 + Real.pi
  have hr := ρ.radius_pos
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hc) (by norm_num : (1 / 2 : ℝ) < 1)
  let Δ := k + 1
  have hΔ : C * (1 / 2 : ℝ) ^ Δ ≤ δ := by
    apply (le_div_iff₀' hc).mp
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans hk.le
  have h1 : scale Δ ≤ δ :=
    (mul_le_mul_of_nonneg_right (show Real.pi ≤ C by unfold C; linarith)
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Δ)).trans hΔ
  refine ⟨Δ, Nat.succ_pos _, fun {A} hA => ?_⟩
  have hA0 := zero_lt_one.trans_le hA
  filter_upwards [self_mem_nhdsWithin, eventually_smallScale_le (div_pos Real.pi_pos hA0)]
    with ε hε hπ
  have hu : ε ≤ scale (etaCut A ε) :=
    (le_mul_of_one_le_left (show 0 ≤ ε from le_of_lt hε) hA).trans
      (le_scale_exactLabel (mul_pos hA0 hε) ((le_div_iff₀' hA0).mp hπ))
  intro s z hz
  obtain ⟨n, hn, hg, hs⟩ := mem_shellModel_iff.mp hz
  have aux (i : Fin s) (j : ℕ) (h : n i + Δ < j) : C * scale j ≤ δ * radius (z i) := by
    calc
      _ ≤ C * scale (n i + 1 + Δ) :=
        mul_le_mul_of_nonneg_left (scale_anti (by omega)) hc.le
      _ = C * (1 / 2) ^ Δ * scale (n i + 1) := by rw [scale_add]; ring
      _ ≤ _ := mul_le_mul hΔ (hs i).1.le (scale_pos _).le hδ.le
  refine ⟨fun i => (scale_pos _).trans (hs i).1,
    fun i => (hs i).2.trans ((scale_anti (hn i).1).trans h1), fun i => ?_, fun i j hij => ?_⟩
  · rw [← mul_assoc, show (4 : ℝ) * (4 * ρ.radius) = 16 * ρ.radius by ring]
    exact (mul_le_mul (show 16 * ρ.radius ≤ C by unfold C; linarith [Real.pi_pos])
      hu (le_of_lt hε) hc.le).trans (aux i _ (hn i).2)
  · exact (mul_le_mul (show 8 ≤ C by unfold C; linarith [Real.pi_pos])
      (hs i).2 (radius_nonneg _) hc.le).trans (aux j _ (hg i j hij))

end Anderson4D.Prop36
