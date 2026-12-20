module

public import Anderson4D.Prop36.Extract.Boundary

@[expose] public section

/-!
# Splitting a block off a sparse carrier

An equality after integrating only the removed coordinates propagates
both integrability and equality of the full integrals.
-/

set_option warningAsError true

namespace Anderson4D.Prop36.Extract

noncomputable section

open MeasureTheory Finset Filter

variable {m : ℕ} {A B : Finset (Fin m)} {I : Type} [Fintype I]

def pad (A : Finset (Fin m)) (v : ↥A → T4) (i : Fin m) : T4 :=
  if h : i ∈ A then v ⟨i, h⟩ else 0

theorem pad_eq (v : ↥A → T4) {i : Fin m} (hi : i ∈ A) :
    pad A v i = v ⟨i, hi⟩ := dite_eq_left hi

def peel (h : B ⊆ A) (e : I ≃ ↥B) : I ⊕ ↥(A \ B) ≃ ↥A where
  toFun := Sum.elim (fun i => ⟨e i, h (e i).property⟩)
    (fun i => ⟨i, (mem_sdiff.mp i.property).1⟩)
  invFun i := if hi : i.val ∈ B then .inl (e.symm ⟨i, hi⟩)
    else .inr ⟨i, mem_sdiff.mpr ⟨i.property, hi⟩⟩
  left_inv i := by
    cases i with
    | inl i => simp [(e i).property]
    | inr i => simp [(mem_sdiff.mp i.property).2]
  right_inv i := by
    dsimp
    split <;> simp

theorem marginal (h : B ⊆ A) (e : I ≃ ↥B) (f : (Fin m → T4) → ℂ)
    (hf : Integrable (fun v => f (pad A v)) (pointsMeasure ↥A))
    (F : (I → T4) → (↥(A \ B) → T4) → ℂ)
    (he : ∀ v, f (pad A v) = F (fun i => pad A v (e i)) (fun i => pad A v i))
    (g : (↥(A \ B) → T4) → ℂ)
    (hg : ∀ v, (∫ w, F w v ∂pointsMeasure I) = g v) :
    Integrable g (pointsMeasure ↥(A \ B)) ∧
    (∫ v, f (pad A v) ∂pointsMeasure ↥A) = ∫ v, g v ∂pointsMeasure ↥(A \ B) := by
  have hp := measurePreserving_splitPoints (peel h e)
  have heq : (fun v => f (pad A v)) = Function.uncurry F ∘ splitPoints (peel h e) := by
    funext v
    rw [he]
    have hl (i : I) : pad A v (e i) = v (peel h e (.inl i)) := pad_eq v (h (e i).property)
    have hr (i : ↥(A \ B)) : pad A v i = v (peel h e (.inr i)) :=
      pad_eq v (mem_sdiff.mp i.property).1
    simp_rw [hl, hr]
    rfl
  rw [heq] at hf ⊢
  have hi := (hp.integrable_comp_emb (splitPoints _).measurableEmbedding).mp hf
  rw [← funext hg]
  exact ⟨hi.integral_prod_right, (hp.integral_comp' _).trans (integral_prod_symm _ hi)⟩

theorem start_pad (f : (Fin m → T4) → ℂ)
    (hf : Integrable f (pointsMeasure (Fin m))) :
    Integrable (fun v => f (pad univ v)) (pointsMeasure ↥(univ : Finset (Fin m))) ∧
    (∫ v, f v ∂pointsMeasure (Fin m)) =
      ∫ v, f (pad univ v) ∂pointsMeasure ↥(univ : Finset (Fin m)) := by
  let e : Fin m ≃ ↥(univ : Finset (Fin m)) := ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have hp := (measurePreserving_piCongrLeft (fun _ : ↥(univ : Finset (Fin m)) =>
    paperMeasure) e).symm
  have he : (fun v => f (pad univ v)) =
      f ∘ (MeasurableEquiv.piCongrLeft (fun _ => T4) e).symm := by
    funext v
    apply congrArg f
    funext i
    exact pad_eq v (mem_univ i)
  rw [he]
  exact ⟨hp.integrable_comp_of_integrable hf, (hp.integral_comp' f).symm⟩

end

end Anderson4D.Prop36.Extract
