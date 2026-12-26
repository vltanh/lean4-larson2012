module

public import Larson2012.HomogeneousSets.Defs

/-!
# The ultrapower of a tower of measures (Section 8, 8.1 to 8.4)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ : V}

/-- **After Definition 8.1** (`rem:8.1-zero`). In a tower of measures, `μ_0` is the trivial
ultrafilter on `Z^0 = {∅}`. -/
theorem definition8_1_zero (h : IsMeasTower Z μ) :
    app μ ∅ = upair (upair ∅ ∅) (upair ∅ ∅) := by
  sorry

/-- **After Definition 8.1** (`rem:8.1-ultrapowers`). A tower of measures gives the elementary
embeddings `j_i : V → Ult(V, μ_i)`, elementary factor embeddings
`k_{i,l} : Ult(V, μ_i) → Ult(V, μ_l)` for `i ≤ l < ω`, with `k_{i,l}([f]) = [f']` for
`f'(σ) = f(σ ↾ i)`, and their direct limit `Ult(V, μ̄)`, with elementary embeddings
`k_i : Ult(V, μ_i) → Ult(V, μ̄)` for which `k_i([f]) = [f]`. The maps commute, and every element of
the limit is in the range of some `k_i`. -/
theorem definition8_1_ultrapowers (h : IsMeasTower Z μ) :
    ∃ (M : V → Type u) (_ : ∀ i, L.Structure (M i)) (c : ∀ i, V → M i) (N : Type u)
      (_ : L.Structure N) (d : V → V → N) (j : ∀ i, i ∈ (omega : V) → V ↪ₑ[L] M i)
      (j' : V ↪ₑ[L] N) (k : ∀ i l, i ∈ (omega : V) → l ∈ (omega : V) → i ⊆ l → M i ↪ₑ[L] M l)
      (k' : ∀ i, i ∈ (omega : V) → M i ↪ₑ[L] N),
      (∀ i, i ∈ (omega : V) → IsUlt (funcs i Z) (app μ i) (M i) (c i)) ∧ IsTowerUlt Z μ N d ∧
      (∀ i hi x, j i hi x = c i (lam (funcs i Z) fun _ => x)) ∧
      (∀ i hi x, j' x = k' i hi (j i hi x)) ∧
      (∀ i l hi hl hil f, IsFn f (funcs i Z) →
        k i l hi hl hil (c i f) = c l (lam (funcs l Z) fun σ => app f (rst σ i))) ∧
      (∀ i hi f, IsFn f (funcs i Z) → k' i hi (c i f) = d i f) ∧
      (∀ i l hi hl hil u, k' l hl (k i l hi hl hil u) = k' i hi u) ∧
      ∀ u, ∃ i hi v, u = k' i hi v := by
  sorry

/-- **Exercise 8.3** (`ex:8.3`). If `⟨μ_i : i < ω⟩` is a countably complete tower of measures, then
each `μ_i` is countably complete, so that `Ult(V, μ_i)` is wellfounded, and `Ult(V, μ̄)` is
wellfounded. -/
theorem exercise8_3 {ω₁ : V} (h1 : IsOmega1 ω₁) (h : IsMeasTower Z μ) (hc : CtblComplete Z μ) :
    (∀ i, i ∈ (omega : V) → IsComplUF (app μ i) ω₁ (funcs i Z) ∧ UltWF (funcs i Z) (app μ i)) ∧
      TowerWF Z μ := by
  sorry

/-- **Lemma 8.4** (`lem:8.4`). If a tower of measures `⟨μ_i : i < ω⟩` is not countably complete,
then `Ult(V, μ̄)` is not wellfounded. -/
theorem lemma8_4 (h : IsMeasTower Z μ) (hc : ¬ CtblComplete Z μ) : ¬ TowerWF Z μ := by
  sorry

end Larson2012
