module

public import Larson2012.HomogeneousSets.UniversallyBaire

/-!
# The Tree Production Lemma (Section 8, 8.15)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- **Before Theorem 8.15** (`rem:8.15-model`). For an element `r` of a generic extension `V[G]`
with `r ⊆ V`, the model `V[r]` is the least transitive class model of ZF that contains `V` and `r`.
-/
theorem remark8_15_model {ℙ : ForcingNotion V} (G : Generic ℙ) {r : G.Ext} {X : V}
    (hr : r ⊆ G.chkEmb X) : IsZFC (Adj G r) ∧ InAdj G r r ∧ (∀ x, InAdj G r (G.chkEmb x)) ∧
    ∀ M : G.Ext → Prop, (∀ x y, M x → y ∈ x → M y) → (∀ x, M (G.chkEmb x)) → M r →
      IsZF (classSub M) → ∀ z, InAdj G r z → M z := by
  sorry

/-- **Before Theorem 8.15** (`rem:8.15-generic`). Whenever `r` is a subset of `V` that exists in a
set-generic extension of `V`, then `V[r]` is also a set-generic extension of `V`. -/
theorem remark8_15_generic {ℙ : ForcingNotion V} (G : Generic ℙ) {r : G.Ext} {X : V}
    (hr : r ⊆ G.chkEmb X) : ∃ (ℚ : ForcingNotion V) (H : Generic ℚ) (e : H.Ext ≃[L] Adj G r),
    ∀ x, (e (H.chkEmb x)).val = G.chkEmb x := by
  sorry

/-- **Theorem 8.15** (`thm:8.15`, Woodin), the Tree Production Lemma. Suppose that `δ` is a Woodin
cardinal. Let `φ` and `ψ` be binary formulas, let `x` and `y` be sets, and assume that the empty
condition in `ℚ_{<δ}` forces that for each real number `r`, `M ⊨ φ(r, j(y))` if and only if
`V[r] ⊨ ψ(r, x)`, where `j : V → M` is the induced embedding. Then there are trees `S` and `T` on
`ω × γ`, for some ordinal `γ`, such that `p[S] = {r ∈ ℝ : φ(r, y)}`, and `S` and `T` project to
complements in any forcing extension by `Col(ω, <δ)`. -/
theorem theorem8_15 {δ : V} (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (φ ψ : L.BoundedFormula Empty 2) (x y : V)
    (H : ∀ (G : Generic (towF (some omega) δ h)) (r : G.Ext) (r' : (uf G).Ult), IsRealOf G r r' →
      ∀ r₀ x₀ : Adj G r, r₀.val = r → x₀.val = G.chkEmb x →
        (φ.Realize Empty.elim ![r', (uf G).j y] ↔ ψ.Realize Empty.elim ![r₀, x₀])) :
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
      proj S γ = sep (Rl V) (fun r => φ.Realize Empty.elim ![r, y]) ∧
      ComplProj (levyCol δ) S T γ := by
  sorry

end Larson2012
