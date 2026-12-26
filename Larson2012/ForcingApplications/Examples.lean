module

public import Larson2012.ForcingApplications.Factors

/-!
# Applications below a Woodin cardinal (Section 4, 4.5 to 4.7)

Theories are sets of codes of sentences, in the coding of `SetModel.SetTheory.Satisfaction`: the
sentence with the code `c` is true in `(M, ∈)` if and only if `∅ ∈ Sat M c`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `(M, ∈) ⊨ T`, for a set `T` of codes of sentences. -/
def ModelsTh (M T : V) : Prop := ∀ c, c ∈ T → ∅ ∈ Sat M c

/-- **Theorem 4.5** (`thm:4.5`). Suppose that `δ` is a Woodin cardinal, `α < δ`, `ℙ` and `ℚ` are
partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then there is a `ℚ`-name
`τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal `β` with
`V_β ⊨ T`. -/
theorem theorem4_5 [Countable V] {δ α T : V} (hδ : IsWoodin δ) (hα : α ∈ δ) {ℙ ℚ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs δ) (hQ : ℚ.P ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ H : Generic ℙ, ModelsTh (Vs (H.chkEmb α)) (H.chkEmb T)) :
    ∃ A R h, ∀ K : Generic (iterF ℚ A R h), ∃ β, IsOrd β ∧ ModelsTh (Vs β) (K.chkEmb T) := by
  sorry

/-- The condition `b` of Example 4.6: the set of the ordinals `ξ < λ` of cofinality `γ`. -/
noncomputable def cofPts (l γ : V) : V := sep l fun ξ => cof ξ = γ

/-- **Example 4.6** (`ex:4.6`). Suppose that `γ < λ < κ` are infinite regular cardinals and `κ` is a
Woodin cardinal. Below the condition `b = {ξ < λ : cof(ξ) = γ}` of `ℙ_{<κ}`, the critical point of `j`
is `λ`, and `λ` has cofinality `γ` in `M = Ult(V, G)`. If `2^ξ < λ`, then all subsets of `ξ` in `M` are
in `V`. The paper prints "below a Woodin cardinal `κ`" for the last cardinal itself. -/
theorem example4_6 {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} : cofPts l γ ∈ tow none κ ∧
    ∀ G : Generic (towF none κ h), cofPts l γ ∈ G →
      im G l ∈ (uf G).j (cofPts l γ) ∧ IsCritOf (uf G).j l ∧ cof (wf G l) = wf G γ ∧
      ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ wf G ξ → ∃ x, u = wf G x := by
  sorry

/-- **Example 4.6** (`ex:4.6-extension`). These facts hold in `V[G]` also. -/
theorem example4_6_extension {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} (G : Generic (towF none κ h)) (hG : cofPts l γ ∈ G) :
    cof (G.chkEmb l) = G.chkEmb γ ∧
    ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ G.chkEmb ξ → ∃ x, u = G.chkEmb x := by
  sorry

/-- The condition `a` of Example 4.7: the set of the `X ≺ V_κ` such that `ot(X ∩ κ) = κ` and the
transitive collapse of `X` is constructible from a real. The paper prints "`ot(X ∩ κ)`" without
"`= κ`". -/
noncomputable def realColl (κ : V) : V :=
  sep (power (Vs κ)) fun X => IsElemSub X (Vs κ) ∧ ot (X ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot X)

/-- **Example 4.7** (`ex:4.7`). If `κ` is a measurable cardinal, then the set `a` of the `X ≺ V_κ` such
that `ot(X ∩ κ) = κ` and the transitive collapse of `X` is constructible from a real is
stationary. -/
theorem example4_7 {κ : V} (hκ : IsMeasurable κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (realColl κ) := by
  sorry

/-- **Example 4.7** (`ex:4.7-extension`). If `δ > κ` is a Woodin cardinal, then forcing with `ℙ_{<δ}`
below `a` adds a real from which `V_κ` is constructible. The associated embedding maps `κ` to `κ`, and
`κ` is still measurable in `M` and in `V[G]`. -/
theorem example4_7_extension {κ δ : V} (hκ : IsMeasurable κ) (hδ : IsWoodin δ) (hκδ : κ ∈ δ)
    {h : Suits none δ} (G : Generic (towF none δ h)) (hG : realColl κ ∈ G) :
    (∃ r, r ∈ Rl G.Ext ∧ InL r (G.chkEmb (Vs κ))) ∧ (uf G).j κ = wf G κ ∧
      IsMeasurable (wf G κ) ∧ IsMeasurable (G.chkEmb κ) := by
  sorry

end Larson2012
