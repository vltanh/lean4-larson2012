module

public import Larson2012.StationaryTower.CriticalPoints

/-!
# Completely Jónsson cardinals (Section 2, 2.1 to 2.7)

`IsComplJonsson κ` is Definition 2.1. The generic embeddings are those of the full tower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ α l : V}

/-- The set of the `X ⊆ V_α` with `X ∩ ⋃ a ∈ a` whose set of ordinals below `α` satisfies `Q`. -/
noncomputable def traceSet (α a : V) (Q : V → Prop) : V :=
  sep (power (Vs α)) fun X => X ∩ sUnion a ∈ a ∧ Q (X ∩ α)

/-- **Remark 2.2** (`rem:2.2-le`). For every ordinal `α` and `a ∈ ℙ_{<α}` with `⋃ a` infinite, the
set of the `X ⊆ V_α` with `X ∩ ⋃ a ∈ a` and `|X ∩ α| ≤ |⋃ a|` is stationary. The paper prints `V_κ`
and `κ` for `V_α` and `α`. For a finite set `⋃ a` the statement is false
(`remark2_2_le_false_of_finite`). -/
theorem remark2_2_le (hα : IsOrd α) {a : V} (ha : a ∈ tow none α) (hω : omega ≼ᶜ sUnion a) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ sUnion a) := by
  sorry

/-- **Remark 2.2** (`rem:2.2-le`) for all conditions, with the bound `|⋃ a| + ℵ_0`. -/
theorem remark2_2_le_omega (hα : IsOrd α) {a : V} (ha : a ∈ tow none α) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ sUnion a ∪ omega) := by
  sorry

/-- **Remark 2.2** (`rem:2.2-le`) is false for the condition `{{0}}` and each limit ordinal
`α > ω`: a set closed under a suitable function contains all natural numbers. -/
theorem remark2_2_le_false_of_finite (h : Suits none α) :
    upair (upair ∅ ∅) (upair ∅ ∅) ∈ tow none α ∧ ¬ IsStatIn (power (Vs α)) (Vs α)
      (traceSet α (upair (upair ∅ ∅) (upair ∅ ∅)) fun Y => Y ≼ᶜ upair (∅ : V) ∅) := by
  sorry

/-- **Remark 2.2** (`rem:2.2-eq`). If `κ` is completely Jónsson, then for every infinite cardinal
`λ` with `|⋃ a| ≤ λ ≤ κ`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = λ` is
stationary. -/
theorem remark2_2_eq (hκ : IsComplJonsson κ) {a : V} (ha : a ∈ tow none κ) (hl : IsCard l)
    (hω : omega ⊆ l) (hal : sUnion a ≼ᶜ l) (hlκ : l ⊆ κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (traceSet κ a fun Y => Y ≼ᶜ l ∧ l ≼ᶜ Y) := by
  sorry

/-- **Remark 2.2** (`rem:2.2-local`). The statement "`κ` is completely Jónsson" is computed in
`V_{κ+1}`: some formula, the same for all models and all ordinals `κ`, is true of `κ` in `V_{κ+1}`
if and only if `κ` is completely Jónsson. -/
theorem remark2_2_local : ∃ φ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (κ : V) (x : setSub (Vs (succ κ))), IsOrd κ →
      x.val = κ → (IsComplJonsson κ ↔ φ.Realize default ![x]) := by
  sorry

/-- The defining property of completely Jónsson cardinals without the inaccessibility: for all
`a ∈ ℙ_{<κ}`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary. -/
def JonssonProp (κ : V) : Prop :=
  ∀ a, a ∈ tow none κ → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a)

/-- **Exercise 2.3** (`ex:2.3`). An uncountable cardinal with the defining property of completely
Jónsson cardinals is a strong limit, and a `ℶ`-fixed point. -/
theorem exercise2_3 (hκ : IsCard κ) (hω : omega ∈ κ) (h : JonssonProp κ) :
    (∀ γ, γ ∈ κ → SizeLt (power γ) κ) ∧ IsBethFixed κ := by
  sorry

/-- **Exercise 2.3** (`ex:2.3-cof`). The property does not imply uncountable cofinality: every limit
of measurable cardinals of cofinality `ω` has it. -/
theorem exercise2_3_cof (hκ : IsLim κ) (hm : ∀ β, β ∈ κ → ∃ m, m ∈ κ ∧ β ∈ m ∧ IsMeasurable m)
    (hc : cof κ = omega) : IsCard κ ∧ omega ∈ κ ∧ JonssonProp κ := by
  sorry

/-- **Theorem 2.4** (`thm:2.4`). Measurable cardinals are completely Jónsson, and are limits of
completely Jónsson cardinals. -/
theorem theorem2_4 (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l := by
  sorry

/-- `κ` is a limit of completely Jónsson cardinals. -/
def IsLimJonsson (κ : V) : Prop :=
  IsLim κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l

/-- **Theorem 2.5** (`thm:2.5`). If `κ` is a limit of completely Jónsson cardinals and `j` is a
generic elementary embedding derived from forcing with `ℙ_{<κ}`, then `j(λ) = λ` for cofinally many
`λ < κ`. -/
theorem theorem2_5 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ (uf G).j l = wf G l := by
  sorry

/-- **Theorem 2.5** (`thm:2.5-reg`). If moreover `κ` is regular, then `j(κ) = κ`. -/
theorem theorem2_5_reg (hκ : IsLimJonsson κ) (hr : IsReg κ) {h : Suits none κ}
    (G : Generic (towF none κ h)) : IsOrdOf G ((uf G).j κ) κ := by
  sorry

/-- **Remark 2.6** (`rem:2.6`). If `κ` is a limit of completely Jónsson cardinals and
`G ⊆ ℙ_{<κ}` is a generic filter, then `V_κ` is not an element of `Ult(V, G)`. -/
theorem remark2_6 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ¬ ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ x, x ∈ Vs κ ∧ z = wf G x := by
  sorry

/-- **Exercise 2.7** (`ex:2.7`). If `δ` is a limit of completely Jónsson cardinals, then `ℙ_{<δ}`
does not have the `δ`-chain condition: it has an antichain of size `δ`. -/
theorem exercise2_7 {δ : V} (hδ : IsLimJonsson δ) : ∃ A, IsAnti (tow none δ) A ∧ δ ≼ᶜ A := by
  sorry

end Larson2012
