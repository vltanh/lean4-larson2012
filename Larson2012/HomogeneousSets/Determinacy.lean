module

public import Larson2012.External.Martin.CoanalyticSets
public import Larson2012.External.Martin.HomogeneousGames
public import Larson2012.External.MartinSteel.Complements

/-!
# Homogeneously Suslin sets and determinacy (Section 8, 8.5 to 8.9)

The results 8.7 to 8.9 are cited in the paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ δ A : V}

/-- **Theorem 8.7** (`thm:8.7`, Martin). If `κ` is a measurable cardinal, then coanalytic sets are
`κ`-homogeneously Suslin. -/
theorem theorem8_7 (hκ : IsMeasurable κ) (hA : IsCoanalytic A) : IsHomSuslin κ A :=
  isHomSuslin_of_isCoanalytic hκ hA

/-- **Theorem 8.8** (`thm:8.8`, Martin). Homogeneously Suslin subsets of `ω^ω` are determined. -/
theorem theorem8_8 {ω₁ : V} (h1 : IsOmega1 ω₁) (hA : IsHomSuslin ω₁ A) : IsDet omega evs A :=
  hA.isDet h1 evs

/-- **Theorem 8.9** (`thm:8.9`, Martin and Steel). If `δ` is a Woodin cardinal and `A ⊆ ω^ω` is
`δ⁺`-weakly homogeneously Suslin, then `ω^ω ∖ A` is `<δ`-homogeneously Suslin. The paper prints
"weakly homogeneously Suslin", which is `ℵ_1`-weakly homogeneously Suslin; with this hypothesis the
theorem would give the determinacy of `Π¹_2` sets from one Woodin cardinal and a measurable cardinal
below it. -/
theorem theorem8_9 (hδ : IsWoodin δ) (hA : IsWHomSuslin (csucc δ) A) :
    IsHomSuslinLt δ (Rl V \ A) :=
  hA.isHomSuslinLt_compl hδ

/-- **Before Theorem 8.7** (`rem:8.6-projective`). If there are `m` Woodin cardinals below a
measurable cardinal, then all `Π¹_{m+1}` sets are determined. -/
theorem remark8_6_projective {m : ℕ} {d : Fin m → V} (hd : ∀ i, IsWoodin (d i))
    (hi : ∀ i i', i < i' → d i ∈ d i') (hκ : IsMeasurable κ) (hdκ : ∀ i, d i ∈ κ)
    (hA : IsPiSucc m A) : IsDet omega evs A := by
  sorry

/-- **Before Theorem 8.7** (`rem:8.6-limit`). If `λ` is a limit of Woodin cardinals, then the
`<λ`-weakly homogeneously Suslin sets are exactly the `<λ`-homogeneously Suslin sets. -/
theorem remark8_6_limit {l : V} (hl : IsOrd l) (h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) :
    IsWHomSuslinLt l A ↔ IsHomSuslinLt l A := by
  sorry

end Larson2012
