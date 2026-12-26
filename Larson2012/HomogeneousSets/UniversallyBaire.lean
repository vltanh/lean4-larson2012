module

public import Larson2012.HomogeneousSets.Determinacy
public import Larson2012.HomogeneousSets.ComplementingTrees

/-!
# Universally Baire sets and weakly homogeneously Suslin sets (Section 8, 8.10 to 8.14)

The results 8.13 and 8.14 are cited in the paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {κ δ A : V}

/-- **Remark 8.12** (`rem:8.12`). For an infinite cardinal `κ`, the definition of `κ`-universally
Baire does not change if "by partial orders of cardinality at most `κ`" is replaced by
"by `Col(ω, κ)`". For a partial order `ℙ` of size at most `κ`, McAloon's theorem (Exercise 6.3)
gives that each extension by `ℙ` is contained in an extension by `Col(ω, κ)` (`extIn_colSeq`), and
that two trees project to complements is absolute between them.

The paper has any cardinal `κ`. For a finite `κ ≥ 2` the statement is false. A partial order with at
most `κ` elements adds nothing, so that every set of reals is `κ`-universally Baire. But `Col(ω, κ)`
adds a Cohen real, so that the second condition implies the property of Baire. -/
theorem remark8_12 (hκ : IsCard κ) (hω : omega ⊆ κ) : IsUBIn κ A ↔
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧ A = proj S γ ∧
      ComplProj (colSeq κ) S T γ :=
  ⟨fun ⟨γ, S, T, hγ, hS, hT, hA, h⟩ =>
    ⟨γ, S, T, hγ, hS, hT, hA, h _ (FinSeq_leC_ord hκ.1 hω)⟩,
  fun ⟨γ, S, T, hγ, hS, hT, hA, h⟩ =>
    ⟨γ, S, T, hγ, hS, hT, hA, fun _ hP => h.of_extIn hγ hS hT (extIn_colSeq hκ.1 hω hP)⟩⟩

/-- **Theorem 8.13** (`thm:8.13`, Martin and Solovay). If `κ` is a cardinal and `A ⊆ ω^ω` is
`κ`-weakly homogeneously Suslin, then `A` is `<κ`-universally Baire. -/
theorem theorem8_13 (hκ : IsCard κ) (hA : IsWHomSuslin κ A) : IsUBLt κ A := by
  sorry

/-- **Theorem 8.14** (`thm:8.14`, Woodin). Suppose that `δ` is a Woodin cardinal and that `S` and
`T` are trees on `ω × γ`, for some ordinal `γ`, such that `S` and `T` project to complements in all
generic extensions by `ℚ_{<δ}`. Then `p[S]` is `<δ`-weakly homogeneously Suslin. -/
theorem theorem8_14 (hδ : IsWoodin δ) {h : Suits (some omega) δ} {S T γ : V} (hγ : IsOrd γ)
    (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (hc : ComplProj (towF (some omega) δ h) S T γ) :
    IsWHomSuslinLt δ (proj S γ) := by
  sorry

/-- **Before Theorem 8.13** (`rem:8.12-limit`). If `λ` is a limit of Woodin cardinals, then the
`<λ`-weakly homogeneously Suslin subsets of `ω^ω` are exactly the `<λ`-universally Baire sets. -/
theorem remark8_12_limit {l : V} (hl : IsOrd l) (h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) :
    IsWHomSuslinLt l A ↔ IsUBLt l A := by
  sorry

end Larson2012
