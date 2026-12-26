module

public import Larson2012.CompletelyJonsson.Basic

/-!
# Antichains in stationary towers (Section 2, 2.8 to 2.10)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ δ : V}

/-- **Example 2.8** (`ex:2.8-stat`). Let `κ` be an infinite cardinal and let `I` be a set of
measurable cardinals above `κ` such that no member of `I` is a limit of members of `I`. For each
`λ ∈ I`, let `A_λ` be a stationary subset of `λ` whose points have the cofinality of `κ`. Then, for
every regular cardinal `ρ > κ`, the set of the elementary submodels `X` of `V_ρ` of size `κ` with
`sup(X ∩ λ) ∈ A_λ` for all `λ ∈ I ∩ X` is stationary. -/
theorem example2_8_stat {I A ρ : V} (hκ : IsCard κ) (hω : omega ⊆ κ)
    (hI : ∀ l, l ∈ I → κ ∈ l ∧ IsMeasurable l)
    (hd : ∀ l, l ∈ I → ∃ β, β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β)
    (hA : ∀ l, l ∈ I → (∀ β, β ∈ app A l → β ∈ l ∧ cof β = cof κ) ∧
      ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ β ∈ app A l)
    (hρ : IsReg ρ) (hκρ : κ ∈ ρ) :
    IsStatIn (pkEq (Vs ρ) κ) (Vs ρ) (sep (pkEq (Vs ρ) κ) fun X => IsElemSub X (Vs ρ) ∧
      ∀ l, l ∈ I → l ∈ X → sUnion (X ∩ l) ∈ app A l) := by
  sorry

/-- **Example 2.8** (`ex:2.8`). If `κ` and `δ` are cardinals, `κ` is infinite, `α > κ` is a limit
ordinal and there are `δ` many measurable cardinals in the interval `(κ, α)`, then `ℚ^κ_{<α}` has an
antichain of size `δ`, so it does not have the `δ`-chain condition. -/
theorem example2_8 (h : Suits (some κ) α) (hκα : κ ∈ α) (hδ : IsCard δ)
    (hm : δ ≼ᶜ sep α fun l => κ ∈ l ∧ IsMeasurable l) :
    ∃ A, IsAnti (tow (some κ) α) A ∧ δ ≼ᶜ A := by
  sorry

/-- The set of the `X ∈ S` with `D ∈ X` that capture no element of `D`: for all `d ∈ D ∩ X`,
`X ∩ ⋃ d ∉ d`. -/
noncomputable def missSet (S D : V) : V :=
  sep S fun X => D ∈ X ∧ ∀ d, d ∈ D → d ∈ X → X ∩ sUnion d ∉ d

/-- The set of the subsets of `X` of size less than `|X|`. -/
noncomputable def smaller (X : V) : V := sep (power X) fun A => ¬ X ≼ᶜ A

/-- **Exercise 2.9** (`ex:2.9`). Let `D ⊆ ℙ_{<α} ∩ V_β`, where `ω ≤ β < α`, and let `a` be the set of
the `X ⊆ V_{β+1}` of size less than `|V_{β+1}|` with `D ∈ X` and `X ∩ ⋃ d ∉ d` for all `d ∈ D ∩ X`.
Then `a` is stationary if and only if `D` is not predense in `ℙ_{<α}`. If `a` is stationary, then it
is incompatible with each element of `D`.

The paper prints "for all `d ∈ D`" and "of size less than `|V_β|`". Both make the statement false
(`exercise2_9_false_all`, `exercise2_9_false_size`). The set `a` is meant as a stationary subset of `P(V_{β+1})`. -/
theorem exercise2_9 (h : Suits none α) {β D : V} (hβ : β ∈ α) (hω : omega ⊆ β)
    (hD : D ⊆ tow none α) (hDβ : D ⊆ Vs β) :
    (IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (missSet (smaller (Vs (succ β))) D) ↔
      ¬ Predense (tow none α) D) ∧
    (IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (missSet (smaller (Vs (succ β))) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow none α ∧
        Pr c (missSet (smaller (Vs (succ β))) D) ∧ Pr c d) := by
  sorry

/-- **Exercise 2.9** (`ex:2.9`) with the printed bound on the size is false for `β = ω` and `D = ∅`:
`∅` is not predense, and the set of the finite `X ⊆ V_{ω+1}` with `∅ ∈ X` is not stationary. -/
theorem exercise2_9_false_size (h : Suits none α) : ¬ Predense (tow none α) ∅ ∧
    ¬ Stat (sep (power (Vs (succ omega))) fun X => ¬ Vs (omega : V) ≼ᶜ X ∧ (∅ : V) ∈ X) := by
  sorry

/-- **Exercise 2.9** (`ex:2.9`) with the printed condition "`X ∩ ⋃ d ∉ d` for all `d ∈ D`" is false:
for some `D` that is not predense, no stationary set of `X` satisfies it. -/
theorem exercise2_9_false_all (h : Suits none α) {β : V} (hβ : β ∈ α) (hω : omegaAdd omega ⊆ β) :
    ∃ D, D ⊆ tow none α ∧ D ⊆ Vs β ∧ ¬ Predense (tow none α) D ∧
      ¬ IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (sep (smaller (Vs (succ β))) fun X =>
        D ∈ X ∧ ∀ d, d ∈ D → X ∩ sUnion d ∉ d) := by
  sorry

/-- **Exercise 2.9** (`ex:2.9-size`) for the size-`κ` tower: the set `a` is stationary if and only if
some condition below `[V_{β+1}]^κ` is incompatible with each element of `D`, and `a` is such a
condition if it is stationary. For `κ = ω` this says that `D` is not predense
(`exercise2_9_countable`). -/
theorem exercise2_9_size (h : Suits (some κ) α) {β D : V} (hβ : β ∈ α)
    (hκβ : κ ≼ᶜ Vs (succ β)) (hD : D ⊆ tow (some κ) α) (hDβ : D ⊆ Vs β) :
    (IsStatIn (pkEq (Vs (succ β)) κ) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) κ) D) ↔
      ∃ e, e ∈ tow (some κ) α ∧ Pr e (pkEq (Vs (succ β)) κ) ∧
        ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some κ) α ∧ Pr c e ∧ Pr c d) ∧
    (IsStatIn (pkEq (Vs (succ β)) κ) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) κ) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some κ) α ∧
        Pr c (missSet (pkEq (Vs (succ β)) κ) D) ∧ Pr c d) := by
  sorry

/-- **Exercise 2.9** (`ex:2.9-size`) for the countable tower. -/
theorem exercise2_9_countable (h : Suits (some omega) α) {β D : V} (hβ : β ∈ α) (hω : omega ⊆ β)
    (hD : D ⊆ tow (some omega) α) (hDβ : D ⊆ Vs β) :
    IsStatIn (pkEq (Vs (succ β)) omega) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) omega) D) ↔ ¬ Predense (tow (some omega) α) D := by
  sorry

/-- The lift of the condition `a` to the least level in `C`: the set of the `X ∈ subs o (V_γ)` with
`X ∩ ⋃ a ∈ a`, for the least `γ ∈ C` with `a ⊆ V_γ`. -/
noncomputable def liftC (o : Option V) (C a : V) : V :=
  sep (subs o (Vs (lst fun γ => γ ∈ C ∧ a ⊆ Vs γ))) fun X => X ∩ sUnion a ∈ a

/-- **Exercise 2.10** (`ex:2.10-equiv`). Let `C` be a club of limit ordinals in the strongly
inaccessible cardinal `δ`. Then each condition `a` of `ℙ_{<δ}` or `ℚ^κ_{<δ}` is equivalent to its
lift to the least possible level in `C`, so that the lifts of the elements of an antichain form an
antichain. -/
theorem exercise2_10_equiv (h : Suits o δ) (hδ : IsInacc δ) {C : V} (hC : IsClubOrd C δ)
    (hCl : ∀ γ, γ ∈ C → IsLim γ) :
    (∀ a, a ∈ tow o δ → liftC o C a ∈ tow o δ ∧ EquivIn (tow o δ) a (liftC o C a)) ∧
    ∀ A, IsAnti (tow o δ) A → IsAnti (tow o δ) (repl A (liftC o C)) := by
  sorry

/-- **Exercise 2.10** (`ex:2.10`). Let `B` be the set of the lifts of the elements of an antichain
of size `δ` in `ℙ_{<δ}` to levels in `C`. If `κ < δ` is not in `C`, then `B ∩ ℙ_{<κ}` is not predense
in `ℙ_{<κ}`. -/
theorem exercise2_10 (h : Suits none δ) (hδ : IsInacc δ) {C A : V} (hC : IsClubOrd C δ)
    (hCl : ∀ γ, γ ∈ C → IsLim γ) (hA : IsAnti (tow none δ) A) (hAδ : δ ≼ᶜ A)
    (hκ : Suits none κ) (hκδ : κ ∈ δ) (hκC : κ ∉ C) :
    ¬ Predense (tow none κ) (repl A (liftC none C) ∩ Vs κ) := by
  sorry

/-- **Exercise 2.10** (`ex:2.10-size`) for the size-`l` tower. For an uncountable `l`, the elements
of the antichain are assumed to be below the condition `[l]^l`. -/
theorem exercise2_10_size {l : V} (h : Suits (some l) δ) (hδ : IsInacc δ) (hl : l ∈ δ) {C A : V}
    (hC : IsClubOrd C δ) (hCl : ∀ γ, γ ∈ C → IsLim γ) (hA : IsAnti (tow (some l) δ) A)
    (hAδ : δ ≼ᶜ A) (hAl : l = omega ∨ ∀ a, a ∈ A → Pr a (pkEq l l))
    (hκ : Suits (some l) κ) (hκδ : κ ∈ δ) (hκC : κ ∉ C) :
    ¬ Predense (tow (some l) κ) (repl A (liftC (some l) C) ∩ Vs κ) := by
  sorry

end Larson2012
