module

public import Larson2012.Tower

/-!
# Cardinals as conditions, and the beth function (Section 1, 1.14, 1.15 and before 1.17)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V}

/-! ### Cardinals as stationary sets -/

/-- **Exercise 1.14** (`ex:1.14-stat`). A cardinal `λ` of uncountable cofinality is a stationary
subset of `P(⋃ λ)`, and `⋃ λ = λ`. -/
theorem exercise1_14_stat (hl : IsCard l) (hc : omega ∈ cof l) : sUnion l = l ∧ Stat l := by
  sorry

/-- **Exercise 1.14** (`ex:1.14-club`), for club sets. The paper says that `λ` is club only if
`λ = ω₁`. With Definition 1.1 the set `λ` is never club in `P(λ)`, because `λ` itself is closed under
every function and is not an element of `λ`. -/
theorem exercise1_14_not_club (hl : IsCard l) (hc : omega ∈ cof l) : ¬ Club l := by
  sorry

/-- **Exercise 1.14** (`ex:1.14-club`), corrected: for a cardinal `λ` of uncountable cofinality,
some club of `P(λ)` is contained in `λ ∪ {λ}` if and only if `λ` contains a club of `[λ]^ω`, if and
only if `λ = ω₁`. -/
theorem exercise1_14_club (hl : IsCard l) (hc : omega ∈ cof l) :
    ((∃ c, IsClubIn (power l) l c ∧ c ⊆ succ l) ↔ IsOmega1 l) ∧
    ((∃ c, IsClubIn (pkEq l omega) l c ∧ c ⊆ l) ↔ IsOmega1 l) := by
  sorry

/-- **Exercise 1.14** (`ex:1.14-size`). For infinite cardinals `κ` and `λ`, the set `λ ∩ [λ]^κ` is
stationary in `[λ]^κ` only if `λ = κ⁺`. For `λ = κ⁺` it is stationary. -/
theorem exercise1_14_size (hκ : IsCard κ) (hκω : omega ⊆ κ) (hl : IsCard l) (hlω : omega ⊆ l) :
    IsStatIn (pkEq l κ) l (l ∩ pkEq l κ) ↔ l = csucc κ := by
  sorry

/-- The set of the subsets of `ω₂` of order type `ω₁`. Chang's Conjecture is the statement that it
is stationary. -/
noncomputable def changSet (ω₁ ω₂ : V) : V := sep (power ω₂) fun X => ot X = ω₁

/-- **Remark 1.15** (`rem:1.15`). If Chang's Conjecture holds, then `[ω₂]^{ω₁} ∖ ω₂` is
stationary. -/
theorem remark1_15 {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁)
    (hC : Stat (changSet ω₁ ω₂)) : IsStatIn (pkEq ω₂ ω₁) ω₂ (pkEq ω₂ ω₁ \ ω₂) := by
  sorry

/-! ### Fixed points of the beth function -/

/-- **Before Lemma 1.17** (`def:beth`). The cardinals `ℶ_α`: `ℶ_0 = ℵ_0`, `ℶ_{α+1} = 2^{ℶ_α}`, and
`ℶ_β` is the supremum of the `ℶ_α` for `α < β` when `β` is a limit ordinal. -/
theorem beth_spec : beth ∅ = (omega : V) ∧
    (∀ α : V, IsOrd α → beth (succ α) = card (power (beth α))) ∧
    ∀ β : V, IsLim β → beth β = bigU β beth := by
  sorry

/-- **Before Lemma 1.17** (`rem:beth-card`). For every ordinal `α`, `|V_{ω+α}| = ℶ_α`. -/
theorem card_Vs_omegaAdd {α : V} (hα : IsOrd α) : card (Vs (omegaAdd α)) = beth α := by
  sorry

/-- **Before Lemma 1.17** (`rem:beth-fixed`). An uncountable cardinal `κ` satisfies `ℶ_κ = κ` if and
only if `|V_κ| = κ`. For `κ = ω` the second condition holds and the first one does not. -/
theorem isBethFixed_iff {κ : V} (hκ : IsCard κ) (hω : omega ∈ κ) :
    IsBethFixed κ ↔ beth κ = κ := by
  sorry

end Larson2012
