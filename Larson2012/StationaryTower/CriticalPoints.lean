module

public import Larson2012.StationaryTower.GenericEmbedding
public import SetModel.SetTheory.Constructible

/-!
# The critical point (Section 1, 1.14 to 1.23)

The critical point of the generic embedding `j : V → Ult(V, G)` is defined by `IsCritOf`, which does
not assume that `Ult(V, G)` is wellfounded. For an ordinal `l < α`, the critical point is `l` if and
only if `j(β) = β` for all `β < l` and `l < j(l)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ l : V} {h : Suits o α}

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

/-- **Remark 1.15** (`rem:1.15-forces`). The condition of Chang's Conjecture forces `j(ω₁) = ω₂`, in
`ℙ_{<α}` and in `ℚ^{ω₁}_{<α}`. -/
theorem remark1_15_forces {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) (hα : ω₂ ∈ α)
    (ho : o = none ∨ o = some ω₁) (G : Generic (towF o α h)) (hG : changSet ω₁ ω₂ ∈ G) :
    (uf G).j ω₁ = wf G ω₂ := by
  sorry

/-- **Lemma 1.16** (`lem:1.16`), first part: for a cardinal `λ < α` of uncountable cofinality and a
generic filter `G ⊆ ℙ_{<α}`, `λ ∈ G` if and only if `λ` is the critical point of the generic
embedding. -/
theorem lemma1_16_full {h : Suits none α} (G : Generic (towF none α h)) (hl : IsCard l)
    (hc : omega ∈ cof l) (hlα : l ∈ α) : l ∈ G ↔ IsCritOf (uf G).j l := by
  sorry

/-- **Lemma 1.16** (`lem:1.16`), second part: for a cardinal `λ ≤ κ⁺ < α` and a generic filter
`G ⊆ ℚ^κ_{<α}`, the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G` if and only if `λ` is the
critical point of the generic embedding. For an uncountable `κ` the hypothesis `[κ⁺]^κ ∈ G` is
needed. It follows from `MeetsSize G`, and it holds for all `G` if `κ = ω`. -/
theorem lemma1_16_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hl : IsCard l) (hlκ : l ⊆ csucc κ) (hα : csucc κ ∈ α) :
    sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l) ∈ G ↔ IsCritOf (uf G).j l := by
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

/-- **Lemma 1.17** (`lem:1.17`). If `κ` is a `ℶ`-fixed point and `G ⊆ ℙ_{<κ}` is a generic filter,
then some uncountable regular cardinal `λ < κ` belongs to `G`. -/
theorem lemma1_17 (hκ : IsBethFixed κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∃ l, l ∈ κ ∧ IsReg l ∧ omega ∈ l ∧ l ∈ G := by
  sorry

/-! ### Exercises on the critical point -/

/-- **Exercise 1.18** (`ex:1.18`). The generic elementary embedding induced by `ℙ_{<α}` always has a
critical point. -/
theorem exercise1_18 {h : Suits none α} (G : Generic (towF none α h)) :
    ∃ l, IsCritOf (uf G).j l := by
  sorry

/-- **Exercise 1.19** (`ex:1.19`). For a generic filter `G ⊆ ℚ^κ_{<α}`, with `κ⁺ < α`, there is an
ordinal `λ ≤ κ⁺` such that the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G`. For an
uncountable `κ` the hypothesis `[κ⁺]^κ ∈ G` is needed, as in Lemma 1.16: it follows from the
conclusion. -/
theorem exercise1_19 {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hα : csucc κ ∈ α) :
    ∃ l, IsOrd l ∧ l ⊆ csucc κ ∧ sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l) ∈ G := by
  sorry

/-- **Exercise 1.20** (`ex:1.20`). Forcing with `ℚ^κ_{<α}` below the condition `κ⁺ ∖ κ` adds
surjections from `κ` onto each `V_β`, for `0 < β < α`. -/
theorem exercise1_20 {h : Suits (some κ) α} (hα : csucc κ ∈ α) :
    csucc κ \ κ ∈ tow (some κ) α ∧ ∀ G : Generic (towF (some κ) α h), csucc κ \ κ ∈ G →
      ∀ β, β ∈ α → β ≠ ∅ → ∃ f : G.Ext, IsFunc f (G.chkEmb κ) (G.chkEmb (Vs β)) ∧
        ∀ y, y ∈ Vs β → ∃ ξ, ξ ∈ κ ∧ app f (G.chkEmb ξ) = G.chkEmb y := by
  sorry

/-- **Exercise 1.21** (`ex:1.21`). If `V = L` and `α > ω₁`, then some function `f : ω₁ → ω₁`
satisfies `[f]_G > β` for all `β < α`, for every generic filter `G ⊆ ℚ_{<α}`. Also
`j(ω₁) > [f]_G`. The domain of `f` in the countable tower is the condition `ω₁ ∖ ω`. -/
theorem exercise1_21 (hL : ∀ x : V, InL ∅ x) {ω₁ : V} (h1 : IsOmega1 ω₁) (hα : ω₁ ∈ α)
    {h : Suits (some omega) α} : ∃ f, IsFunc f (ω₁ \ omega) ω₁ ∧
      ∀ G : Generic (towF (some omega) α h), ω₁ \ omega ∈ G ∧ cl G f ∈ (uf G).j ω₁ ∧
        ∀ β, β ∈ α → wf G β ∈ cl G f := by
  sorry

/-- **Remark 1.22** (`rem:1.22`). Assume `V = L`. If the critical point of the generic embedding
induced by `ℙ_{<α}` or `ℚ^κ_{<α}` is a successor cardinal `γ⁺ < α`, then `Ult(V, G)` satisfies
`V = L` and contains a subset of `γ` that is not in `V`, and `j(γ⁺)` is ill-founded. -/
theorem remark1_22 (hL : ∀ x : V, InL ∅ x) (G : Generic (towF o α h)) {γ : V} (hγ : IsCard γ)
    (hγω : omega ⊆ γ) (hα : csucc γ ∈ α) (hc : IsCritOf (uf G).j (csucc γ)) :
    (∀ x : (uf G).Ult, InL ∅ x) ∧ (∃ u : (uf G).Ult, u ⊆ wf G γ ∧ ∀ x, x ∈ Vs α → u ≠ wf G x) ∧
      IllFounded G ((uf G).j (csucc γ)) := by
  sorry

/-- **Extra Credit 1.23** (`q:1.23`). The answer to the question is yes: if the limit ordinal
`α > ω` is not a `ℶ`-fixed point, then some condition of `ℙ_{<α}` forces that the critical point of
the generic embedding is at least `α`. The condition is `{V_β}` for some `β < α` with
`|V_β| ≥ |α|`. -/
theorem extraCredit1_23 (h : Suits none α) (hα : ¬ IsBethFixed α) :
    ∃ β, β ∈ α ∧ upair (Vs β) (Vs β) ∈ tow none α ∧
      ∀ G : Generic (towF none α h), upair (Vs β) (Vs β) ∈ G →
        (∀ γ, γ ∈ α → (uf G).j γ = wf G γ) ∧ ∀ l, IsCritOf (uf G).j l → α ⊆ l := by
  sorry

end Larson2012
