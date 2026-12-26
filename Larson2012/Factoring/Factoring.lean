module

public import Larson2012.ForcingApplications.Examples

/-!
# Factoring the stationary tower (Section 5)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α β δ κ : V}

/-- The set of the `X ⊆ V_{δ+1}` that are **generic** for the tower with the parameter `o` below `δ`:
`X ≺ V_{δ+1}`, and for every predense set `D ∈ X` of conditions there is `d ∈ X ∩ D` with
`X ∩ ⋃ d ∈ d`. -/
noncomputable def selfGen (o : Option V) (δ : V) : V :=
  sep (power (Vs (succ δ))) fun X => IsElemSub X (Vs (succ δ)) ∧
    ∀ D, D ∈ X → Predense (tow o δ) D → ∃ d, d ∈ X ∧ d ∈ D ∧ X ∩ sUnion d ∈ d

/-- **Lemma 5.1** (`lem:5.1-stat`). Suppose that `δ` is a Woodin cardinal. Let `a` be the set of the
`X ≺ V_{δ+1}` such that for every predense `D ⊆ ℚ_{<δ}` in `X` there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`.
Then `a` is stationary, and it is compatible with every element of `ℚ_{<δ}`. The countable elements
of `a` suffice for this. -/
theorem lemma5_1_stat (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    ∀ b, b ∈ tow (some omega) δ → IsStatIn (pkEq (Vs (succ δ)) omega) (Vs (succ δ))
      (sep (selfGen (some omega) δ) fun X => X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b) := by
  sorry

/-- **Lemma 5.1** (`lem:5.1`). Suppose moreover that `α > δ` is a limit ordinal and `G ⊆ ℙ_{<α}` is a
generic filter. Then `a ∈ G` if and only if `G ∩ ℚ_{<δ}` is a `V`-generic filter for `ℚ_{<δ}`. -/
theorem lemma5_1 (hδ : IsWoodin δ) (hα : δ ∈ α) {h : Suits none α} (G : Generic (towF none α h)) :
    selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
      {d | d ∈ G ∧ d ∈ tow (some omega) δ} := by
  sorry

/-- **Remark 5.2** (`rem:5.2`). In Lemma 5.1, `ℙ_{<α}` can be replaced by the partial order `ℚ_{<α}`,
with the countable elements of `a`. -/
theorem remark5_2 (hδ : IsWoodin δ) (hα : δ ∈ α) {h : Suits (some omega) α}
    (G : Generic (towF (some omega) α h)) :
    selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) omega ∈ G ↔
      IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ} := by
  sorry

/-- **Remark 5.2** (`rem:5.2-size`). For an infinite cardinal `κ < δ`, `ℙ_{<α}` can be replaced by
`ℚ^κ_{<α}` if `ℚ_{<δ}` is replaced by `ℚ^κ_{<δ}`, for the generic filters that contain `[κ]^κ`: the set
of the elements of `a` of size `κ` belongs to `G` if and only if `G ∩ ℚ^κ_{<δ}` is `V`-generic. For an
uncountable `κ` the filter `G` contains no element of `ℚ_{<δ}`, because the elements of the
conditions in `G` have size `κ`. -/
theorem remark5_2_size (hδ : IsWoodin δ) (hα : δ ∈ α) (hκδ : κ ∈ δ) {h : Suits (some κ) α}
    (G : Generic (towF (some κ) α h)) (hG : MeetsSize G) :
    IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ))
      (sep (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ) fun X => κ ≼ᶜ X ∩ κ) ∧
    (sep (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ) (fun X => κ ≼ᶜ X ∩ κ) ∈ G ↔
      IsGen (tow (some κ) δ) (towerRel (tow (some κ) δ)) {d | d ∈ G ∧ d ∈ tow (some κ) δ}) := by
  sorry

/-- `d` enumerates an increasing `ω`-sequence of Woodin cardinals. -/
def IsWoodinSeq (d : V) : Prop := IsFn d omega ∧ (∀ i, i ∈ (omega : V) → IsWoodin (app d i)) ∧
  ∀ i, i ∈ (omega : V) → app d i ∈ app d (succ i)

/-- The supremum of the values of the sequence `d` on `ω`. -/
noncomputable def supSeq (d : V) : V := sUnion (ran d)

/-- The set of the `X ≺ V_{λ+1}` with `⟨δ_i : i < ω⟩ ∈ X` that are generic for the towers with the
parameter `o` below all `δ_i`. -/
noncomputable def selfGenSeq (o : Option V) (d : V) : V :=
  sep (power (Vs (succ (supSeq d)))) fun X => IsElemSub X (Vs (succ (supSeq d))) ∧ d ∈ X ∧
    ∀ i, i ∈ (omega : V) → ∀ D, D ∈ X → Predense (tow o (app d i)) D →
      ∃ e, e ∈ X ∧ e ∈ D ∧ X ∩ sUnion e ∈ e

/-- **Exercise 5.3** (`ex:5.3-countable`), corrected, for countable sets: for an increasing sequence
`⟨δ_i : i < ω⟩` of Woodin cardinals with supremum `λ`, the set of the countable `X ≺ V_{λ+1}` with
`⟨δ_i : i < ω⟩ ∈ X` such that, for all `i < ω` and every predense `D ⊆ ℚ_{<δ_i}` in `X`, there is
`d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`, is stationary. -/
theorem exercise5_3_countable {d : V} (hd : IsWoodinSeq d) :
    IsStatIn (pkEq (Vs (succ (supSeq d))) omega) (Vs (succ (supSeq d)))
      (selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega) := by
  sorry

/-- **Exercise 5.3** (`ex:5.3`), corrected, for the full towers `ℙ_{<δ_i}`: the set of the
`X ≺ V_{λ+1}` with `|X ∩ V_{δ_i}| < δ_i` for all `i < ω` that contain the sequence and are generic for
the towers `ℙ_{<δ_i}` is stationary. The paper prints "of cardinality less than `δ_0`", for which the
statement is false (`exercise5_3_false`). -/
theorem exercise5_3 {d : V} (hd : IsWoodinSeq d) :
    IsStatIn (power (Vs (succ (supSeq d)))) (Vs (succ (supSeq d))) (sep (selfGenSeq none d) fun X =>
      ∀ i, i ∈ (omega : V) → SizeLt (X ∩ Vs (app d i)) (app d i)) := by
  sorry

/-- **Exercise 5.3** (`ex:5.3-false`) as printed is false: no `X` of size less than `δ_0` that
contains `δ_0` is generic for `ℙ_{<δ_1}`. The set of the conditions in `ℙ_{<δ_1}` whose elements have
size at least `δ_0` is predense, because `δ_1` is a limit of completely Jónsson cardinals. -/
theorem exercise5_3_false {d : V} (hd : IsWoodinSeq d) :
    ¬ IsStatIn (power (Vs (succ (supSeq d)))) (Vs (succ (supSeq d)))
      (sep (selfGenSeq none d) fun X => SizeLt X (app d ∅)) := by
  sorry

/-- **Remark 5.4** (`rem:5.4`). Suppose that `α < β` are limit ordinals greater than `ω`, and that
`G ⊆ ℙ_{<β}` is a generic filter such that `G' = G ∩ ℙ_{<α}` is `V`-generic for `ℙ_{<α}`. Then the
embedding `k : Ult(V, G') → Ult(V, G)` with `k([f]_{G'}) = [f]_G` is elementary, commutes with the
generic embeddings, and has critical point at least `α`. The same holds for the towers `ℚ^κ_{<β}`. The
paper prints `G ⊆ ℙ_{<α}` for `G ⊆ ℙ_{<β}`. -/
theorem remark5_4 (hαβ : α ∈ β) {h : Suits o β} {h' : Suits o α} (G : Generic (towF o β h))
    (G' : Generic (towF o α h')) (hG : ∀ a, a ∈ G' ↔ a ∈ G ∧ a ∈ tow o α) :
    ∃ k : (uf G').Ult ↪ₑ[L] (uf G).Ult, (∀ f a, a ∈ G' → IsFn f a → k (cl G' f) = cl G f) ∧
      (∀ x, k ((uf G').j x) = (uf G).j x) ∧ ∀ x, x ∈ Vs α → k (wf G' x) = wf G x := by
  sorry

end Larson2012
