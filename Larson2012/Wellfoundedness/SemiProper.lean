module

public import Larson2012.CompletelyJonsson.Antichains

/-!
# Semi-proper sets of conditions (Section 3, 3.1 to 3.7)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ D : V}

/-- **After Definition 3.1** (`rem:3.1-subset`). `ℚ^γ_{<κ} ⊆ ℙ_{<κ}`. -/
theorem remark3_1_subset (γ κ : V) : tow (some γ) κ ⊆ tow none κ := fun _ ha =>
  mem_tow_none.2 ⟨(mem_tow.1 ha).1, (mem_tow.1 ha).2.1⟩

/-- **After Definition 3.1** (`rem:3.1-size`). For `D ⊆ ℚ^γ_{<κ}` and `X ∈ sp(D)` with `|X| ≥ γ`, the
set `Y` can be chosen of the same size as `X`. The hypothesis `|X| ≥ γ` is needed, because `Y`
contains a set of size `γ`. -/
theorem remark3_1_size (hκ : IsBethFixed κ) {γ X : V} (hD : D ⊆ tow (some γ) κ)
    (hX : X ∈ sp κ D) (hγ : γ ≼ᶜ X) (hω : omega ⊆ γ) :
    ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y ∧ Y ≼ᶜ X ∧ X ≼ᶜ Y := by
  sorry

/-- **Exercise 3.2** (`ex:3.2`). If `α > ω` is a limit ordinal that is not a `ℶ`-fixed point, and
`ℙ_{<α}` contains an antichain not contained in `ℙ_{<β}` for any `β < α`, then some predense subset of
`ℙ_{<α}` is not semi-proper. The paper defines semi-proper sets only for `ℶ`-fixed points; here the
same definition is used for the limit ordinal `α`. -/
theorem exercise3_2 (h : Suits none α) (hα : ¬ IsBethFixed α)
    (hA : ∃ A, IsAnti (tow none α) A ∧ ∀ β, β ∈ α → ¬ A ⊆ Vs β) :
    ∃ D, Predense (tow none α) D ∧ ¬ IsSemiProper α D := by
  sorry

/-- **Exercise 3.3** (`ex:3.3`). Every semi-proper subset of `ℙ_{<κ}` is predense. -/
theorem exercise3_3 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) (hs : IsSemiProper κ D) :
    Predense (tow none κ) D := by
  sorry

/-- **Exercise 3.3** (`ex:3.3-size`) for the size-`γ` tower. -/
theorem exercise3_3_size {γ : V} (hκ : IsBethFixed κ) (h : Suits (some γ) κ) (hγ : γ ∈ κ)
    (hD : D ⊆ tow (some γ) κ) (hs : IsSemiProperFor (some γ) κ D) :
    PredenseIn (some γ) κ D := by
  sorry

/-- **Exercise 3.4** (`ex:3.4`). Every predense subset of `ℙ_{<κ}` in `V_κ` is semi-proper, and the
set `Y` in the definition can be `X` itself. -/
theorem exercise3_4 (hκ : IsBethFixed κ) (hD : Predense (tow none κ) D) (hDκ : D ∈ Vs κ) :
    IsSemiProper κ D ∧ ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧
      ∀ X, X ∈ c → CapturesBy κ (Vs (succ κ)) D X X := by
  sorry

/-- **Exercise 3.4** (`ex:3.4-size`) for the size-`γ` tower. -/
theorem exercise3_4_size {γ : V} (hκ : IsBethFixed κ) (h : Suits (some γ) κ) (hγ : γ ∈ κ)
    (hD : PredenseIn (some γ) κ D) (hDκ : D ∈ Vs κ) : IsSemiProperFor (some γ) κ D := by
  sorry

/-- The property of the extension lemma 3.5 for `V_l`: every `X ≺ V_l` of size less than `κ` with
`κ, D ∈ X` has an extension `Y ≺ V_l` that end-extends it below `V_κ` and captures an element of
`D`. -/
def ExtendsIn (κ D l : V) : Prop := ∀ X, IsElemSub X (Vs l) → SizeLt X κ → κ ∈ X → D ∈ X →
  ∃ Y, CapturesBy κ (Vs l) D X Y

/-- **Lemma 3.5** (`lem:3.5`). Let `κ` be a `ℶ`-fixed point and `D ⊆ ℙ_{<κ}`. Then `D` is semi-proper
if and only if, for every regular cardinal `λ > κ`, each `X ≺ V_λ` with `κ, D ∈ X` and `|X| < κ` has an
extension `Y ≺ V_λ` such that `Y ∩ V_κ` end-extends `X ∩ V_κ` and `Y ∩ ⋃ d ∈ d` for some
`d ∈ Y ∩ D`. -/
theorem lemma3_5 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ∀ l, IsReg l → κ ∈ l → ExtendsIn κ D l := by
  sorry

/-- The set `Y` in the proof of Lemma 3.5: the values `f(a)` of the functions `f ∈ X` with domain
`V_κ` at the elements `a` of `W ∩ V_κ`. -/
noncomputable def valuesAt (κ X W : V) : V :=
  bigU (sep X fun f => IsFn f (Vs κ)) fun f => repl (W ∩ Vs κ) (app f)

/-- **Proof of Lemma 3.5** (`lem:3.5-proof`). For `X ≺ V_λ` with `κ, D ∈ X` and a set `W ≺ V_{κ+1}` that
extends `X ∩ V_{κ+1}` as in the definition of `sp(D)`, the set of the values `f(a)`, for `f ∈ X` with
domain `V_κ` and `a ∈ W ∩ V_κ`, extends `X` in the same way. -/
theorem lemma3_5_values (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) {l X W : V} (hl : IsLim l)
    (hκl : κ ∈ l) (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X) (hDX : D ∈ X)
    (hW : CapturesBy κ (Vs (succ κ)) D (X ∩ Vs (succ κ)) W) :
    CapturesBy κ (Vs l) D X (valuesAt κ X W) := by
  sorry

/-- **Exercise 3.6** (`ex:3.6`). Lemma 3.5 also holds for `λ = κ + ω`, the least limit ordinal above
`κ`. -/
theorem exercise3_6 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ExtendsIn κ D (lst fun l => IsLim l ∧ κ ∈ l) := by
  sorry

/-- The set `D` of Exercise 3.7: the conditions `a` such that `X ∩ C` is cofinal in `X ∩ Ord` for
every `X ∈ a`. -/
noncomputable def cofSet (o : Option V) (α C : V) : V :=
  sep (tow o α) fun a => ∀ X, X ∈ a → ∀ β, β ∈ X → IsOrd β → ∃ γ, γ ∈ X ∧ γ ∈ C ∧ β ⊆ γ

/-- **Exercise 3.7** (`ex:3.7-predense`). Let `C` be a club in the limit ordinal `α` of uncountable
cofinality. The set of the conditions `a` of `ℙ_{<α}`, or of `ℚ^κ_{<α}`, such that `X ∩ C` is cofinal
in `X ∩ Ord` for every `X ∈ a`, is predense. -/
theorem exercise3_7_predense (h : Suits o α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α) :
    Predense (tow o α) (cofSet o α C) := by
  sorry

/-- **Exercise 3.7** (`ex:3.7-false`). The second claim of the exercise, that `κ ∈ C` whenever
`D ∩ ℙ_{<κ}` is semi-proper, is false for the set `D` of the paper: `D ∩ ℙ_{<κ}` is semi-proper for
every `ℶ`-fixed point `κ < α` and every club `C`. It contains the condition `{{x}}`, where `x = {1}` is
not an ordinal. -/
theorem exercise3_7_false (h : Suits none α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α)
    (hκ : IsBethFixed κ) (hκα : κ ∈ α) : IsSemiProper κ (cofSet none α C ∩ Vs κ) := by
  sorry

/-- **Exercise 3.7** (`ex:3.7`), corrected: for a club `C` in the limit ordinal `α` of uncountable
cofinality, some predense `D ⊆ ℙ_{<α}` has the property that `κ ∈ C` for every `ℶ`-fixed point `κ < α`
such that `D ∩ ℙ_{<κ}` is semi-proper. -/
theorem exercise3_7 (h : Suits none α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α) :
    ∃ D, Predense (tow none α) D ∧
      ∀ κ, IsBethFixed κ → κ ∈ α → IsSemiProper κ (D ∩ Vs κ) → κ ∈ C := by
  sorry

/-- **Exercise 3.7** (`ex:3.7-size`), corrected, for the size-`l` tower: this holds if some antichain
below `[l]^l` is not contained in `V_β` for any `β < α`. -/
theorem exercise3_7_size {l : V} (h : Suits (some l) α) (hl : l ∈ α) (hc : omega ∈ cof α) {C : V}
    (hC : IsClubOrd C α) (hA : ∃ A, IsAnti (tow (some l) α) A ∧ (∀ a, a ∈ A → Pr a (pkEq l l)) ∧
      ∀ β, β ∈ α → ¬ A ⊆ Vs β) :
    ∃ D, Predense (tow (some l) α) D ∧ ∀ κ, IsBethFixed κ → l ∈ κ → κ ∈ α →
      IsSemiProperFor (some l) κ (D ∩ Vs κ) → κ ∈ C := by
  sorry

end Larson2012
