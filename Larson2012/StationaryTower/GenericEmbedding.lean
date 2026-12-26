module

public import Larson2012.StationaryTower.GenericUltrapower

/-!
# The generic elementary embedding (Section 1, 1.11 to 1.13)

`im G X` is the element of `Ult(V, G)` represented by `Y ↦ X ∩ Y`, and `wf G x` is the element of
`Ult(V, G)` that is identified with `x ∈ V_α`. Lemma 1.11 says that `im G X = j[X]` and that `wf G`
is an isomorphism of `V_α` with a transitive part of `Ult(V, G)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}

/-- **Lemma 1.11(1)** (`lem:1.11.1`). For `a ∈ G` with `X ⊆ ⋃ a`, the function `Y ↦ X ∩ Y` on `a`
represents `j[X]` in `Ult(V, G)`. -/
theorem lemma1_11_1 (G : Generic (towF o α h)) {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a)
    (z : (uf G).Ult) : z ∈ cl G (lam a fun Y => X ∩ Y) ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  sorry

/-- **Lemma 1.11(1)** (`lem:1.11.1`) for `im G X`: it is `j[X]`, for every `X ∈ V_α`. -/
theorem lemma1_11_1_im (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (z : (uf G).Ult) :
    z ∈ im G X ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  sorry

/-- **Lemma 1.11(2)** (`lem:1.11.2`). The wellfounded part of `Ult(V, G)` contains `V_α`: the map
`wf G` is an isomorphism of `V_α` with a transitive part of `Ult(V, G)`. -/
theorem lemma1_11_2 (G : Generic (towF o α h)) :
    ∃ e : EndEmb (setSub (Vs α)) (uf G).Ult, ∀ x, e x = wf G x := by
  sorry

/-- **Proof of Lemma 1.11(2)** (`lem:1.11.2-collapse`). For a transitive set `X ∈ V_α`, the
transitive collapse of `j[X]` is `X`. -/
theorem lemma1_11_2_collapse (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (ht : IsTrans X) :
    ot (im G X) = wf G X ∧ ∀ x, x ∈ X → col (im G X) ((uf G).j x) = wf G x := by
  sorry

/-- **Lemma 1.11(3)** (`lem:1.11.3`). A condition `a` belongs to `G` if and only if
`j[⋃ a] ∈ j(a)`. -/
theorem lemma1_11_3 (G : Generic (towF o α h)) {a : V} (ha : a ∈ tow o α) :
    a ∈ G ↔ im G (sUnion a) ∈ (uf G).j a := by
  sorry

/-- **Lemma 1.11(4)** (`lem:1.11.4`). For each `β < α`, the set `G ∩ V_β` belongs to
`Ult(V, G)`. -/
theorem lemma1_11_4 (G : Generic (towF o α h)) {β : V} (hβ : β ∈ α) :
    ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ b, b ∈ G ∧ b ∈ Vs β ∧ z = wf G b := by
  sorry

/-- **Remark 1.12** (`rem:1.12`). Each `x ∈ V_α` is represented by the function that maps `Y` to the
image of `x` under the transitive collapse of `T ∩ Y`, on any `a ∈ G` with `T ⊆ ⋃ a`, where `T` is a
transitive set with `x ∈ T`.

The paper prints "the transitive collapse of `X ∩ Y`". This represents `X` only if `X` is
transitive: for `X = {1}` the collapse of `X ∩ Y` is `{0}` for almost all `Y`
(`remark1_12_transitive`). -/
theorem remark1_12_wf (G : Generic (towF o α h)) {T x a : V} (hT : IsTrans T) (hx : x ∈ T)
    (ha : a ∈ G) (hTa : T ⊆ sUnion a) : wf G x = cl G (lam a fun Y => col (T ∩ Y) x) := by
  sorry

/-- **Remark 1.12** (`rem:1.12`) as printed, for transitive sets: `X` is represented by the function
that maps `Y` to the transitive collapse of `X ∩ Y`. This holds for `X ∈ V_α` if and only if `X` is
transitive. -/
theorem remark1_12_transitive (G : Generic (towF o α h)) {X a : V} (ha : a ∈ G)
    (hX : X ⊆ sUnion a) : wf G X = cl G (lam a fun Y => ot (X ∩ Y)) ↔ IsTrans X := by
  sorry

/-- **Remark 1.12** (`rem:1.12-form`). Each element `[f]_G` of `Ult(V, G)`, for a function `f` with
domain `a ∈ G`, has the form `j(f)(j[⋃ a])`. -/
theorem remark1_12_form (G : Generic (towF o α h)) {f a : V} (ha : a ∈ G) (hf : IsFn f a) :
    cl G f = app ((uf G).j f) (im G (sUnion a)) := by
  sorry

/-- **Exercise 1.13** (`ex:1.13`) for the full tower: for ordinals `β ≤ δ < α`, where `δ` is not
`0`, and each relation `R` among `≤`, `=`, `≥`, the relation `j(β) R δ` holds if and only if the set
of the `X ⊆ δ` with `β R ot(X)` belongs to `G`, as a stationary subset of `P(δ)`. For `δ = 0` there is
no stationary subset of `P(δ)`. -/
theorem exercise1_13_full {h : Suits none α} (G : Generic (towF none α h)) {β δ : V} (hδ : δ ∈ α)
    (h0 : δ ≠ ∅) (hβ : β ⊆ δ) (hβo : IsOrd β) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G δ (sep (power δ) fun X => ot (X ∩ δ) ⊆ β)) := by
  sorry

/-- **Exercise 1.13** (`ex:1.13`) for the size-`κ` tower, with `[δ ∪ κ]^κ` in place of the full power
set. The paper prints `[β ∪ κ]^κ`. This is wrong: for `κ = β = ω` and `δ = ω₁`, the set of the
`X ∈ [ω]^ω` with `ω ≥ ot(X ∩ ω₁)` is `[ω]^ω`, which belongs to every generic filter, and `j(ω) = ω`.
The hypothesis `MeetsSize G` is that of Remark 1.7. -/
theorem exercise1_13_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : MeetsSize G) (hκ : κ ∈ α) {β δ : V} (hδ : δ ∈ α) (hβ : β ⊆ δ) (hβo : IsOrd β) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => ot (X ∩ δ) ⊆ β)) := by
  sorry

/-- **Exercise 1.13** (`ex:1.13-succ`). For a generic embedding `j` induced by `ℚ^κ_{<α}`, the
ordinal `j(κ⁺)` is at least `α`: it contains all ordinals below `α`. -/
theorem exercise1_13_succ {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) {δ : V}
    (hδ : δ ∈ α) : wf G δ ∈ (uf G).j (csucc κ) := by
  sorry

end Larson2012
