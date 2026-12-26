module

public import Larson2012.Tower
public import Larson2012.StationaryTower.StationarySets

/-!
# The generic ultrapower (Section 1, 1.6 to 1.10)

For an uncountable cardinal `κ`, some statements about the size-`κ` tower need a hypothesis that the
paper does not state. The elements of the conditions of `ℚ^κ_{<α}` have size exactly `κ`, and the
intersection of a set of size `κ` with `X` can be smaller, even if `|X| ≥ κ`. So the projection of a
condition to `X` need not be a condition. If Chang's Conjecture holds, then the set of the `X ⊆ ω₂`
of order type `ω₁` with `X ∩ ω₁` countable is a condition of `ℚ^{ω₁}_{<α}` that is incompatible with
`[ω₁]^{ω₁}`, and Remark 1.7 fails for the generic filters that contain it
(`remark1_7_false_of_chang`). The hypothesis is `MeetsSize G`: the generic filter contains `[Z]^κ`
for some set `Z` of size `κ`. It is equivalent to Remark 1.7 for `G` (`remark1_7_size_iff`), and it
holds for all generic filters on the full tower and on the countable tower (`meetsSize_full`,
`meetsSize_countable`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}

/-- **Definition 1.6** (`def:1.6-ult`). The relations `∈` and `=` of `Ult(V, G)`: for functions `f`
and `g` with domains `a, b ∈ G`, `[f]_G R [g]_G` if and only if the set of the `X ⊆ ⋃ a ∪ ⋃ b` with
`X ∩ ⋃ a ∈ a`, `X ∩ ⋃ b ∈ b` and `f(X ∩ ⋃ a) R g(X ∩ ⋃ b)` belongs to `G`, as a stationary subset of
`P(⋃ a ∪ ⋃ b)`. Every element of the ultrapower is represented by such a function. -/
theorem definition1_6_ult (G : Generic (towF o α h)) :
    (∀ f g a b, a ∈ G → b ∈ G → IsFn f a → IsFn g b →
      (cl G f ∈ cl G g ↔ OnLevel G (sUnion a ∪ sUnion b) (sep (meet a b) fun X =>
        app f (X ∩ sUnion a) ∈ app g (X ∩ sUnion b))) ∧
      (cl G f = cl G g ↔ OnLevel G (sUnion a ∪ sUnion b) (sep (meet a b) fun X =>
        app f (X ∩ sUnion a) = app g (X ∩ sUnion b)))) ∧
    ∀ u : (uf G).Ult, ∃ a f, a ∈ G ∧ IsFn f a ∧ u = cl G f := by
  sorry

/-- **Remark 1.7** (`rem:1.7`) for the full tower: a club `c ∈ ℙ_{<α}` belongs to every generic
filter. -/
theorem remark1_7_full {h : Suits none α} (G : Generic (towF none α h)) {c : V} (hc : c ∈ Vs α)
    (hcl : Club c) : c ∈ G := by
  sorry

theorem meetsSize_full {h : Suits none α} (G : Generic (towF none α h)) : MeetsSize G :=
  fun _ hκ => by cases hκ

/-- For the countable tower, `[ω]^ω` belongs to every generic filter. -/
theorem meetsSize_countable {h : Suits (some omega) α} (G : Generic (towF (some omega) α h)) :
    MeetsSize G := by
  sorry

/-- **Remark 1.7** (`rem:1.7`) for the size-`κ` tower: if `c` is the intersection of `[X]^κ` with a
club subset of `P(X)`, for a set `X ∈ V_α` of size at least `κ`, then `c` belongs to the generic
filter. The module docstring explains the hypothesis `MeetsSize G`. -/
theorem remark1_7_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) (hG : MeetsSize G)
    {X c : V} (hX : X ∈ Vs α) (hκX : κ ≼ᶜ X) (hc : IsClubIn (pkEq X κ) X c) : c ∈ G := by
  sorry

/-- The hypothesis of `remark1_7_size` is necessary. -/
theorem remark1_7_size_iff {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) :
    (∀ X c, X ∈ Vs α → κ ≼ᶜ X → IsClubIn (pkEq X κ) X c → c ∈ G) ↔ MeetsSize G := by
  sorry

/-- **Remark 1.7** (`rem:1.7`), second claim, for both towers: every element of `Ult(V, G)` is
represented by a function with domain `P(X)`, or `[X]^κ`, for some `X`. -/
theorem remark1_7_functions (G : Generic (towF o α h)) (hG : MeetsSize G)
    (u : (uf G).Ult) : ∃ X f, X ∈ Vs α ∧ subs o X ∈ G ∧ IsFn f (subs o X) ∧ u = cl G f := by
  sorry

/-- **Lemma 1.8** (`lem:1.8`). The constant functions with value `x` on the elements of `G` all
represent the same element `j(x)` of `Ult(V, G)`, and `j` is elementary. -/
theorem lemma1_8 (G : Generic (towF o α h)) :
    (∀ a x, a ∈ G → cl G (lam a fun _ => x) = (uf G).j x) ∧
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V),
      φ.Realize Empty.elim (fun i => (uf G).j (v i)) ↔ φ.Realize Empty.elim v := by
  sorry

/-! ### The ultrafilters `G_X` -/

/-- **Remark 1.9** (`rem:1.9`). `G_X` is the set of the `a ∈ G` with `⋃ a = X`, for a suitable `X`,
that is, one with `subs o X ∈ G`. As a tower ultrafilter it gives the ultrapower `Ult(V, G_X)`.

The paper writes `G_X = G ∩ P(P(X))`. This set also contains the `a ∈ G` with `⋃ a` a proper subset
of `X`, which are not stationary in `P(X)`. -/
def ufAt (G : Generic (towF o α h)) (X : V) (hX : subs o X ∈ G) : TowerUF V where
  J := {a | a ∈ G ∧ sUnion a = X}
  exists_mem := by sorry
  empty_notMem := by sorry
  dir := by sorry
  ultra := by sorry

/-- **Remark 1.9** (`rem:1.9`). `G_X` is a `V`-ultrafilter on `P(X)`, or on `[X]^κ`: for sets
`A, B ⊆ subs o X` of `V`. -/
theorem remark1_9_ultrafilter (G : Generic (towF o α h)) {X : V} (hX : subs o X ∈ G) :
    (∀ A, A ∈ (ufAt G X hX).J → A ⊆ subs o X) ∧
    (∀ A B, A ∈ (ufAt G X hX).J → A ⊆ B → B ⊆ subs o X → B ∈ (ufAt G X hX).J) ∧
    (∀ A B, A ∈ (ufAt G X hX).J → B ∈ (ufAt G X hX).J → A ∩ B ∈ (ufAt G X hX).J) ∧
    ∀ A, A ⊆ subs o X → (A ∈ (ufAt G X hX).J ↔ subs o X \ A ∉ (ufAt G X hX).J) := by
  sorry

/-- **Remark 1.9** (`rem:1.9-maps`). For suitable `X ⊆ Y` there are elementary embeddings
`k_{X,Y} : Ult(V, G_X) → Ult(V, G_Y)` with `k_{X,Y}([f]) = [f^Y]`, where `f^Y(Z) = f(Z ∩ X)`, and
`k_{X,∞} : Ult(V, G_X) → Ult(V, G)` with `k_{X,∞}([f]) = [f]_G`. They commute with each other and
with the embeddings of `V`. -/
theorem remark1_9_maps (G : Generic (towF o α h)) :
    ∃ (k : ∀ X Y (hX : subs o X ∈ G) (hY : subs o Y ∈ G), X ⊆ Y →
        (ufAt G X hX).Ult ↪ₑ[L] (ufAt G Y hY).Ult)
      (k' : ∀ X (hX : subs o X ∈ G), (ufAt G X hX).Ult ↪ₑ[L] (uf G).Ult),
      (∀ X Y hX hY hXY (f : (ufAt G X hX).Fnc) (g : (ufAt G Y hY).Fnc),
        (∀ Z, Z ∈ g.dm → app g.val Z = f.ev Z) →
          k X Y hX hY hXY ((ufAt G X hX).cls f) = (ufAt G Y hY).cls g) ∧
      (∀ X hX (f : (ufAt G X hX).Fnc), k' X hX ((ufAt G X hX).cls f) = cl G f.val) ∧
      (∀ X Y hX hY hXY u, k' Y hY (k X Y hX hY hXY u) = k' X hX u) ∧
      (∀ X hX x, k' X hX ((ufAt G X hX).j x) = (uf G).j x) ∧
      ∀ X Y hX hY hXY x, k X Y hX hY hXY ((ufAt G X hX).j x) = (ufAt G Y hY).j x := by
  sorry

/-- **Remark 1.9** (`rem:1.9-limit`). `Ult(V, G)` is the direct limit of the ultrapowers
`Ult(V, G_X)`: every element is in the range of some `k_{X,∞}`, that is, it is represented by a
function whose domain is in some `G_X`. -/
theorem remark1_9_limit (G : Generic (towF o α h)) (hG : MeetsSize G)
    (u : (uf G).Ult) : ∃ X, ∃ hX : subs o X ∈ G, ∃ f : (ufAt G X hX).Fnc, u = cl G f.val := by
  sorry

/-- **Remark 1.10** (`rem:1.10`). The set `{X}` is stationary for every nonempty set `X`. -/
theorem remark1_10_stat {X : V} (hX : X ≠ ∅) : Stat (upair X X) := by
  sorry

/-- **Remark 1.10** (`rem:1.10-principal`). The condition `{X}` is in the generic filter `G` if and
only if `G_X` is principal. -/
theorem remark1_10_principal (G : Generic (towF o α h)) {X : V} (hX : subs o X ∈ G) :
    upair X X ∈ G ↔ ∃ A, ∀ a, a ⊆ subs o X → (a ∈ (ufAt G X hX).J ↔ A ∈ a) := by
  sorry

/-- **Remark 1.7** (`rem:1.7`) fails for the size-`ω₁` tower if Chang's Conjecture holds: the set of
the `X ⊆ ω₂` of order type `ω₁` with `X ∩ ω₁` countable is a condition that is incompatible with
`[ω₁]^{ω₁}`. -/
theorem remark1_7_false_of_chang {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) (hα : ω₂ ∈ α)
    {h : Suits (some ω₁) α}
    (hC : Stat (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega)) :
    (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) ∈ tow (some ω₁) α ∧
    ∀ G : Generic (towF (some ω₁) α h),
      (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) ∈ G → pkEq ω₁ ω₁ ∉ G := by
  sorry

end Larson2012
