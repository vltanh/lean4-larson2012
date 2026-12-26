module

public import Larson2012.Clubs
public import Larson2012.Basic.SetTheory.Structures

/-!
# Clubs and stationary sets (Section 1, 1.1 to 1.5)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {X Y a b c κ : V}

/-- **After Definition 1.1** (`rem:club-union`). If `c` is club in `P(X)`, then `⋃ c = X`. -/
theorem club_sUnion (h : IsClubIn (power X) X c) : sUnion c = X := by
  sorry

/-- **After Definition 1.1** (`rem:stat-union`). If `a` is stationary in `P(X)`, then `⋃ a = X`. -/
theorem stat_sUnion (h : IsStatIn (power X) X a) : sUnion a = X := by
  sorry

/-- **Remark 1.2** (`rem:1.2`). For any first order structure on a nonempty set `X`, in a countable
language, Skolem functions induce a club of elementary substructures. -/
theorem remark1_2 (hX : X ≠ ∅) {R : V} (hR : R ⊆ prod omega (FinSeq X)) :
    ∃ c, IsClubIn (power X) X c ∧ ∀ A, A ∈ c → IsElemSubR A X R := by
  sorry

/-- **Remark 1.2** (`rem:1.2`) for the structure `(M, ∈)`: the sets that are closed under some
function are elementary submodels. -/
theorem remark1_2_mem {M : V} (hM : M ≠ ∅) :
    ∃ f, IsFunc f (FinSeq M) M ∧ ∀ A, A ⊆ M → ClosedSeq f A → IsElemSub A M := by
  sorry

/-- **Lemma 1.3(1)** (`lem:1.3.1`), the projection lemma for stationary sets, downward. -/
theorem lemma1_3_1 (hX : X ≠ ∅) (hXY : X ⊆ Y) (ha : IsStatIn (power Y) Y a) :
    IsStatIn (power X) X (repl a fun B => B ∩ X) := by
  sorry

/-- **Lemma 1.3(2)** (`lem:1.3.2`), the projection lemma for stationary sets, upward. -/
theorem lemma1_3_2 (hXY : X ⊆ Y) (ha : IsStatIn (power X) X a) :
    IsStatIn (power Y) Y (sep (power Y) fun B => B ∩ X ∈ a) := by
  sorry

/-- **Lemma 1.3(3)** (`lem:1.3.3`), upward for `[X]^κ`. The cardinal `κ` is infinite: for `κ = 1`,
`X = {0}` and `Y = {0, 1}` the set `a = {X}` is stationary in `[X]^1`, and `{X}` is not stationary in
`[Y]^1`, since `Y` is the only nonempty set closed under the exchange of `0` and `1`
(`lemma1_3_3_false_of_finite`). -/
theorem lemma1_3_3 (hκ : IsCard κ) (hω : omega ⊆ κ) (hκX : κ ≼ᶜ X) (hXY : X ⊆ Y)
    (ha : IsStatIn (pkEq X κ) X a) :
    IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) := by
  sorry

/-- **Lemma 1.3(3)** (`lem:1.3.3`) is false for finite cardinals. -/
theorem lemma1_3_3_false_of_finite : ∃ κ X Y a : V, IsCard κ ∧ κ ≼ᶜ X ∧ X ⊆ Y ∧
    IsStatIn (pkEq X κ) X a ∧ ¬ IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) := by
  sorry

/-- **Lemma 1.3(4)** (`lem:1.3.4`), upward for `[X]^{<κ}`. The paper prints the conclusion as
"stationary in `[Y]^κ`"; it is about `[Y]^{<κ}`. -/
theorem lemma1_3_4 (hκ : IsCard κ) (hκX : κ ≼ᶜ X) (hXY : X ⊆ Y) (ha : IsStatIn (Pk κ X) X a) :
    IsStatIn (Pk κ Y) Y (sep (Pk κ Y) fun B => B ∩ X ∈ a) := by
  sorry

/-- **Lemma 1.4** (`lem:1.4`), normality for stationary sets: a function `f` on a stationary set `a`
with `f(X) ∈ X` for all `X ∈ a` is constant on a stationary set. -/
theorem lemma1_4 {f : V} (ha : Stat a) (hf : IsFn f a) (h : ∀ A, A ∈ a → app f A ∈ A) :
    ∃ z, z ∈ sUnion a ∧ IsStatIn (power (sUnion a)) (sUnion a) (sep a fun A => app f A = z) := by
  sorry

/-- The set of the `X ⊆ ⋃ a ∪ ⋃ b` with `X ∩ ⋃ a ∈ a` and `X ∩ ⋃ b ∈ b`. -/
noncomputable def meet (a b : V) : V :=
  sep (power (sUnion a ∪ sUnion b)) fun X => X ∩ sUnion a ∈ a ∧ X ∩ sUnion b ∈ b

/-- **Definition 1.5** (`def:1.5`). The relation `a ≤ b` is a partial order on the stationary sets:
it is reflexive, transitive, and antisymmetric. -/
theorem definition1_5_order : (∀ a : V, Pr a a) ∧ (∀ a b c : V, Pr a b → Pr b c → Pr a c) ∧
    ∀ a b : V, Pr a b → Pr b a → a = b := by
  sorry

/-- **After Definition 1.5** (`rem:1.5-glb`). Compatible stationary sets `a` and `b` have the
greatest lower bound `meet a b`. -/
theorem definition1_5_glb (ha : Stat a) (hb : Stat b) (h : ∃ c, Stat c ∧ Pr c a ∧ Pr c b) :
    Stat (meet a b) ∧ Pr (meet a b) a ∧ Pr (meet a b) b ∧
      ∀ c, Stat c → Pr c a → Pr c b → Pr c (meet a b) := by
  sorry

end Larson2012
