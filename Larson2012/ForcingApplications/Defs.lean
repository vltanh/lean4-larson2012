module

public import Larson2012.Wellfoundedness.Closure
public import SetModel.Forcing.Iteration

/-!
# Forcing equivalence, iterations and complete Boolean algebras

* `IsDenseEmb ℙ ℚ e`, `ForcEquiv ℙ ℚ`: dense embeddings, and forcing equivalence: both forcing
  notions have a dense embedding into a third one.
* `iterF ℙ A R h`: the iteration `ℙ ∗ τ`, for names `A` and `R` of the set and the order of `τ`.
* `IsCBA B R`: `(B, R)` is a complete Boolean algebra. `cbaF B R h` is the forcing notion of its
  nonzero elements.
* `colSeq X`: the forcing notion `Col(ω, X)` of the finite sequences of elements of `X`.
* `prodF ℙ ℚ`: the product of two forcing notions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Forcing equivalence -/

/-- `p` and `q` are compatible in `ℙ`. -/
def Comp (ℙ : ForcingNotion V) (p q : V) : Prop := ∃ r, Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q

/-- `e` is a dense embedding of `ℙ` in `ℚ`: it preserves the order and incompatibility, and its range
is dense. -/
structure IsDenseEmb (ℙ ℚ : ForcingNotion V) (e : V) : Prop where
  func : IsFunc e ℙ.P ℚ.P
  mono : ∀ p q, Le ℙ.P ℙ.R p q → Le ℚ.P ℚ.R (app e p) (app e q)
  comp : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → Comp ℚ (app e p) (app e q) → Comp ℙ p q
  dense : ∀ q, q ∈ ℚ.P → ∃ p, p ∈ ℙ.P ∧ Le ℚ.P ℚ.R (app e p) q

/-- `ℙ` and `ℚ` are **forcing equivalent**: both have a dense embedding into some forcing
notion. -/
def ForcEquiv (ℙ ℚ : ForcingNotion V) : Prop :=
  ∃ (𝔹 : ForcingNotion V) (e f : V), IsDenseEmb ℙ 𝔹 e ∧ IsDenseEmb ℚ 𝔹 f

/-- The product of two forcing notions. -/
noncomputable def prodF (ℙ ℚ : ForcingNotion V) : ForcingNotion V where
  P := prod ℙ.P ℚ.P
  R := sep (prod (prod ℙ.P ℚ.P) (prod ℙ.P ℚ.P)) fun w =>
    Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧ Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w))
  isPoset := by sorry

/-- The forcing notion `Col(ω, X)`: the finite sequences of elements of `X`, ordered by reverse
inclusion. -/
noncomputable def colSeq (X : V) : ForcingNotion V where
  P := FinSeq X
  R := sep (prod (FinSeq X) (FinSeq X)) fun w => psnd w ⊆ pfst w
  isPoset := by sorry

/-! ### Iterations -/

section Iteration

variable [Countable V]

/-- The names that are possible elements of the name `A`. -/
noncomputable def nmSet (ℙ : ForcingNotion V) (A : V) : V :=
  sep (tc (upair A A) ∪ repl (psnd A) chk) fun c => ∃ s, NE ℙ.P A c s

/-- The conditions `(p, s)` of the iteration `ℙ ∗ τ`: `p` forces that `s` belongs to `τ`. -/
noncomputable def iterP (ℙ : ForcingNotion V) (A : V) : V :=
  sep (prod ℙ.P (nmSet ℙ A)) fun z => Iteration.FP ℙ A (pfst z) (psnd z)

/-- The order of the iteration `ℙ ∗ τ`. -/
noncomputable def iterR (ℙ : ForcingNotion V) (A R : V) : V :=
  sep (prod (iterP ℙ A) (iterP ℙ A)) fun w => Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧
    Iteration.FR ℙ A R (pfst (pfst w)) (psnd (pfst w)) (psnd (psnd w))

/-- The iteration `ℙ ∗ τ`, for the name `τ = (A, R)` of a forcing notion. -/
noncomputable def iterF (ℙ : ForcingNotion V) (A R : V)
    (h : ∀ H : Generic ℙ, IsPoset (H.val A) (H.val R)) : ForcingNotion V where
  P := iterP ℙ A
  R := iterR ℙ A R
  isPoset := by sorry

end Iteration

/-! ### Complete Boolean algebras -/

/-- `s` is the least upper bound of `S` in `(B, R)`. -/
def IsLubIn (B R S s : V) : Prop :=
  s ∈ B ∧ (∀ x, x ∈ S → Le B R x s) ∧ ∀ u, u ∈ B → (∀ x, x ∈ S → Le B R x u) → Le B R s u

/-- The least upper bound of `S` in `(B, R)`, if it exists. -/
noncomputable def lubOf (B R S : V) : V := sUnion (sep B (IsLubIn B R S))

/-- `a` and `b` are disjoint elements of the Boolean algebra `(B, R)`: their only common lower bound
is `0`. -/
def DisjIn (B R a b : V) : Prop :=
  ∀ x, Le B R x a → Le B R x b → ∀ y, y ∈ B → Le B R x y

/-- `(B, R)` is a **complete Boolean algebra** with `0 ≠ 1`: a partial order in which every subset has
a least upper bound, and each element `b` has a complement `b'`, so that `a ≤ b'` if and only if `a`
is disjoint from `b`, and `a ≤ b` if and only if `a` is disjoint from `b'`. -/
structure IsCBA (B R : V) : Prop where
  poset : IsPoset B R
  antisymm : ∀ a b, Le B R a b → Le B R b a → a = b
  sup : ∀ S, S ⊆ B → ∃ s, IsLubIn B R S s
  compl : ∀ b, b ∈ B → ∃ b', b' ∈ B ∧
    ∀ a, a ∈ B → (Le B R a b' ↔ DisjIn B R a b) ∧ (Le B R a b ↔ DisjIn B R a b')
  nontrivial : ∃ a b, a ∈ B ∧ b ∈ B ∧ a ≠ b

/-- `a ∧ b`. -/
noncomputable def bmeet (B R a b : V) : V := lubOf B R (sep B fun x => Le B R x a ∧ Le B R x b)

/-- The complement of `b`. -/
noncomputable def bcompl (B R b : V) : V := lubOf B R (sep B fun x => DisjIn B R x b)

/-- The set of the nonzero elements of `(B, R)`. -/
noncomputable def cbaP (B R : V) : V := sep B fun b => ∃ c, c ∈ B ∧ ¬ Le B R b c

/-- The order of the nonzero elements. -/
noncomputable def cbaR (B R : V) : V := sep R fun w => pfst w ∈ cbaP B R ∧ psnd w ∈ cbaP B R

/-- The forcing notion of the nonzero elements of a complete Boolean algebra. -/
noncomputable def cbaF (B R : V) (h : IsCBA B R) : ForcingNotion V where
  P := cbaP B R
  R := cbaR B R
  isPoset := by sorry

end Larson2012
