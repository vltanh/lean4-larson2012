module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# Six lectures on the stationary tower: statements

Paul B. Larson, *Six lectures on the stationary tower*, lecture notes, 2012.

**Setting.** `V` is an arbitrary model of ZFC: a structure for the language `L` with one binary
relation symbol `∈` that satisfies `IsZFC`, which lists the axioms of ZFC as statements about `V`.
Separation and replacement range over the predicates that first-order formulas with parameters in
`V` define (`DP`). Every notion of set theory is defined inside `V`: `opair x y`, `power x`,
`omega`, `Vs α`, `IsWoodin δ` and so on are the pair, the power set, the natural numbers, the level
`V_α` and the Woodin cardinals of `V`, not of Lean.

A statement "the partial order forces ..." of the paper is a statement about all `V`-generic filters
`G` and all generic extensions `V[G]`. In Theorems 4.5, 6.2 and 8.15, where such a statement is a
hypothesis or the existence of a generic filter matters, `V` is countable, so that every condition
belongs to a generic filter (`exists_gen`). A first-order statement that holds in all countable
models of ZFC is a theorem of ZFC, by the completeness theorem, and by the forcing theorem "every
generic filter ..." is such a statement for each formula. Corollary 3.11, Lemma 5.1 and Remark 6.4
hold for every `V` and every generic filter `G` over it, and Theorems 2.4 and 3.10 and the theorem
of Section 7 for every `V`.

**Conventions.**

* For ordinals, `α ∈ β` is `α < β`. `app f x` is `f(x)`, and `x ≼ᶜ y` says that `x` injects into
  `y`. The letter `l` stands for the `λ` of the paper. `G`, `W`, `i` and `π` are not elements of `V`:
  `G` is a set of elements of `V`, `W` is a second model, and `i` and `π` are functions from `V` to
  `W`.
* `IsGen P R G`: `G` is a `V`-generic filter on the partial order `(P, R)` of `V`.
  `IsGenExt G W i`: the model `W`, with the embedding `i : V → W`, is the generic extension `V[G]`,
  the least transitive model of ZFC that contains `V` and `G`. `exists_genExt` and `genExt_unique`
  say that it exists and is unique, for every generic filter `G`. The value of a name `t` for `G` is
  `ev g (i t)`, where `g` is the set `G` as an element of `W`.
* Stationary sets are those of the paper's Definition 1.1: `IsStatIn (power X) X a` says that
  `a ⊆ P(X)` intersects the set of the subsets of `X` that are closed under `f`, for every function
  `f : X^{<ω} → X`, and `Stat a` says this for `X = ⋃ a`.
* `tow none α` is the set of the conditions of the full stationary tower `ℙ_{<α}`: the stationary
  sets in `V_α`. `tow (some omega) α` is the set of the conditions of the countable tower `ℚ_{<α}`:
  the stationary sets in `V_α` whose elements are countably infinite. Both have the order
  `towerRel`: `c ≤ a` if `⋃ a ⊆ ⋃ c` and `x ∩ ⋃ a ∈ a` for all `x ∈ c` (`Pr c a`).
* `IsUltMap J i π`: `π` sends each function `f` of `V` with domain in `J` to the point that
  represents `[f]` in the transitive collapse `M ⊆ V[J]` of the generic ultrapower `Ult(V, J)`.
  `ultM J π` is the model `M`. `IsJ J π x y` says that `y = j(x)`, for the embedding `j : V → M`
  that sends `x` to the class of a function with the constant value `x`.
* `Chang V` is the Chang model `L(Ord^ω)`, `classSub (InL (Rl V))` is `L(ℝ)`, and `adjoin i r` is
  the model `V[r]` for a real `r` of a generic extension of `V`.
* `Rl V` is the set of the reals, the functions `ω → ω`. For a tree `S` on `ω × γ`, `proj S γ` is
  its projection `p[S]`, the set of the reals `r` such that `S` has a branch over `r`.
* `(colP δ, colR δ)` is the partial order `Col(ω, <δ)`.
* Formulas are those of Mathlib's first-order logic, and `φ.Realize Empty.elim ![a, b]` says that
  `φ(a, b)` is true in the model that contains `a` and `b`. Inside `V` the formulas are coded by
  elements of `V_ω`, and `Sat M c` is the set of the assignments that satisfy the formula with the
  code `c` in `(M, ∈)`. A set `T ⊆ V_ω` of sentences holds in `V_α`, for `α > 0`, if
  `∅ ∈ Sat (Vs α) c` for all `c ∈ T`.

**Theorems about the definitions.** They are not in the paper. They tie the definitions on which the
others depend to known notions.

* `exists_gen`, `exists_genExt`, `genExt_unique`: over a countable `V` generic filters exist, and
  for every `V` and every generic filter `G` the extension `V[G]` exists and is unique up to
  isomorphism. So the statements about all `G` and all `V[G]` are not vacuous for a countable `V`,
  and `IsGenExt` determines `V[G]`.
* `genExt_countable`: `V[G]` is countable if `V` is, so that generic filters over `V[G]` exist too
  (Theorem 4.5).
* `sat_code`: satisfaction in the sets of `V`, defined by `Sat`, is truth in Mathlib's first-order
  logic. The truth of a theory `T` in `V_α`, elementary submodels (`IsElemSub`), elementary
  embeddings (`IsElemEmb`) and with them Woodin cardinals, and the constructible hierarchy are
  defined with `Sat`.
* `inL_least`: `L(X)`, defined by `InL`, is the least transitive class model of ZF that contains the
  ordinals and `X`. The models `L(ℝ)`, `L(Ord^ω)` and `V[r]` are defined with `InL`.
* `chang_least`, `adjoin_least`: `L(Ord^ω)` and `V[r]` are the least transitive class models of ZF
  with the sequences of ordinals of length `ω`, and with `V` and `r`.
* `countable_tower`: for a Woodin cardinal `δ` the ultrapower by `ℚ_{<δ}` has a collapse `M`, which
  contains the reals of `V[G]`. So the hypothesis of Theorem 8.15 is about all these reals.

**Theorems of the paper.**

* `theorem2_4`: a measurable cardinal is completely Jónsson, and a limit of completely Jónsson
  cardinals.
* `theorem3_10`: for predense subsets `D_ξ` (`ξ < δ`) of `ℙ_{<δ}`, where `δ` is a Woodin cardinal,
  there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is semi-proper for all `ξ < λ`.
* `corollary3_11`: the generic ultrapower by `ℙ_{<δ}`, for a Woodin cardinal `δ`, has a collapse
  `M`, which is closed under sequences of length less than `δ` in `V[J]` and has the same `V_δ` as
  `V[J]`, and `j(δ) = δ`.
* `theorem4_5`: if `δ` is a Woodin cardinal and a partial order in `V_δ` forces that `V_α ⊨ T`, for
  some `α` with `0 < α < δ`, then for every partial order `ℚ` in `V_δ` some iteration `ℚ ∗ τ` forces
  that `V_β ⊨ T` for some `β > 0`.
* `lemma5_1`: for a Woodin cardinal `δ` there is a stationary set `a`, compatible with every element
  of `ℚ_{<δ}`, such that a generic filter `G` on `ℙ_{<α}`, for a limit ordinal `α > δ`, contains `a`
  if and only if `G ∩ ℚ_{<δ}` is a generic filter on `ℚ_{<δ}`.
* `theorem6_2`, `remark6_4`: if `δ` is a Woodin limit of Woodin cardinals, then in a forcing
  extension the Chang model of `V` embeds elementarily in the Chang model of an extension by
  `Col(ω, <δ)`, and no forcing of size less than `δ` changes the theory of the Chang model.
* `section7_ad`: infinitely many Woodin cardinals below a measurable cardinal imply the Axiom of
  Determinacy in `L(ℝ)`.
* `theorem8_15`: Woodin's Tree Production Lemma.

**Corrections.** Definition 3.1 of the paper says that `D` is semi-proper if `sp(D)` is club in
`[V_κ]^{<κ}`. The elements of `sp(D)` are subsets of `V_{κ+1}`, so the definition used here is that
`sp(D)` contains a club of `[V_{κ+1}]^{<κ}` (`IsSemiProper`). In Theorem 4.5 the ordinals `α` and
`β` are positive, because `V_0` is empty and a structure is nonempty.

**Left out.** This file states the main results. It does not state the lemmas of Section 1, Theorem
2.5, Lemmas 3.5 and 3.8, Solovay's Theorem 6.1, the facts on `ℝ^#` in Section 7, the results on
towers of measures, homogeneously Suslin sets and universally Baire sets in Section 8 (8.4 to 8.14),
or the exercises, the examples and the other remarks. They are in the library, with corrections where
the paper needs them. Of Remark 6.4 this file states the claim for a Woodin limit of Woodin
cardinals. The paper adds that a limit of Woodin cardinals with a measurable cardinal above it
suffices, and that even this can be weakened. These claims have no proof in the paper, and they are
not formalized.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel
section

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- The predicate `P` is definable over `V` by a formula with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

/-- `x ⊆ y`, for elements `x` and `y` of `V`. -/
instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section
variable {V : Type u} [L.Structure V] [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

/-- The empty set of `V`. -/
noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

/-- The union `x ∪ y` of two sets of `V`. -/
noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

/-- The intersection `x ∩ y` of two sets of `V`. -/
noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

/-- The difference `x \ y` of two sets of `V`. -/
noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

end

section
variable {V : Type u} [L.Structure V] [IsZF V] (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- The operation `F` with `F(x) = H(x, F↾x)`, for a definable `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section
variable {V : Type u} [L.Structure V]

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section
variable {V : Type u} [L.Structure V] [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The rank of a set: the least ordinal above the ranks of its elements. -/
noncomputable def rk (x : V) : V := recV (fun x g => bigU x fun y => succ (app g y)) x

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section
variable {V : Type u} [L.Structure V] [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

/-- `κ` is a cardinal: an ordinal that injects into none of its elements. -/
def IsCard (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ → ¬ κ ≼ᶜ α

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is an uncountable strong limit regular cardinal. -/
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ

/-- The order `c ≤ a` of the stationary towers: `⋃ a ⊆ ⋃ c`, and `x ∩ ⋃ a ∈ a` for all `x ∈ c`. -/
def Pr (c a : V) : Prop := sUnion a ⊆ sUnion c ∧ ∀ x, x ∈ c → x ∩ sUnion a ∈ a

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

/-- The set of subsets of `X` of size less than `δ`. -/
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The function `F↾tc(x)`, for the operation `F` with `F(x) = H(x, F↾tc(x))` and a definable `H`.
-/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation `F` with `F(x) = H(x, F↾tc(x))`, for a definable `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

end

section
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

end

section
variable {V : Type u} [L.Structure V] [IsZ V]

/-- The name of the element `x` of the ground model: its value is `x`. -/
noncomputable def chk (x : V) : V := opair ∅ x

/-- The name given by a set `τ` of pairs of a name and a condition. For a generic filter `g`, its
value is the set of the values of the names `c` with `⟨c, s⟩ ∈ τ` for some `s ∈ g`. -/
noncomputable def nm (τ : V) : V := opair (succ ∅) τ

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

/-- The second component of a pair. -/
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`, where `g` gives the assignments that satisfy
its parts. The codes `⟨0, ⟨i, j⟩⟩`, `⟨1, ⟨i, j⟩⟩`, `⟨2, ⟨a, b⟩⟩` and `⟨3, a⟩` stand for `x_i = x_j`,
`x_i ∈ x_j`, `a → b` and `∀ x_n, a`, where `n` is the length of `s`. No `s` satisfies any other set
`c`, so `∅` is a code for falsity. A variable `x_i` for which `s` has no value is read as `∅`. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

/-- The set of the subsets of `M` that are definable with parameters in `(M, ∈)`. -/
noncomputable def PDef (M : V) : V :=
  sep (power M) fun y =>
    ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧ ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c)

/-- The level `L_α(X)` of the constructible hierarchy over `X`: the union of the transitive closure
of `{X}` and of the sets of definable subsets of `L_β(X)` for `β < α`. -/
noncomputable def Lv (X α : V) : V :=
  recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α

/-- `x` belongs to the class `L(X)`, the union of the levels `L_α(X)`: the least transitive class
that contains the ordinals and `X` and satisfies ZF. -/
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α

/-- The restriction of the function `f` to `a`. -/
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y

/-- The set of the functions from `x` to `y`. -/
noncomputable def funcs (x y : V) : V := sep (power (prod x y)) fun f => IsFunc f x y

variable (V) in
/-- The set of the reals: the functions from `ω` to `ω`. -/
noncomputable def Rl : V := funcs omega omega

/-- `T` is a tree on `ω × Y`: a set of pairs of finite sequences of the same length, closed under
restriction. -/
def IsTreeOn (T Y : V) : Prop :=
  (∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t) ∧
    ∀ s t n, opair s t ∈ T → n ∈ (omega : V) → opair (rst s n) (rst t n) ∈ T

/-- `y` is a branch of `T` over the real `x`. -/
def IsBranch (T Y x y : V) : Prop :=
  IsFunc y omega Y ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ T

/-- The projection of a tree on `ω × Y`: the reals `x` with a branch over `x`. -/
noncomputable def proj (T Y : V) : V := sep (Rl V) fun x => ∃ y, IsBranch T Y x y

end
end SetModel

namespace Larson2012
section
open SetModel
variable {V : Type u} [L.Structure V] [IsZF V]

/-- `x` belongs to the class `L(Ord^ω)`: the union of the classes `L(β^ω)` for the ordinals `β`. -/
def InChang (x : V) : Prop := ∃ β, IsOrd β ∧ InL (funcs omega β) x

variable (V) in
/-- The **Chang model** `L(Ord^ω)`, as a structure. -/
abbrev Chang : L.Substructure V := classSub (InChang (V := V))

/-- `X ≺ M`: the set `X` is a nonempty elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ X ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

/-- The set `Y` **end-extends** `X`: `X ⊆ Y` and `X = Y ∩ V_β` for the least `β` with `X ⊆ V_β`,
which is the rank of `X`. -/
def EndExtends (Y X : V) : Prop := X ⊆ Y ∧ X = Y ∩ Vs (rk X)

end
end Larson2012

namespace SetModel
section
variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- One step of the evaluation of a name, from the values of the names in its transitive closure. -/
noncomputable def evStep (g t h : V) : V :=
  if t = chk (psnd t) then psnd t else if t = nm (psnd t) then
    repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h) else ∅

/-- The value of the name `t` for the set `g` of conditions: `x` for `t = chk x`, the set of the
values of the `c` with `⟨c, s⟩ ∈ τ` for some `s ∈ g` for `t = nm τ`, and `∅` if `t` is not a name.
-/
noncomputable def ev (g t : V) : V := recT (evStep g) t

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

/-- `κ` is the critical point of `j`. -/
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ

/-- `δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` there is `κ < δ` that
is `l`-strong for `A` for all `l < δ`. This is witnessed by elementary embeddings `j : V_θ → N` with
critical point `κ`, where `N` is transitive, `κ⁺ ≤ θ < δ`, `l < j(κ)`, `V_l ⊆ N` and `j(A ∩ V_κ) ∩
V_l = A ∩ V_l`. The domain `V_θ` contains the subsets of `V_κ` and the ordinals below `κ⁺`, so the
extender derived from `j` gives an embedding of the universe with the same properties. The
definition is equivalent to the one by functions `f : δ → δ`: there are `κ < δ` closed under `f` and
`j : V → M` with critical point `κ` and `V_{j(f)(κ)} ⊆ M`. -/
def IsWoodin (δ : V) : Prop :=
  IsInacc δ ∧ ∀ A, A ⊆ Vs δ →
    ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ →
      ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
        ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
          app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

end

section
variable {V : Type u} [L.Structure V]

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W` of ZFC, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a
transitive class of `W`, the image of `G` is a set `g` of `W`, and `W` is the only transitive class
of `W` that contains `V` and `g` and satisfies ZFC. That `W` satisfies ZFC is a separate assumption
`[IsZFC W]` of the theorems. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g →
      IsZFC (classSub N) → ∀ w, N w

end

section
variable {V : Type u} [L.Structure V] [IsZF V]

/-- The order `Pr` on the set `P` of conditions of a stationary tower. -/
noncomputable def towerRel (P : V) : V := sep (prod P P) fun z => ∃ c, ∃ a, z = opair c a ∧ Pr c a

/-- `A` is a predense subset of the set `P` of conditions of a stationary tower: every condition is
compatible with an element of `A`. -/
def Predense (P A : V) : Prop := A ⊆ P ∧ ∀ a, a ∈ P → ∃ b, b ∈ A ∧ ∃ d, d ∈ P ∧ Pr d a ∧ Pr d b

open Classical in
/-- The operation `F` on the natural numbers with `F(0) = a` and `F(n + 1) = H(n, F(n))`, for a
definable `H`. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

/-- The sequence `x` follows `σ` at the moves of `E`. -/
def Follows (σ E x : V) : Prop := ∀ n, n ∈ (omega : V) → n ∈ E → app x n = app σ (rst x n)

/-- `σ` is a winning strategy for the player who moves at the elements of `E`, in the game on `M`
with the payoff set `A` for this player. -/
def Wins (M σ E A : V) : Prop :=
  IsFunc σ (FinSeq M) M ∧ ∀ x, IsFunc x omega M → Follows σ E x → x ∈ A

/-- The game on `M` with the payoff set `A` for the player who moves at the elements of `E` is
determined. -/
def IsDet (M E A : V) : Prop := (∃ σ, Wins M σ E A) ∨ ∃ σ, Wins M σ (omega \ E) (funcs omega M \ A)

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

/-- The conditions of `Col(ω, <δ)`: the finite partial functions `p` from `δ × ω` to `δ` with `p(α,
n) < α`. -/
noncomputable def colP (δ : V) : V := sep (fins (prod (prod δ omega) δ)) fun p =>
  (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α

/-- The order of `Col(ω, <δ)`: `q ≤ p` if `p ⊆ q`. -/
noncomputable def colR (δ : V) : V :=
  sep (prod (colP δ) (colP δ)) fun z => ∃ q p, z = opair q p ∧ p ⊆ q

/-- The even numbers. -/
noncomputable def evs : V := sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = dbl k

/-- The set `A` is closed under the function `f` on finite sequences. -/
def ClosedSeq (f A : V) : Prop := ∀ s, s ∈ FinSeq A → app f s ∈ A

end
end SetModel

namespace Larson2012
section
open SetModel
variable {V : Type u} [L.Structure V] [IsZF V]

/-- `U` is a `κ`-complete ultrafilter on the set `S`. -/
structure IsComplUF (U κ S : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ S
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U
  ultra : ∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U
  complete : ∀ γ f, γ ∈ κ → IsFunc f γ U → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ U

/-- The cardinal `κ` is **measurable**: it is uncountable and carries a `κ`-complete nonprincipal
ultrafilter. -/
def IsMeasurable (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∃ U, IsComplUF U κ κ ∧ ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U

/-- `[X]^κ`: the set of the subsets of `X` of size `κ`. -/
noncomputable def pkEq (X κ : V) : V := sep (power X) fun A => A ≼ᶜ κ ∧ κ ≼ᶜ A

/-- **Definition 1.1.** The set `c` is club in `S`, where `S` is `P(X)`, `[X]^κ` or `[X]^{<κ}`:
for some function `f : X^{<ω} → X`, it is the set of the elements of `S` that are closed under `f`.
-/
def IsClubIn (S X c : V) : Prop :=
  ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ∈ c ↔ A ∈ S ∧ ClosedSeq f A

/-- **Definition 1.1.** The set `a ⊆ P(X)` is stationary in `S`, where `X` is nonempty and `S` is
`P(X)`, `[X]^κ` or `[X]^{<κ}`: it intersects every set that is club in `S`. -/
def IsStatIn (S X a : V) : Prop :=
  X ≠ ∅ ∧ a ⊆ power X ∧ ∀ c, IsClubIn S X c → ∃ A, A ∈ a ∧ A ∈ c

/-- The set `a` is stationary in `P(⋃ a)`. -/
def Stat (a : V) : Prop := IsStatIn (power (sUnion a)) (sUnion a) a

/-- The sets that can be elements of a condition `a` with `⋃ a = X`: all subsets of `X` for the full
tower, and the subsets of `X` of size `κ` for the size-`κ` tower. -/
noncomputable def subs : Option V → V → V
  | none, X => power X
  | some κ, X => pkEq X κ

/-- **Definition 1.6.** The conditions of the full tower `ℙ_{<α}`, for `o = none`, and of the
size-`κ` tower `ℚ^κ_{<α}`, for `o = some κ`. -/
noncomputable def tow (o : Option V) (α : V) : V :=
  sep (Vs α) fun a => Stat a ∧ a ⊆ subs o (sUnion a)

/-- The set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ`. -/
noncomputable def jonssonSet (κ a : V) : V :=
  sep (power (Vs κ)) fun X => X ∩ sUnion a ∈ a ∧ κ ≼ᶜ X ∩ κ

/-- **Definition 2.1.** The strongly inaccessible cardinal `κ` is **completely Jónsson**: for all
`a ∈ ℙ_{<κ}`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary. -/
def IsComplJonsson (κ : V) : Prop :=
  IsInacc κ ∧ ∀ a, a ∈ tow none κ → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a)

/-- `Y ≺ M` witnesses that `X` can be extended to capture an element of `D`: `X ⊆ Y`, the set
`Y ∩ V_κ` end-extends `X ∩ V_κ`, and `Y ∩ ⋃ d ∈ d` for some `d ∈ D ∩ Y`. -/
def CapturesBy (κ M D X Y : V) : Prop :=
  IsElemSub Y M ∧ X ⊆ Y ∧ EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d

/-- **Definition 3.1.** `sp(D)` is the set of the `X ≺ V_{κ+1}` of size less than `κ` with `D ∈ X`
for which there is `Y ≺ V_{κ+1}` with `X ⊆ Y` that end-extends `X` below `V_κ` and captures an
element of `D`. -/
noncomputable def sp (κ D : V) : V :=
  sep (Pk κ (Vs (succ κ))) fun X =>
    IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧ ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y

/-- **Definition 3.1.** `D` is **semi-proper**: `sp(D)` contains a club of `[V_{κ+1}]^{<κ}`.

The paper prints "`sp(D)` is club in `[V_κ]^{<κ}`". The elements of `sp(D)` are subsets of
`V_{κ+1}`, and the analogous Definition 4.7 of P. B. Larson, *Notes on getting presaturation from
collapsing a Woodin cardinal*, for sets of subsets of `ω₁`, says "contains a club". -/
def IsSemiProper (κ D : V) : Prop :=
  ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧ c ⊆ sp κ D

end
end Larson2012

namespace SetModel
section

/-- The axiom of determinacy: games on `ω` are determined, where the first player moves at the even
numbers. -/
def AD (V : Type u) [L.Structure V] [IsZF V] : Prop := ∀ A : V, A ⊆ Rl V → IsDet omega evs A

end
end SetModel

namespace Larson2012
section
open SetModel
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set of the `X ⊆ V_{δ+1}` that are **generic** for the tower `tow o δ`: `X ≺ V_{δ+1}`, and
for every predense set `D ∈ X` of conditions there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`. -/
noncomputable def selfGen (o : Option V) (δ : V) : V :=
  sep (power (Vs (succ δ))) fun X => IsElemSub X (Vs (succ δ)) ∧
    ∀ D, D ∈ X → Predense (tow o δ) D → ∃ d, d ∈ X ∧ d ∈ D ∧ X ∩ sUnion d ∈ d

end
end Larson2012

namespace SetModel
section
variable {V : Type u} [L.Structure V] [IsZF V]

/-- `f` is a function of `V` whose domain belongs to `J`. -/
def IsFnOn (J : Set V) (f : V) : Prop := ∃ a, a ∈ J ∧ IsFn f a

/-- `π` is the Mostowski collapse of the ultrapower of `V` by the generic filter `J` of a stationary
tower, onto a transitive class of `V[J] = W`, as a function of the representatives: `π f = [f]`. The
functions `f` and `g` are compared at the elements of a common refinement `c ∈ J` of their domains.
The last clause says that the restriction of `π` to any set of `V` belongs to `W`. -/
structure IsUltMap {W : Type u} [L.Structure W] [IsZF W] (J : Set V) (i : V → W) (π : V → W) :
    Prop where
  mem_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f ∈ π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app g (x ∩ sUnion (dom g)))
  eq_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f = π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) = app g (x ∩ sUnion (dom g)))
  trans : ∀ f, IsFnOn J f → ∀ z, z ∈ π f → ∃ g, IsFnOn J g ∧ z = π g
  amenable : ∀ S : V, ∃ g : W, ∀ f, IsFnOn J f → f ∈ S → ∀ y, opair (i f) y ∈ g ↔ y = π f

/-- The collapse `M ⊆ W` of the generic ultrapower: the class of the values of `π` at the functions
with domain in `J`. -/
def ultM {W : Type u} [L.Structure W] (J : Set V) (π : V → W) : L.Substructure W :=
  classSub fun w => ∃ f, IsFnOn J f ∧ w = π f

/-- `y` is the image `j(x)` of `x` under the generic embedding `j : V → M`: the value of `π` at a
function with the constant value `x` on an element of `J`. -/
def IsJ {W : Type u} (J : Set V) (π : V → W) (x : V) (y : W) : Prop :=
  ∃ a, a ∈ J ∧ y = π (lam a fun _ => x)

end
end SetModel

namespace Larson2012
section
open SetModel

/-- The model `V[r]`, for an element `r` of a generic extension `W` of `V` with the embedding
`i : V → W`: the union of the classes `L(V_α, r)` for the ordinals `α` of `V`. If `r` is a subset of
`V`, then it is the least transitive class of `W` that contains `V` and `r` and satisfies ZFC. -/
def adjoin {V : Type u} [L.Structure V] [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (i : V → W)
    (r : W) : L.Substructure W :=
  classSub fun z => ∃ α, IsOrd α ∧ InL (opair (i (Vs α)) r) z

end
end Larson2012

/-! ### Theorems -/

namespace Larson2012Challenge

open SetModel Larson2012

/-- Over a countable model every condition `p` of a partial order belongs to a generic filter. -/
theorem exists_gen {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G := by
  sorry

/-- Every generic filter `G` on a partial order has a generic extension `V[G]`. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  sorry

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  sorry

/-- A generic extension of a countable model is countable, so that generic filters over it exist. -/
theorem genExt_countable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) : Countable W := by
  sorry

/-- Satisfaction in a set `M` of `V` is truth in Mathlib's first-order logic. Every formula `φ` with
`n` free variables has a code `c ∈ V_ω` such that for every `M` and all `a₀, ..., aₙ₋₁ ∈ M` the
sequence `⟨a₀, ..., aₙ₋₁⟩` belongs to `Sat M c` if and only if `φ(a₀, ..., aₙ₋₁)` is true in the
structure `(M, ∈)`. For a sentence `φ`, this says that `∅ ∈ Sat M c` if and only if `M ⊨ φ`. -/
theorem sat_code {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ c : V, c ∈ Vs (omega : V) ∧ ∀ (M : V) (a : Fin n → classSub fun x => x ∈ M),
      Fin.foldl n (fun s i => snoc s (a i : V)) ∅ ∈ Sat M c ↔ φ.Realize Empty.elim a := by
  sorry

/-- The class `L(X)` is the least transitive class that satisfies ZF and contains the ordinals and
`X`. -/
theorem inL_least {V : Type u} [L.Structure V] [IsZF V] (X : V) :
    (IsZF (classSub (InL X)) ∧ (∀ x y, InL X x → y ∈ x → InL X y) ∧ (∀ α, IsOrd α → InL X α) ∧
      InL X X) ∧
    ∀ N : V → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      N X → ∀ x, InL X x → N x := by
  sorry

/-- The Chang model is the least transitive class that satisfies ZF and contains the ordinals and the
sequences of ordinals of length `ω`. -/
theorem chang_least {V : Type u} [L.Structure V] [IsZF V] :
    (IsZF (Chang V) ∧ (∀ x y : V, InChang x → y ∈ x → InChang y) ∧
      (∀ α : V, IsOrd α → InChang α) ∧ ∀ β s : V, IsOrd β → IsFunc s omega β → InChang s) ∧
    ∀ N : V → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      (∀ β s : V, IsOrd β → IsFunc s omega β → N s) → ∀ x, InChang x → N x := by
  sorry

/-- For a real `r` of `V[G]`, the model `V[r]` satisfies ZFC, and it is the least transitive class of
`V[G]` that satisfies ZF and contains `V` and `r`. -/
theorem adjoin_least {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) {r : W} (hr : r ∈ Rl W) :
    (IsZFC (adjoin i r) ∧ (∀ x y, x ∈ adjoin i r → y ∈ x → y ∈ adjoin i r) ∧
      (∀ x, i x ∈ adjoin i r) ∧ r ∈ adjoin i r) ∧
    ∀ N : W → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N r →
      ∀ z, z ∈ adjoin i r → N z := by
  sorry

/-- For a Woodin cardinal `δ`, the generic ultrapower by `ℚ_{<δ}` has a collapse, and the collapse
contains the reals of `V[G]`. -/
theorem countable_tower {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {G : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsWoodin δ)
    (hG : IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G) (hW : IsGenExt G W i) :
    (∃ π, IsUltMap G i π) ∧ ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → r ∈ ultM G π := by
  sorry

/-- **Theorem 2.4.** Measurable cardinals are completely Jónsson, and are limits of completely
Jónsson cardinals. -/
theorem theorem2_4 {V : Type u} [L.Structure V] [IsZFC V] {κ : V} (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l := by
  sorry

/-- **Theorem 3.10.** Suppose that `δ` is a Woodin cardinal, and let `D_ξ` (`ξ < δ`) be predense
subsets of `ℙ_{<δ}`. Then there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is
semi-proper for each `ξ < λ`. -/
theorem theorem3_10 {V : Type u} [L.Structure V] [IsZFC V] {δ D : V} (hδ : IsWoodin δ)
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) := by
  sorry

/-- **Corollary 3.11.** Suppose that `δ` is a Woodin cardinal, `J ⊆ ℙ_{<δ}` is a `V`-generic filter
and `W = V[J]`. The generic ultrapower has a Mostowski collapse `π`, and it is unique on the
functions with domain in `J`. Let `M ⊆ V[J]` be the range of `π`, and let `j : V → M` be the
corresponding elementary embedding. Then `M` satisfies ZFC, `j(δ) = δ`, `M` is closed under
sequences of length less than `δ` in `V[J]`, and `V_δ^M = V_δ^{V[J]}`. -/
theorem corollary3_11 {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {J : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsWoodin δ)
    (hJ : IsGen (tow none δ) (towerRel (tow none δ)) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
    ∀ π, IsUltMap J i π → ∃ (_ : IsZFC (ultM J π)) (j : V ↪ₑ[L] ultM J π),
      (∀ x, IsJ J π x (j x)) ∧ (j δ : W) = i δ ∧
      (∀ γ, γ ∈ δ → ∀ s : W, IsFn s (i γ) → (∀ y, y ∈ ran s → y ∈ ultM J π) → s ∈ ultM J π) ∧
      ∀ x : W, x ∈ Vs (i δ) ↔ ∃ y : ultM J π, y ∈ Vs (j δ) ∧ (y : W) = x := by
  sorry

/-- **Theorem 4.5.** Suppose that `δ` is a Woodin cardinal, `0 < α < δ`, `ℙ = (P, S)` and
`ℚ = (Q, R)` are partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then
there is a `ℚ`-name `τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal
`β > 0` with `V_β ⊨ T`. The ordinals `α` and `β` are positive because a structure is nonempty, and
`V_0 = ∅`.

The name `τ` is given by names `A` and `B` for the set of conditions and for the order, and the
`ℚ ∗ τ`-extensions are the extensions `V[G][H]`, where `G` is generic for `ℚ` and `H` is generic
over `V[G]` for the value of `τ`. -/
theorem theorem4_5 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ α T P S Q R : V}
    (hδ : IsWoodin δ) (hα₀ : ∅ ∈ α) (hα : α ∈ δ) (hP : IsPoset P S) (hPδ : P ∈ Vs δ)
    (hQ : IsPoset Q R) (hQδ : Q ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ G, IsGen P S G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ c, c ∈ i T → ∅ ∈ Sat (Vs (i α)) c) :
    ∃ A B : V, ∀ G, IsGen Q R G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) →
        IsPoset (ev g (i A)) (ev g (i B)) ∧ ∀ H, IsGen (ev g (i A)) (ev g (i B)) H →
          ∀ (U : Type u) [L.Structure U] [IsZFC U] (k : W → U), IsGenExt H U k →
            ∃ β : U, IsOrd β ∧ ∅ ∈ β ∧ ∀ c, c ∈ k (i T) → ∅ ∈ Sat (Vs β) c := by
  sorry

/-- **Lemma 5.1.** Suppose that `δ` is a Woodin cardinal. Let `a` be the set of the `X ≺ V_{δ+1}`
such that for every predense `D ⊆ ℚ_{<δ}` in `X` there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`. Then `a`
is stationary, and it is compatible with every element of `ℚ_{<δ}`. If moreover `α > δ` is a limit
ordinal and `G ⊆ ℙ_{<α}` is a `V`-generic filter, then `a ∈ G` if and only if `G ∩ ℚ_{<δ}` is a
`V`-generic filter for `ℚ_{<δ}`. -/
theorem lemma5_1 {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    (∀ b, b ∈ tow (some omega) δ → ∃ c, Stat c ∧ Pr c (selfGen (some omega) δ) ∧ Pr c b) ∧
    ∀ α, IsLim α → δ ∈ α → ∀ G, IsGen (tow none α) (towerRel (tow none α)) G →
      (selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ}) := by
  sorry

/-- **Theorem 6.2.** Suppose that `δ` is a Woodin limit of Woodin cardinals. Then in a forcing
extension `W = V[G]` there is an elementary embedding `e` from the Chang model of `V` to the Chang
model of a forcing extension `U = V[K]` of `V` by `Col(ω, <δ)`. Here `U` is a transitive class of
`V[G]` with the same embedding of `V`. The embedding is a proper class. That it exists in `V[G]` is
expressed by the last clause: the restriction of `e` to each set of `V` belongs to `V[G]`. -/
theorem theorem6_2 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}
    (hδ : IsWoodin δ) (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) :
    ∃ P R : V, IsPoset P R ∧ ∀ G, IsGen P R G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∃ (K : Set V) (U : L.Substructure W) (_ : IsZFC U) (k : V → U)
          (e : Chang V ↪ₑ[L] Chang U),
          IsGen (colP δ) (colR δ) K ∧ IsGenExt K U k ∧ (∀ x, (k x : W) = i x) ∧
          (∀ x y : W, x ∈ U → y ∈ x → y ∈ U) ∧
          ∀ x : V, ∃ f : W, ∀ z, z ∈ f ↔
            ∃ y : Chang V, (y : V) ∈ x ∧ z = opair (i y) ((e y : U) : W) := by
  sorry

/-- **Remark 6.4.** If `δ` is a Woodin limit of Woodin cardinals, then no forcing of cardinality
less than `δ` can change the theory of the Chang model.

The paper adds, without proof, that a weaker hypothesis suffices: `δ` is a limit of Woodin cardinals
with a measurable cardinal above it. That claim is not stated here. -/
theorem remark6_4 {V : Type u} [L.Structure V] [IsZFC V] {δ P R : V}
    (hδ : IsWoodin δ) (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) (hP : IsPoset P R)
    (hPδ : SizeLt P δ) {G : Set V} (hG : IsGen P R G) {W : Type u} [L.Structure W]
    [IsZFC W] {i : V → W} (hW : IsGenExt G W i) : Chang V ≅[L] Chang W := by
  sorry

/-- **Section 7**, first paragraph (Woodin). The existence of infinitely many Woodin cardinals below
a measurable cardinal `κ` implies that the Axiom of Determinacy holds in `L(ℝ)`. The infinitely many
Woodin cardinals are the values of an injective function `f : ω → κ`. -/
theorem section7_ad {V : Type u} [L.Structure V] [IsZFC V] {κ f : V}
    (hκ : IsMeasurable κ) (hf : IsInj f omega κ) (hW : ∀ n, n ∈ (omega : V) → IsWoodin (app f n)) :
    ∃ _ : IsZF (classSub (InL (Rl V))), AD (classSub (InL (Rl V))) := by
  sorry

/-- **Theorem 8.15** (Woodin), the Tree Production Lemma. Suppose that `δ` is a Woodin cardinal. Let
`φ` and `ψ` be binary formulas, let `x` and `y` be sets, and assume that for every generic filter
`G` on `ℚ_{<δ}` and each real number `r` of `V[G]`, `M ⊨ φ(r, j(y))` if and only if `V[r] ⊨ ψ(r,
x)`, where `j : V → M` is the induced embedding. Then there are trees `S` and `T` on `ω × γ`, for
some ordinal `γ`, such that `p[S] = {r ∈ ℝ : φ(r, y)}`, and `S` and `T` project to complements in
every forcing extension by `Col(ω, <δ)`. -/
theorem theorem8_15 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}
    (hδ : IsWoodin δ) (φ ψ : L.BoundedFormula Empty 2) (x y : V)
    (H : ∀ G, IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → ∀ r₁ y₁ : ultM G π, (r₁ : W) = r → IsJ G π y y₁ →
          ∀ r₀ x₀ : adjoin i r, (r₀ : W) = r → (x₀ : W) = i x →
            (φ.Realize Empty.elim ![r₁, y₁] ↔ ψ.Realize Empty.elim ![r₀, x₀])) :
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
      (∀ r, r ∈ proj S γ ↔ r ∈ Rl V ∧ φ.Realize Empty.elim ![r, y]) ∧
      ∀ G, IsGen (colP δ) (colR δ) G →
        ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
          proj (i S) (i γ) = Rl W \ proj (i T) (i γ) := by
  sorry

end Larson2012Challenge
