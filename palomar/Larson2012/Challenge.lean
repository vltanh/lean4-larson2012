module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-! draft -/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- `P` is definable over `V`, with parameters. -/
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

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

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

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The rank of a set: the least ordinal above the ranks of its elements. -/
noncomputable def rk (x : V) : V := recV (fun x g => bigU x fun y => succ (app g y)) x

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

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

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V] {a b c : V} {n : ℕ}

/-- Intersection with `⋃ a` maps `c` into `a`, and `⋃ a ⊆ ⋃ c`. -/
def Pr (c a : V) : Prop := sUnion a ⊆ sUnion c ∧ ∀ x, x ∈ c → x ∩ sUnion a ∈ a

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

end

section

variable {V : Type u} [L.Structure V] [IsZ V] {n : ℕ}

/-- The set of subsets of `X` of size less than `δ`. -/
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

end

section

variable {V : Type u} [L.Structure V] [IsZ V]

/-- The name of the element `x` of the ground model. -/
noncomputable def chk (x : V) : V := opair ∅ x

/-- The name whose possible elements are listed, with their conditions, in `τ`. -/
noncomputable def nm (τ : V) : V := opair (succ ∅) τ

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The second component of a pair. -/
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

open Classical in
/-- One step of the evaluation of a name, from the values of the names in its transitive closure. -/
noncomputable def evStep (g t h : V) : V :=
  if t = chk (psnd t) then psnd t else if t = nm (psnd t) then
    repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h) else ∅

/-- The value of the name `t` for the set of conditions `g`. -/
noncomputable def ev (g t : V) : V := recT (evStep g) t

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the
parts of the formula. -/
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

/-- The level `L_α(X)` of the constructible hierarchy over `X`. -/
noncomputable def Lv (X α : V) : V :=
  recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α

/-- The class `L(X)`. -/
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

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

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

/-- `κ` is the critical point of `j`. -/
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ

/-- `δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` there is `κ < δ` that
is `l`-strong for `A` for all `l < δ`. This is witnessed by elementary embeddings `j : V_θ → N` with
critical point `κ`, where `N` is transitive, `κ⁺ ≤ θ < δ`, `l < j(κ)`, `V_l ⊆ N` and
`j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. The domain `V_θ` contains the subsets of `V_κ` and the ordinals below
`κ⁺`, so the extender derived from `j` gives an embedding of the universe with the same properties.
-/
def IsWoodin (δ : V) : Prop :=
  IsInacc δ ∧ ∀ A, A ⊆ Vs δ →
    ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ →
      ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
        ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
          app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a
transitive class of `W`, the image of `G` is a set `g` of `W`, and `W` is the only transitive class
of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g →
      IsZFC (classSub N) → ∀ w, N w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The order of a tower with the conditions `P`. -/
noncomputable def towerRel (P : V) : V := sep (prod P P) fun z => ∃ c, ∃ a, z = opair c a ∧ Pr c a

/-- `A` is predense: every condition is compatible with an element of `A`. Maximal antichains and
dense sets are predense. -/
def Predense (P A : V) : Prop := A ⊆ P ∧ ∀ a, a ∈ P → ∃ b, b ∈ A ∧ ∃ d, d ∈ P ∧ Pr d a ∧ Pr d b

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- Recursion on the natural numbers. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The sequence `x` follows `σ` at the moves of `E`. -/
def Follows (σ E x : V) : Prop := ∀ n, n ∈ (omega : V) → n ∈ E → app x n = app σ (rst x n)

/-- `σ` is a winning strategy for the player who moves at the elements of `E`, in the game on `M`
with the payoff set `A` for this player. -/
def Wins (M σ E A : V) : Prop :=
  IsFunc σ (FinSeq M) M ∧ ∀ x, IsFunc x omega M → Follows σ E x → x ∈ A

/-- The game on `M` with the payoff set `A` for the player who moves at the elements of `E` is
determined. -/
def IsDet (M E A : V) : Prop := (∃ σ, Wins M σ E A) ∨ ∃ σ, Wins M σ (omega \ E) (funcs omega M \ A)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the conditions of `Col(ω, <δ)`. -/
noncomputable def colP (δ : V) : V := sep (fins (prod (prod δ omega) δ)) fun p =>
  (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α

/-- The order of `Col(ω, <δ)`. -/
noncomputable def colR (δ : V) : V :=
  sep (prod (colP δ) (colP δ)) fun z => ∃ q p, z = opair q p ∧ p ⊆ q

/-- The even numbers. -/
noncomputable def evs : V := sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = dbl k

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The set `A` is closed under the function `f` on finite sequences. -/
def ClosedSeq (f A : V) : Prop := ∀ s, s ∈ FinSeq A → app f s ∈ A

end

end SetModel

namespace Larson2012

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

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

/-- The set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ`. -/
noncomputable def jonssonSet (κ a : V) : V :=
  sep (power (Vs κ)) fun X => X ∩ sUnion a ∈ a ∧ κ ≼ᶜ X ∩ κ

/-- **Definition 2.1.** The strongly inaccessible cardinal `κ` is **completely Jónsson**: for all
`a ∈ ℙ_{<κ}`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary. -/
def IsComplJonsson (κ : V) : Prop :=
  IsInacc κ ∧ ∀ a, a ∈ tow none κ → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a)

/-- `X ≺ M`: the set `X` is a nonempty elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ X ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

/-- The set `Y` **end-extends** `X`: `X ⊆ Y` and `X = Y ∩ V_β` for the least `β` with `X ⊆ V_β`,
which is the rank of `X`. -/
def EndExtends (Y X : V) : Prop := X ⊆ Y ∧ X = Y ∩ Vs (rk X)

/-- `Y ≺ M` witnesses that `X` can be extended to capture an element of `D`: `X ⊆ Y`, the set
`Y ∩ V_κ` end-extends `X ∩ V_κ`, and `Y ∩ ⋃ d ∈ d` for some `d ∈ D ∩ Y`. -/
def CapturesBy (κ M D X Y : V) : Prop :=
  IsElemSub Y M ∧ X ⊆ Y ∧ EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d

/-- **Definition 3.1.** `sp(D)` is the set of the `X ≺ V_{κ+1}` of size less than `κ` with `D ∈ X`
for which some `Y ≺ V_{κ+1}` contains `X`, end-extends it below `V_κ`, and captures an element of
`D`. -/
noncomputable def sp (κ D : V) : V :=
  sep (Pk κ (Vs (succ κ))) fun X =>
    IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧ ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y

/-- **Definition 3.1.** `D` is **semi-proper**: `sp(D)` contains a club of `[V_{κ+1}]^{<κ}`.

The paper prints "`sp(D)` is club in `[V_κ]^{<κ}`". The elements of `sp(D)` are subsets of
`V_{κ+1}`, and the companion notes (Definition 4.7) say "contains a club". -/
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

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `(M, ∈) ⊨ T`, for a set `T` of codes of sentences. -/
def ModelsTh (M T : V) : Prop := ∀ c, c ∈ T → ∅ ∈ Sat M c

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α β δ κ : V}

/-- The set of the `X ⊆ V_{δ+1}` that are **generic** for the tower with the parameter `o` below
`δ`: `X ≺ V_{δ+1}`, and for every predense set `D ∈ X` of conditions there is `d ∈ X ∩ D` with `X ∩
⋃ d ∈ d`. -/
noncomputable def selfGen (o : Option V) (δ : V) : V :=
  sep (power (Vs (succ δ))) fun X => IsElemSub X (Vs (succ δ)) ∧
    ∀ D, D ∈ X → Predense (tow o δ) D → ∃ d, d ∈ X ∧ d ∈ D ∧ X ∩ sUnion d ∈ d

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The class `L(Ord^ω)`: the union of the classes `L(β^ω)` for the ordinals `β`. -/
def InChang (x : V) : Prop := ∃ β, IsOrd β ∧ InL (funcs omega β) x

variable (V) in
/-- The **Chang model** `L(Ord^ω)`, as a structure. -/
abbrev Chang : L.Substructure V := classSub (InChang (V := V))

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZFC V]
variable [Countable V]

/-- `δ` is a Woodin limit of Woodin cardinals. -/
def IsWoodinLim (δ : V) : Prop :=
  IsWoodin δ ∧ ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β

end

end Larson2012

namespace SetModel

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V]

/-- `f` is a function of `V` with domain in the family `J`. -/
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

/-- The model `M`: the class of the values of `π`. -/
def ultM {W : Type u} [L.Structure W] (J : Set V) (π : V → W) : L.Substructure W :=
  classSub fun w => ∃ f, IsFnOn J f ∧ w = π f

/-- `y` is the image `j(x)` of `x` under the generic embedding. -/
def IsJ {W : Type u} (J : Set V) (π : V → W) (x : V) (y : W) : Prop :=
  ∃ a, a ∈ J ∧ y = π (lam a fun _ => x)

end

end SetModel

namespace Larson2012

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The model `V[r]`, for an element `r` of an extension `W` of `V` with the embedding `i : V → W`:
the union of the classes `L(V_α, r)` for the ordinals `α` of `V`. If `r` is a subset of `V`, then it
is the least transitive class of `W` that contains `V` and `r` and satisfies ZFC. -/
def adjoin {W : Type u} [L.Structure W] [IsZF W] (i : V → W) (r : W) : L.Substructure W :=
  classSub fun z => ∃ α, IsOrd α ∧ InL (opair (i (Vs α)) r) z

end
end Larson2012

