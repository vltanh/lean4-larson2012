module

public import Larson2012.Basic.SetTheory.ElementarySubmodelDefs
public import Larson2012.Basic.SetTheory.Measurable
public import Larson2012.Basic.StationarySets.Defs
public import SetModel.SetTheory.LargeCardinals

/-!
# The definitions of Sections 1 to 3

`V` is an arbitrary model of ZFC, and all notions are notions of `V`. The stationary towers are
defined as in the paper: the conditions are the sets that are stationary in `P(⋃ a)`, where `⋃ a` is
nonempty.

* `tow o α`: the set of the conditions of `ℙ_{<α}` (`o = none`) or of `ℚ^κ_{<α}` (`o = some κ`).
  `Larson2012.Tower` makes it a forcing notion.
* `IsComplJonsson κ`: `κ` is completely Jónsson.
* `sp κ D`, `IsSemiProper κ D`: Definition 3.1, and `IsSemiProperFor o κ D` for both kinds of
  towers.
* `IsAnti P A`, `EquivIn P a b`: antichains and equivalence of conditions in a tower.
* `IsSupercompactFor κ l`, `IsStronglyCompact κ`: Definition 3.14 and strongly compact cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### The stationary towers -/

/-- The sets that can be elements of a condition `a` with `⋃ a = X`: all subsets of `X` for the full
tower, and the subsets of `X` of size `κ` for the size-`κ` tower. -/
noncomputable def subs : Option V → V → V
  | none, X => power X
  | some κ, X => pkEq X κ

@[defn] protected theorem DT.subs (o : Option V) {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => subs o (f c) := by
  cases o with
  | none => change DT fun c => power (f c); prove_def
  | some κ => change DT fun c => pkEq (f c) κ; prove_def

/-- **Definition 1.6.** The conditions of the full tower `ℙ_{<α}`, for `o = none`, and of the
size-`κ` tower `ℚ^κ_{<α}`, for `o = some κ`. -/
noncomputable def tow (o : Option V) (α : V) : V :=
  sep (Vs α) fun a => Stat a ∧ a ⊆ subs o (sUnion a)

@[defn] protected theorem DT.tow (o : Option V) {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => tow o (f c) := by unfold Larson2012.tow; prove_def

theorem mem_tow {o : Option V} {α a : V} :
    a ∈ tow o α ↔ a ∈ Vs α ∧ Stat a ∧ a ⊆ subs o (sUnion a) := by rw [tow, mem_sep]

/-- The conditions on the parameters of a tower: `α > ω` is a limit ordinal and, for the size-`κ`
tower, `κ` is an infinite cardinal less than `|V_α|`. -/
structure Suits (o : Option V) (α : V) : Prop where
  lim : IsLim α
  omega_mem : omega ∈ α
  size : ∀ κ, o = some κ → IsCard κ ∧ omega ⊆ κ ∧ ¬ Vs α ≼ᶜ κ

/-! ### Large cardinals -/

/-- `κ` is a `ℶ`-fixed point: an uncountable cardinal with `|V_κ| = κ`. -/
def IsBethFixed (κ : V) : Prop := IsCard κ ∧ omega ∈ κ ∧ Vs κ ≼ᶜ κ

@[defn] protected theorem DP.isBethFixed {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsBethFixed (f c) := by unfold IsBethFixed; prove_def

/-- The set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ`. -/
noncomputable def jonssonSet (κ a : V) : V :=
  sep (power (Vs κ)) fun X => X ∩ sUnion a ∈ a ∧ κ ≼ᶜ X ∩ κ

@[defn] protected theorem DT.jonssonSet {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => jonssonSet (f c) (g c) := by unfold Larson2012.jonssonSet; prove_def

/-- **Definition 2.1.** The strongly inaccessible cardinal `κ` is **completely Jónsson**: for all
`a ∈ ℙ_{<κ}`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary. -/
def IsComplJonsson (κ : V) : Prop :=
  IsInacc κ ∧ ∀ a, a ∈ tow none κ → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a)

@[defn] protected theorem DP.isComplJonsson {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsComplJonsson (f c) := by unfold IsComplJonsson; prove_def

/-! ### Semi-properness -/

/-- `Y ≺ M` witnesses that `X` can be extended to capture an element of `D`: `X ⊆ Y`, the set
`Y ∩ V_κ` end-extends `X ∩ V_κ`, and `Y ∩ ⋃ d ∈ d` for some `d ∈ D ∩ Y`. -/
def CapturesBy (κ M D X Y : V) : Prop :=
  IsElemSub Y M ∧ X ⊆ Y ∧ EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d

@[defn] protected theorem DP.capturesBy {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => CapturesBy (f c) (g c) (h c) (k c) (l c) := by unfold CapturesBy; prove_def

/-- **Definition 3.1.** `sp(D)` is the set of the `X ≺ V_{κ+1}` of size less than `κ` with `D ∈ X`
for which there is `Y ≺ V_{κ+1}` with `X ⊆ Y` that end-extends `X` below `V_κ` and captures an
element of `D`. -/
noncomputable def sp (κ D : V) : V :=
  sep (Pk κ (Vs (succ κ))) fun X =>
    IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧ ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y

@[defn] protected theorem DT.sp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => sp (f c) (g c) := by unfold Larson2012.sp; prove_def

theorem mem_sp {κ D X : V} : X ∈ sp κ D ↔ (X ⊆ Vs (succ κ) ∧ SizeLt X κ) ∧
    IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧ ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y := by
  rw [sp, mem_sep, mem_Pk]

/-- **Definition 3.1.** `D` is **semi-proper**: `sp(D)` contains a club of `[V_{κ+1}]^{<κ}`.

The paper prints "`sp(D)` is club in `[V_κ]^{<κ}`". The elements of `sp(D)` are subsets of
`V_{κ+1}`, and the analogous Definition 4.7 of P. B. Larson, *Notes on getting presaturation from
collapsing a Woodin cardinal*, for sets of subsets of `ω₁`, says "contains a club". -/
def IsSemiProper (κ D : V) : Prop :=
  ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧ c ⊆ sp κ D

@[defn] protected theorem DP.isSemiProper {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsSemiProper (f c) (g c) := by unfold IsSemiProper; prove_def

/-- **Definition 3.1** for the tower with the parameter `o`. For `ℙ_{<κ}` it is `IsSemiProper κ D`.
For the size-`γ` tower `ℚ^γ_{<κ}`, the club is taken in `[V_{κ+1}]^γ`.

The paper says that `ℚ^γ_{<κ}` needs no separate definition. With `[V_{κ+1}]^{<κ}` the set of the
`[V_β]^γ` for `γ < β < κ`, which is predense in `ℚ^γ_{<κ}`, is not semi-proper, because no `X` that
contains `V_{γ+1}` can be extended to capture an element of it: the trace on `V_β` has size greater
than `γ`. Exercise 3.15 would then be false for `ℚ^γ_{<κ}`. For the same reason, the set
`{[V_β]^ω}`, for one `β` with `ω < β < κ`, would be an example against Exercise 3.4 for the
countable tower: it is an element of `V_κ`, and it is predense in `ℚ_{<κ}`, because almost all
countable `X` have an infinite trace on `V_β`.

The paper states Exercise 3.4 only for `ℙ_{<κ}`. With the definition given here, the form of it for
`ℚ^γ_{<κ}` is `exercise3_4_size`. It concerns the sets `X` with `|X ∩ γ| = γ`, which are almost all
`X` in the case `γ = ω`. -/
def IsSemiProperFor : Option V → V → V → Prop
  | none, κ, D => IsSemiProper κ D
  | some γ, κ, D => ∃ c, IsClubIn (pkEq (Vs (succ κ)) γ) (Vs (succ κ)) c ∧ c ⊆ sp κ D

@[defn] protected theorem DP.isSemiProperFor (o : Option V) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => IsSemiProperFor o (f c) (g c) := by
  cases o with
  | none => change DP fun c => IsSemiProper (f c) (g c); prove_def
  | some γ =>
    change DP fun c => ∃ d, IsClubIn (pkEq (Vs (succ (f c))) γ) (Vs (succ (f c))) d ∧
      d ⊆ sp (f c) (g c)
    prove_def

/-! ### Antichains -/

/-- The set `A` is an antichain in the tower with the set `P` of conditions. -/
def IsAnti (P A : V) : Prop :=
  A ⊆ P ∧ ∀ a, a ∈ A → ∀ b, b ∈ A → a ≠ b → ¬ ∃ d, d ∈ P ∧ Pr d a ∧ Pr d b

@[defn] protected theorem DP.isAnti {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsAnti (f c) (g c) := by unfold IsAnti; prove_def

/-- The conditions `a` and `b` are equivalent: they are compatible with the same conditions. -/
def EquivIn (P a b : V) : Prop :=
  ∀ c, c ∈ P → ((∃ d, d ∈ P ∧ Pr d c ∧ Pr d a) ↔ ∃ d, d ∈ P ∧ Pr d c ∧ Pr d b)

@[defn] protected theorem DP.equivIn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => EquivIn (f c) (g c) (h c) := by unfold EquivIn; prove_def

/-! ### Supercompact and strongly compact cardinals -/

/-- **Definition 3.14.** The cardinal `κ` is **`l`-supercompact**. The embeddings are embeddings
`j : V_θ → N` of rank initial segments of the universe, for all regular `θ > κ, l`, instead of
embeddings of the universe: `N` is transitive and closed under sequences of length `l`, the
critical point of `j` is `κ`, and `l < j(κ)`. The restriction of an embedding `j : V → M` to `V_θ`
has these properties. -/
def IsSupercompactFor (κ l : V) : Prop :=
  ∀ θ, IsReg θ → κ ∈ θ → l ∈ θ → ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧
    l ∈ app j κ ∧ ∀ f, IsFunc f l N → f ∈ N

@[defn] protected theorem DP.isSupercompactFor {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsSupercompactFor (f c) (g c) := by unfold IsSupercompactFor; prove_def

/-- The cardinal `κ` is **strongly compact**: it is regular and uncountable, and every `κ`-complete
filter `F` on a set `S` is contained in a `κ`-complete ultrafilter. -/
def IsStronglyCompact (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ S F, (∀ A, A ∈ F → A ⊆ S) → S ∈ F → ∅ ∉ F →
    (∀ A B, A ∈ F → A ⊆ B → B ⊆ S → B ∈ F) →
    (∀ γ f, γ ∈ κ → IsFunc f γ F → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ F) →
    ∃ U, F ⊆ U ∧ IsComplUF U κ S

end ZF

end Larson2012
