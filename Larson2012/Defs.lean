module

public import Larson2012.Basic.SetTheory.SeqClosure
public import SetModel.SetTheory.LargeCardinals
public import SetModel.StationaryTower.Transfer

/-!
# The definitions of Sections 1 to 3

`V` is an arbitrary model of ZFC, and all notions are notions of `V`. The stationary towers are
defined as in the paper: the conditions are the sets that are stationary in `P(⋃ a)`, where `⋃ a` is
nonempty, and the clubs are given by functions from the finite sequences of elements of `X` to `X`.

* `ClosedSeq f A`: the set `A` is closed under `f : X^{<ω} → X`.
* `pkEq X κ` is `[X]^κ`. The set `[X]^{<κ}` is `Pk κ X`.
* `IsClubIn S X c`, `IsStatIn S X a`: `c` is club, `a` is stationary, in `S`, where `S` is one of
  `P(X)`, `[X]^κ`, `[X]^{<κ}`.
* `Club c`, `Stat a`: `c` is club in `P(⋃ c)`, `a` is stationary in `P(⋃ a)`.
* `tow o α`: the set of the conditions of `ℙ_{<α}` (`o = none`) or of `ℚ^κ_{<α}` (`o = some κ`), and
  `towF o α h` the forcing notion. The order is `Pr` of `SetModel.Ultrapower.Los`.
* `uf G`: the generic filter `G` as a tower ultrafilter. Its ultrapower is `Ult(V, G)`, and
  `(uf G).j` is the generic elementary embedding.
* `im G X`: the element `j[X]` of `Ult(V, G)`, for `X ∈ V_α`.
* `wf G x`: the element of `Ult(V, G)` that is identified with `x ∈ V_α` when the wellfounded part
  of `Ult(V, G)` is identified with its Mostowski collapse.
* `IsCritOf e l`: the ordinal `l` is the critical point of the map `e` of `V` in a model of set
  theory, which can be ill-founded.
* `IsComplJonsson κ`: `κ` is completely Jónsson.
* `IsElemSub X M`: `X ≺ M`. `EndExtends Y X`: the set `Y` end-extends `X`.
* `sp κ D`, `IsSemiProper κ D`: Definition 3.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Clubs and stationary sets -/

/-- `[X]^κ`: the set of the subsets of `X` of size `κ`. -/
noncomputable def pkEq (X κ : V) : V := sep (power X) fun A => A ≼ᶜ κ ∧ κ ≼ᶜ A

@[defn] protected theorem DT.pkEq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => pkEq (f c) (g c) := by unfold Larson2012.pkEq; prove_def

@[simp] theorem mem_pkEq {X κ A : V} : A ∈ pkEq X κ ↔ A ⊆ X ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A := by
  rw [pkEq, mem_sep, mem_power]

/-- **Definition 1.1.** The set `c` is club in `S`, where `S` is `P(X)`, `[X]^κ` or `[X]^{<κ}`:
for some function `f : X^{<ω} → X`, it is the set of the elements of `S` that are closed under `f`.
-/
def IsClubIn (S X c : V) : Prop :=
  ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ∈ c ↔ A ∈ S ∧ ClosedSeq f A

/-- **Definition 1.1.** The set `a ⊆ P(X)` is stationary in `S`, where `X` is nonempty and `S` is
`P(X)`, `[X]^κ` or `[X]^{<κ}`: it intersects every set that is club in `S`. -/
def IsStatIn (S X a : V) : Prop :=
  X ≠ ∅ ∧ a ⊆ power X ∧ ∀ c, IsClubIn S X c → ∃ A, A ∈ a ∧ A ∈ c

/-- The set `c` is club in `P(⋃ c)`. -/
def Club (c : V) : Prop := IsClubIn (power (sUnion c)) (sUnion c) c

/-- The set `a` is stationary in `P(⋃ a)`. -/
def Stat (a : V) : Prop := IsStatIn (power (sUnion a)) (sUnion a) a

section

variable {f g h : (Fin n → V) → V}

@[defn] protected theorem DP.isClubIn (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsClubIn (f c) (g c) (h c) := by unfold IsClubIn; prove_def

@[defn] protected theorem DP.isStatIn (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsStatIn (f c) (g c) (h c) := by unfold IsStatIn; prove_def

@[defn] protected theorem DP.club (hf : DT f) : DP fun c => Club (f c) := by
  unfold Club; prove_def

@[defn] protected theorem DP.stat (hf : DT f) : DP fun c => Stat (f c) := by
  unfold Stat; prove_def

end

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

/-- `U` is a `κ`-complete ultrafilter on the set `S`. -/
structure IsComplUF (U κ S : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ S
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U
  ultra : ∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U
  complete : ∀ γ f, γ ∈ κ → IsFunc f γ U → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ U

theorem isComplUF_iff {U κ S : V} : IsComplUF U κ S ↔ (∀ A, A ∈ U → A ⊆ S) ∧ ∅ ∉ U ∧
    (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U) ∧ (∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U) ∧
    ∀ γ, ∀ f, γ ∈ κ → IsFunc f γ U → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isComplUF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsComplUF (f c) (g c) (h c) := by
  simp only [isComplUF_iff]; prove_def

/-- The cardinal `κ` is **measurable**: it is uncountable and carries a `κ`-complete nonprincipal
ultrafilter. -/
def IsMeasurable (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∃ U, IsComplUF U κ κ ∧ ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U

@[defn] protected theorem DP.isMeasurable {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsMeasurable (f c) := by unfold IsMeasurable; prove_def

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

/-- `X ≺ M`: the set `X` is a nonempty elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ X ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

@[defn] protected theorem DP.isElemSub {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsElemSub (f c) (g c) := by unfold IsElemSub; prove_def

/-- The set `Y` **end-extends** `X`: `X ⊆ Y` and `X = Y ∩ V_β` for the least `β` with `X ⊆ V_β`,
which is the rank of `X`. -/
def EndExtends (Y X : V) : Prop := X ⊆ Y ∧ X = Y ∩ Vs (rk X)

@[defn] protected theorem DP.endExtends {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => EndExtends (f c) (g c) := by unfold EndExtends; prove_def

/-- `Y ≺ M` witnesses that `X` can be extended to capture an element of `D`: `X ⊆ Y`, the set
`Y ∩ V_κ` end-extends `X ∩ V_κ`, and `Y ∩ ⋃ d ∈ d` for some `d ∈ D ∩ Y`. -/
def CapturesBy (κ M D X Y : V) : Prop :=
  IsElemSub Y M ∧ X ⊆ Y ∧ EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d

@[defn] protected theorem DP.capturesBy {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => CapturesBy (f c) (g c) (h c) (k c) (l c) := by unfold CapturesBy; prove_def

/-- **Definition 3.1.** `sp(D)` is the set of the `X ≺ V_{κ+1}` of size less than `κ` with `D ∈ X`
for which some `Y ≺ V_{κ+1}` contains `X`, end-extends it below `V_κ`, and captures an element of
`D`. -/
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
`V_{κ+1}`, and the companion notes (Definition 4.7) say "contains a club". -/
def IsSemiProper (κ D : V) : Prop :=
  ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧ c ⊆ sp κ D

@[defn] protected theorem DP.isSemiProper {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsSemiProper (f c) (g c) := by unfold IsSemiProper; prove_def

end ZF

end Larson2012
