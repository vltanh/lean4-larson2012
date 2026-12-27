module

public import Larson2012.Basic.StationarySets.Clubs
public import SetModel.StationaryTower.Normality

/-!
# The stationary towers and their generic ultrapowers

The notions of Section 1 of P. B. Larson, *Six lectures on the stationary tower*. The conditions of
a tower are the sets `a` that are stationary in `P(⋃ a)`, where `⋃ a` is nonempty.

* `tow o α`: the set of the conditions of `ℙ_{<α}` (`o = none`) or of `ℚ^κ_{<α}` (`o = some κ`).
  `Suits o α`: the conditions on the parameters `o` and `α`.
* `IsAnti P A`, `EquivIn P a b`: antichains and equivalence of conditions in a tower.
* `towF o α h`: the full tower `ℙ_{<α}` (`o = none`) or the size-`κ` tower `ℚ^κ_{<α}`
  (`o = some κ`) as a forcing notion. The order is `Pr` of `SetModel.Ultrapower.Los`.
* `uf G`: the generic filter `G` as a tower ultrafilter. Its ultrapower is `Ult(V, G)`, and
  `(uf G).j` is the generic elementary embedding. `cl G f` is `[f]_G`.
* `OnLevel G X a`: the set `a` belongs to `G` as a stationary subset of `P(X)`.
* `MeetsSize G`: for a size-`κ` tower, `G` contains `[Z]^κ` for some set `Z` of size `κ`.
* `im G X`: the element `j[X]` of `Ult(V, G)`, for `X ∈ V_α`.
* `wf G x`: the element of `Ult(V, G)` that is identified with `x ∈ V_α` when the wellfounded part
  of `Ult(V, G)` is identified with its Mostowski collapse.
* `ClosedUnderSeq G γ`: `Ult(V, G)` is closed under sequences of length `γ` in `V[G]`.
* `IsCollOf G π`: `π` is the Mostowski collapse of `Ult(V, G)` onto a transitive class of `V[G]`.
* `IsCritOf e l`: the ordinal `l` is the critical point of the map `e` of `V` in a model of set
  theory, which can be ill-founded.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {o : Option V} {α : V}

/-! ### The conditions -/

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

theorem subs_subset (o : Option V) (X : V) : subs o X ⊆ power X := by
  cases o with
  | none => exact Subset.refl _
  | some κ => exact fun A hA => mem_power.2 (mem_pkEq.1 hA).1

theorem mem_tow_none {α a : V} : a ∈ tow none α ↔ a ∈ Vs α ∧ Stat a := by
  rw [mem_tow]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun A hA => mem_power.2 (subset_sUnion hA)⟩⟩

theorem mem_tow_some {κ α a : V} :
    a ∈ tow (some κ) α ↔ a ∈ Vs α ∧ Stat a ∧ ∀ A, A ∈ a → A ≼ᶜ κ ∧ κ ≼ᶜ A := by
  rw [mem_tow]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h A hA => ?_, fun h A hA => ?_⟩
  · exact (mem_pkEq.1 (h A hA)).2
  · exact mem_pkEq.2 ⟨subset_sUnion hA, h A hA⟩

theorem tow_some_subset_none {κ : V} (α : V) : tow (some κ) α ⊆ tow none α := fun _ hb =>
  mem_tow_none.2 ⟨(mem_tow.1 hb).1, (mem_tow.1 hb).2.1⟩

/-- `subs o X` has size conditions that `X` meets: `X` is nonempty, and `κ ≤ |X|` for the size-`κ`
tower. -/
def Fits (o : Option V) (X : V) : Prop := X ≠ ∅ ∧ ∀ κ, o = some κ → κ ≼ᶜ X

/-- The subset of a condition that is stationary with the same union is a condition. -/
theorem mem_tow_of_subset {a b : V} (hα : IsLim α) (ha : a ∈ tow o α) (hba : b ⊆ a)
    (hb : Stat b) (hU : sUnion b = sUnion a) : b ∈ tow o α := by
  obtain ⟨h1, -, h2⟩ := mem_tow.1 ha
  exact mem_tow.2 ⟨isTrans_mem_Vs hα hba h1, hb, by rw [hU]; exact Subset.trans hba h2⟩

/-! ### Antichains and equivalent conditions -/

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

end ZF

section ZFC

variable [IsZFC V] {o : Option V} {α : V}

/-! ### The towers as forcing notions -/

/-- A closed set in `subs o X`. -/
theorem Suits.exists_closed (h : Suits o α) {X f : V} (hX : Fits o X)
    (hf : IsFunc f (FinSeq X) X) {x : V} (hx : x ∈ X) :
    ∃ B, x ∈ B ∧ B ∈ subs o X ∧ ClosedSeq f B := by
  cases o with
  | none => exact ⟨X, hx, mem_power.2 (Subset.refl X), closedSeq_self hf⟩
  | some κ =>
    obtain ⟨h1, h2, -⟩ := h.size κ rfl
    obtain ⟨B, h3, h4, h5⟩ := exists_closedSeq_pkEq hf (A := upair x x)
      (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hx) h1.1 h2
      ((leC_of (F := fun _ => ∅) (y := κ) (fun _ _ => h2 _ empty_mem_omega) fun a b ha hb _ => by
        rw [mem_upair, or_self] at ha hb; rw [ha, hb])) (hX.2 κ rfl)
    exact ⟨B, h3 x (by simp), h4, h5⟩

theorem Suits.sUnion_subs (h : Suits o α) {X : V} (hX : Fits o X) : sUnion (subs o X) = X := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (subs_subset o X A hA) z hz
  · obtain ⟨B, h1, h2, -⟩ := h.exists_closed (f := lam (FinSeq X) fun _ => z) hX
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz) hz
    exact mem_sUnion.2 ⟨B, h2, h1⟩

/-- `P(X)` and `[X]^κ` are stationary. -/
theorem Suits.stat_subs (h : Suits o α) {X : V} (hX : Fits o X) : Stat (subs o X) := by
  rw [stat_iff, h.sUnion_subs hX]
  refine ⟨hX.1, fun f hf => ?_⟩
  obtain ⟨B, -, h2, h3⟩ := h.exists_closed hX hf (hf.app_mem (empty_mem_FinSeq X))
  exact ⟨B, h2, h3⟩

theorem Suits.subs_mem (h : Suits o α) {X : V} (hX : Fits o X) (hα : X ∈ Vs α) :
    subs o X ∈ tow o α := by
  refine mem_tow.2 ⟨isTrans_mem_Vs h.lim (subs_subset o X) (power_mem_Vs h.lim hα),
    h.stat_subs hX, ?_⟩
  rw [h.sUnion_subs hX]; exact Subset.refl _

/-- Every set in `V_α` is contained in one that fits. -/
theorem Suits.exists_fits (h : Suits o α) {S : V} (hS : S ∈ Vs α) :
    ∃ X, X ∈ Vs α ∧ S ⊆ X ∧ Fits o X := by
  have h0 : (upair ∅ ∅ : V) ∈ Vs α :=
    have h1 := ord_mem_Vs h.lim (empty_mem_lim h.lim)
    upair_mem_Vs h.lim h1 h1
  cases o with
  | none => exact ⟨S ∪ upair ∅ ∅, union_mem_Vs h.lim hS h0, fun z hz => mem_union.2 (.inl hz),
      nonempty_iff.2 ⟨∅, by simp⟩, fun κ hκ => by cases hκ⟩
  | some κ =>
    obtain ⟨h1, h2, h3⟩ := h.size κ rfl
    have h4 : ∃ β, β ∈ α ∧ κ ≼ᶜ Vs β := by
      by_contra hcon
      push Not at hcon
      have h5 : ∀ β, β ∈ α → Vs β ≼ᶜ κ := fun β hβ => (leC_total _ _).resolve_right (hcon β hβ)
      have h6 : α ⊆ κ := by
        rcases h1.1.mem_or_subset h.lim.1 with h6 | h6
        · exact (hcon κ h6 (leC_of_subset fun z hz => (mem_Vs h1.1).2 (by
            rwa [rk_ord (h1.1.mem hz)]))).elim
        · exact h6
      refine h3 ((leC_of_subset fun z hz => ?_).trans
        (bigU_leC_ord (a := α) (F := Vs) h1.1 h2 (leC_of_subset h6) (by prove_def) h5))
      refine (mem_bigU (by prove_def)).2 ⟨succ (rk z), h.lim.2.2 _ ((mem_Vs h.lim.1).1 hz),
        mem_Vs_succ_rk z⟩
    obtain ⟨β, hβ, h4⟩ := h4
    refine ⟨S ∪ (Vs β ∪ upair ∅ ∅), union_mem_Vs h.lim hS (union_mem_Vs h.lim
      (Vs_mem_Vs h.lim hβ) h0), fun z hz => mem_union.2 (.inl hz), nonempty_iff.2 ⟨∅, by simp⟩,
      fun κ' hκ' => ?_⟩
    obtain rfl := Option.some.inj hκ'
    exact h4.trans (leC_of_subset fun z hz => by simp [hz])

theorem Suits.isPoset (h : Suits o α) : IsPoset (tow o α) (towerRel (tow o α)) :=
  isPoset_towerRel (by
    obtain ⟨X, h1, -, h2⟩ := h.exists_fits (S := ∅) (ord_mem_Vs h.lim (empty_mem_lim h.lim))
    exact ⟨_, h.subs_mem h2 h1⟩)

/-- **Definition 1.6.** The full tower `ℙ_{<α}`, for `o = none`, and the size-`κ` tower
`ℚ^κ_{<α}`, for `o = some κ`, as a forcing notion. -/
noncomputable def towF (o : Option V) (α : V) (h : Suits o α) : ForcingNotion V :=
  ⟨tow o α, towerRel (tow o α), h.isPoset⟩

/-- The towers of height `α < l` belong to `V_l`, for a limit ordinal `l`. -/
theorem towF_mem_Vs {l : V} (hl : IsLim l) (hα : α ∈ l) {h : Suits o α} :
    (towF o α h).P ∈ Vs l ∧ (towF o α h).R ∈ Vs l := by
  have h1 : tow o α ∈ Vs l :=
    isTrans_mem_Vs hl (fun a ha => (mem_tow.1 ha).1) (Vs_mem_Vs hl hα)
  refine ⟨h1, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1)⟩
  replace hz : z ∈ towerRel (tow o α) := hz
  rw [towerRel, mem_sep] at hz; exact hz.1

variable {h : Suits o α}

theorem le_towF {c a : V} : Le (towF o α h).P (towF o α h).R c a ↔
    c ∈ tow o α ∧ a ∈ tow o α ∧ Pr c a := le_towerRel

/-- Splitting a condition of a tower. -/
theorem exists_split (h : Suits o α) {a : V} (ha : a ∈ tow o α) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    ∃ b, b ∈ tow o α ∧ b ⊆ a ∧ sUnion b = sUnion a ∧ Pr b a ∧
      ((∀ x, x ∈ b → D x) ∨ ∀ x, x ∈ b → ¬ D x) := by
  have h1 : ∀ {E : V → Prop}, (DP fun c : Fin 1 → V => E (c 0)) → sep a E ⊆ a :=
    fun hE x hx => ((mem_sep hE).1 hx).1
  rcases (mem_tow.1 ha).2.1.split hD with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨_, mem_tow_of_subset h.lim ha (h1 hD) h2 h3, h1 hD, h3, .of_subset (h1 hD) h3,
      .inl fun x hx => ((mem_sep hD).1 hx).2⟩
  · exact ⟨_, mem_tow_of_subset h.lim ha (h1 hD.not) h2 h3, h1 hD.not, h3,
      .of_subset (h1 hD.not) h3, .inr fun x hx => ((mem_sep hD.not).1 hx).2⟩

/-! ### Generic ultrapowers -/

variable (G : Generic (towF o α h))

/-- The generic filter `G` as a tower ultrafilter. Its ultrapower `(uf G).Ult` is `Ult(V, G)`, and
`(uf G).j : V → Ult(V, G)` is the generic elementary embedding. -/
def uf : TowerUF V where
  J := G.carrier
  exists_mem := G.exists_mem
  empty_notMem h0 := by
    obtain ⟨h1, -⟩ := stat_iff.1 (mem_tow.1 (G.mem_P h0)).2.1
    obtain ⟨x, hx⟩ := nonempty_iff.1 h1
    obtain ⟨y, hy, -⟩ := mem_sUnion.1 hx
    exact notMem_empty y hy
  dir a b ha hb := by
    obtain ⟨c, hc, h1, h2⟩ := G.dir ha hb
    exact ⟨c, hc, (le_towF.1 h1).2.2, (le_towF.1 h2).2.2⟩
  ultra a ha D := by
    obtain ⟨b, hb, hba, h1⟩ := G.meets_below (D := fun b => (∀ x, x ∈ b → x ∩ sUnion a ∈ D) ∨
      ∀ x, x ∈ b → x ∩ sUnion a ∉ D) (by prove_def) ha fun q hq => by
        obtain ⟨b, h1, -, -, h2, h3⟩ := exists_split h (a := q) (le_towF.1 hq).1
          (D := fun x => x ∩ sUnion a ∈ D)
        exact ⟨b, le_towF.2 ⟨h1, (le_towF.1 hq).1, h2⟩, h3⟩
    exact ⟨b, hb, (le_towF.1 hba).2.2, h1⟩

/-- `[f]_G`, for a function `f` of `V` with domain in `G`. Other sets are sent to `j(∅)`. -/
noncomputable def cl (f : V) : (uf G).Ult :=
  open Classical in if hf : ∃ a, a ∈ (uf G).J ∧ IsFn f a then (uf G).cls ⟨f, hf⟩ else (uf G).j ∅

/-- The set `a` of subsets of `X` belongs to `G`, as a stationary subset of `P(X)`: `a ∈ G` and
`⋃ a = X`. In the notation of Remark 1.9, `a ∈ G_X`.

The paper writes `a ∈ G` for this. A set of subsets of `X` can also belong to `G` as a stationary
subset of `P(Y)` for a proper subset `Y` of `X`, for example `P(Y)` itself, and then it is disjoint
from an element of `G_X`. -/
def OnLevel (X a : V) : Prop := a ∈ G ∧ sUnion a = X

/-- For the size-`κ` tower: `[Z]^κ ∈ G` for some set `Z` of size `κ`. If `κ < α`, then this says
that `[κ]^κ ∈ G`. It always holds for the full tower and for the countable tower. -/
def MeetsSize : Prop := ∀ κ, o = some κ → ∃ Z, Z ≼ᶜ κ ∧ pkEq Z κ ∈ G

/-- The element of `Ult(V, G)` represented by `Y ↦ X ∩ Y`, on a condition `a ∈ G` with `X ⊆ ⋃ a`.
Its elements are the `j(x)` for `x ∈ X`, so that it is `j[X]`. -/
noncomputable def im (X : V) : (uf G).Ult :=
  open Classical in
  if hX : ∃ a, a ∈ (uf G).J ∧ X ⊆ sUnion a then
    (uf G).cls ((uf G).fnOf hX.choose hX.choose_spec.1 fun Y => X ∩ Y)
  else (uf G).j ∅

/-- The element of `Ult(V, G)` that is identified with `x ∈ V_α`: the value at `j(x)` of the
Mostowski collapse of `j[T]`, where `T` is the transitive closure of `{x}`. -/
noncomputable def wf (x : V) : (uf G).Ult := col (im G (tc (upair x x))) ((uf G).j x)

/-- The element `u` of `Ult(V, G)` is the ordinal `β ≤ α`: its elements are the ordinals `γ < β`, as
elements of the wellfounded part of `Ult(V, G)`. For `β < α` this says that `u = wf G β`. -/
def IsOrdOf (u : (uf G).Ult) (β : V) : Prop := ∀ z, z ∈ u ↔ ∃ γ, γ ∈ β ∧ z = wf G γ

/-- The element `u` of `Ult(V, G)` is ill-founded in `V[G]`: some function of `V[G]` on `ω` has as
values functions of `V` that represent a descending sequence of elements of `Ult(V, G)`, starting
with an element of `u`. -/
def IllFounded (u : (uf G).Ult) : Prop :=
  ∃ s : G.Ext, IsFn s omega ∧ ∃ r : V → V,
    (∀ k, k ∈ (omega : V) → app s (G.chkEmb k) = G.chkEmb (r k)) ∧
    (∀ k, k ∈ (omega : V) → ∃ a, a ∈ G ∧ IsFn (r k) a) ∧
    cl G (r ∅) ∈ u ∧ ∀ k, k ∈ (omega : V) → cl G (r (succ k)) ∈ cl G (r k)

/-- `Ult(V, G)` is **closed under sequences of length `γ`** in `V[G]`, for `γ < α`: if `s ∈ V[G]` is
a function on `γ` whose values are functions of `V` that represent elements of `Ult(V, G)`, then the
sequence of these elements is in `Ult(V, G)`. It is a function there with domain `γ`, as an element
of the wellfounded part. -/
def ClosedUnderSeq (γ : V) : Prop := ∀ (s : G.Ext) (r : V → V), IsFn s (G.chkEmb γ) →
  (∀ ξ, ξ ∈ γ → app s (G.chkEmb ξ) = G.chkEmb (r ξ)) →
  (∀ ξ, ξ ∈ γ → ∃ a, a ∈ G ∧ IsFn (r ξ) a) →
  ∃ g : (uf G).Ult, IsFn g (wf G γ) ∧ ∀ ξ, ξ ∈ γ → app g (wf G ξ) = cl G (r ξ)

/-- `π` is the Mostowski collapse of `Ult(V, G)` onto a transitive class `M` of `V[G]`, and its
restriction to the functions in any set of `V` is in `V[G]`. -/
structure IsCollOf (π : (uf G).Ult → G.Ext) : Prop where
  mem_iff : ∀ x y, π x ∈ π y ↔ x ∈ y
  trans : ∀ x z, z ∈ π x → ∃ y, z = π y
  amenable : ∀ S : V, ∃ g : G.Ext, ∀ f, f ∈ S → (∃ a, a ∈ G ∧ IsFn f a) →
    ∀ y, opair (G.chkEmb f) y ∈ g ↔ y = π (cl G f)

end ZFC

/-- The ordinal `l` is the **critical point** of the map `e` of `V` in a model of set theory, which
can be ill-founded: it is the least ordinal `l` such that `e(l)` has other elements than the `e(γ)`
for `γ < l`. -/
def IsCritOf {U : Type v} [L.Structure U] [IsZF V] (e : V → U) (l : V) : Prop :=
  IsOrd l ∧ (∀ β, β ∈ l → ∀ z, z ∈ e β → ∃ γ, γ ∈ β ∧ z = e γ) ∧
    ∃ z, z ∈ e l ∧ ∀ γ, γ ∈ l → z ≠ e γ

end Larson2012
