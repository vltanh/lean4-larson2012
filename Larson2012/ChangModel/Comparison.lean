module

public import Larson2012.Basic.Forcing.CollapseFilters
public import Larson2012.Basic.SetTheory.LevyExtension
public import Larson2012.ChangModel.Uniform
public import SetModel.HODWoodin.ConeExtender

/-!
# The Chang models of two models with the same countable sequences of ordinals

* `SameSeq E₁ E₂`: the transitive submodels `A` and `B` of `C` have the ordinals of `C` and the same
  `ω`-sequences of ordinals. Then their Chang models are the same class of `C`
  (`SameSeq.exists_equiv`).
* `CollapseLike e κ`: the extension `U` of `W`, given by `e`, looks like an extension by
  `Col(ω, <κ)`: `κ` is inaccessible in `W` and it is `ω₁` in `U`, and each `ω`-sequence of `U` of
  elements of `W` belongs to an extension of `W` by a forcing of `V_κ`. Then the Chang model of `U`
  satisfies a statement about elements of `W` if and only if the Chang model of each extension of
  `W` by `Col(ω, <κ)` does (`CollapseLike.relP_iff`), because some extension of `W` by a filter on
  `Col(ω, <κ)` with a given condition has the same `ω`-sequences of ordinals as `U`
  (`CollapseLike.exists_sameSeq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section SameSeq

variable {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C] [IsZF A] [IsZF B]
  [IsZF C]

/-- The transitive submodels `A` and `B` of `C` contain the ordinals of `C` and have the same
`ω`-sequences of ordinals. -/
structure SameSeq (E₁ : EndEmb A C) (E₂ : EndEmb B C) : Prop where
  ord_left : ∀ a : C, IsOrd a → ∃ b, E₁ b = a
  ord_right : ∀ a : C, IsOrd a → ∃ b, E₂ b = a
  left : ∀ β s : A, IsOrd β → IsFunc s omega β → ∃ t, E₂ t = E₁ s
  right : ∀ β s : B, IsOrd β → IsFunc s omega β → ∃ t, E₁ t = E₂ s

namespace SameSeq

variable {E₁ : EndEmb A C} {E₂ : EndEmb B C}

omit [IsZF C] in
theorem symm (h : SameSeq E₁ E₂) : SameSeq E₂ E₁ :=
  ⟨h.ord_right, h.ord_left, h.right, h.left⟩

theorem map_funcs (h : SameSeq E₁ E₂) {β : A} {β' : B} (hβ : IsOrd β) (hββ' : E₁ β = E₂ β') :
    E₁ (funcs omega β) = E₂ (funcs omega β') := by
  have hβ' : IsOrd β' := by rw [← E₂.isOrd_iff, ← hββ']; exact E₁.isOrd_iff.2 hβ
  refine SetModel.ext fun u => ?_
  rw [E₁.mem_map, E₂.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := h.left β s hβ (mem_funcs.1 hs)
    refine ⟨t, mem_funcs.2 (E₂.isFunc_iff.1 ?_), ht.symm⟩
    rw [ht, ← hββ', E₂.map_omega, ← E₁.map_omega]; exact E₁.isFunc_iff.2 (mem_funcs.1 hs)
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := h.right β' t hβ' (mem_funcs.1 ht)
    refine ⟨s, mem_funcs.2 (E₁.isFunc_iff.1 ?_), hs.symm⟩
    rw [hs, hββ', E₁.map_omega, ← E₂.map_omega]; exact E₂.isFunc_iff.2 (mem_funcs.1 ht)

theorem exists_inChang (h : SameSeq E₁ E₂) {x : A} (hx : InChang x) :
    ∃ y : B, InChang y ∧ E₂ y = E₁ x := by
  obtain ⟨β, hβ, hx⟩ := hx
  obtain ⟨β', hβ'⟩ := h.ord_right _ (E₁.isOrd_iff.2 hβ)
  have h1 := h.map_funcs hβ hβ'.symm
  have h2 : InL (E₂ (funcs omega β')) (E₁ x) := by
    rw [← h1]; exact (E₁.inL_iff fun α hα => h.ord_left α hα).2 hx
  obtain ⟨y, hy⟩ := InL.exists_of_emb E₂ (fun α hα => h.ord_right α hα) ⟨_, rfl⟩ h2
  rw [← hy, E₂.inL_iff fun α hα => h.ord_right α hα] at h2
  exact ⟨y, ⟨β', by rw [← E₂.isOrd_iff, hβ']; exact E₁.isOrd_iff.2 hβ, h2⟩, hy⟩

/-- **The Chang models of two models with the same `ω`-sequences of ordinals are the same.** -/
theorem exists_equiv (h : SameSeq E₁ E₂) :
    ∃ f : Chang A ≃[L] Chang B, ∀ x : Chang A, E₂ (f x : B) = E₁ (x : A) := by
  have h1 : ∀ x : Chang A, ∃ y : Chang B, E₂ (y : B) = E₁ (x : A) := fun x =>
    let ⟨y, hy, h2⟩ := h.exists_inChang x.property; ⟨⟨y, hy⟩, h2⟩
  choose f hf using h1
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (E₁.inj ?_), fun y => ?_⟩
    · rw [← hf, ← hf, hxy]
    · obtain ⟨x, hx, h2⟩ := h.symm.exists_inChang y.property
      exact ⟨⟨x, hx⟩, Subtype.ext (E₂.inj ((hf _).trans h2))⟩
  refine ⟨equivOfMem (Equiv.ofBijective f hbij) fun x y => ?_, hf⟩
  rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe, ← E₂.mem_iff, ← E₁.mem_iff]
  change E₂ (f x : B) ∈ E₂ (f y : B) ↔ _
  rw [hf, hf]

/-- Two models with the same `ω`-sequences of ordinals have the same truths in the Chang model. -/
theorem relP_iff (h : SameSeq E₁ E₂) {n : ℕ} {Φ : ∀ M : ZModel.{u}, (Fin n → M) → Prop}
    (hΦ : UP Φ) {c : Fin n → A} {c' : Fin n → B} (hc : ∀ i, E₁ (c i) = E₂ (c' i)) :
    relP (InChang (V := A)) Φ c ↔ relP (InChang (V := B)) Φ c' := by
  obtain ⟨f, hf⟩ := h.exists_equiv
  have key : ∀ (h1 : ∀ i, InChang (c i)) (h2 : ∀ i, InChang (c' i)),
      (Φ ⟨Chang B⟩ (fun i => ⟨c' i, h2 i⟩) ↔ Φ ⟨Chang A⟩ fun i => ⟨c i, h1 i⟩) := fun h1 h2 => by
    rw [← UP.map_iff hΦ f.toElementaryEmbedding]
    refine iff_of_eq (congrArg _ (funext fun i => Subtype.ext (E₂.inj ?_)))
    exact (hc i).symm.trans (hf ⟨c i, h1 i⟩).symm
  constructor
  · rintro ⟨h1, h3⟩
    have h2 : ∀ i, InChang (c' i) := fun i => by
      obtain ⟨y, hy, h4⟩ := h.exists_inChang (h1 i)
      rwa [← E₂.inj (h4.trans (hc i))]
    exact ⟨h2, (key h1 h2).2 h3⟩
  · rintro ⟨h2, h3⟩
    have h1 : ∀ i, InChang (c i) := fun i => by
      obtain ⟨y, hy, h4⟩ := h.symm.exists_inChang (h2 i)
      rwa [← E₁.inj (h4.trans (hc i).symm)]
    exact ⟨h1, (key h1 h2).1 h3⟩

omit [IsZF C] in
/-- Two submodels with the same ordinals and the same Chang model have the same `ω`-sequences of
ordinals. -/
theorem of_inChang (h₁ : ∀ a : C, IsOrd a → ∃ b, E₁ b = a) (h₂ : ∀ a : C, IsOrd a → ∃ b, E₂ b = a)
    (h : ∀ z, (∃ x, InChang x ∧ z = E₁ x) ↔ ∃ y, InChang y ∧ z = E₂ y) : SameSeq E₁ E₂ :=
  ⟨h₁, h₂, fun _ s hβ hs => let ⟨t, _, ht⟩ := (h _).1 ⟨s, .seq hβ hs, rfl⟩; ⟨t, ht.symm⟩,
    fun _ s hβ hs => let ⟨t, _, ht⟩ := (h _).2 ⟨s, .seq hβ hs, rfl⟩; ⟨t, ht.symm⟩⟩

end SameSeq

end SameSeq

section Collapse

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U]

/-- The extension `U` of `W` looks like an extension by `Col(ω, <κ)` for the `ω`-sequences of
elements of `W`. -/
structure CollapseLike (e : EndEmb W U) (κ : W) : Prop where
  inacc : IsInacc κ
  caught : e.Caught κ
  omega1 : IsOmega1 (e κ)
  ord : ∀ a : U, IsOrd a → ∃ b, a = e b

namespace CollapseLike

variable [Countable W] [Countable U] {e : EndEmb W U} {κ : W}

omit [Countable W] [Countable U] in
theorem _root_.SetModel.Generic.collapseLike (hκ : IsInacc κ) (G : Generic (levyCol κ)) :
    CollapseLike G.chkEmb κ :=
  ⟨hκ, G.caught_levyCol hκ, G.isOmega1_chk_levyCol hκ, fun _ ha =>
    let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩⟩

omit [Countable U] in
/-- **The union of the generic filters on the initial segments.** Let `K` be a `U`-generic filter on
the partial order of the filters `h ∈ U` that are `W`-generic for `Col(ω, <α)`, `α < κ`. The union
`H` of the filters in `K` is `W`-generic for `Col(ω, <κ)`, and `W[H]` and `U` have the same
`ω`-sequences of ordinals. -/
theorem exists_sameSeq_union (h : CollapseLike e κ) (K : Generic (collapseFilters e h.inacc.1.1)) :
    ∃ (H : Generic (levyCol κ)) (E : EndEmb H.Ext K.Ext),
      (∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z) ∧
      (∀ x, E (H.chkEmb x) = K.chkEmb (e x)) ∧ SameSeq E K.chkEmb := by
  obtain ⟨H, hH⟩ := h.caught.exists_filterUnion h.inacc K h.omega1
  obtain ⟨E, hE⟩ := exists_filterUnion_ext hH
  refine ⟨H, E, hH, hE, fun a ha => ?_, fun a ha => K.exists_eq_chk_of_isOrd ha,
    fun β s hβ hs => ?_, fun β s hβ hs => ?_⟩
  · obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd ha
    obtain ⟨c, rfl⟩ := h.ord b (K.chkEmb.isOrd_iff.1 ha)
    exact ⟨_, hE c⟩
  · obtain ⟨t, ht⟩ := h.caught.exists_eq_of_isFn_ext h.inacc h.omega1 hH hE hs.isFn fun n hn =>
      let ⟨b, hb⟩ := H.exists_eq_chk_of_isOrd (hβ.mem (hs.app_mem hn)); ⟨b, hb.symm⟩
    exact ⟨t, ht.symm⟩
  · exact h.caught.exists_eq_of_isFn h.inacc h.omega1 h.ord hH hE hs.isFn fun n hn =>
      h.ord _ (hβ.mem (hs.app_mem hn))

/-- An extension by `Col(ω, <κ)` with a filter that contains a given condition and with the same
`ω`-sequences of ordinals as `U`. The filter `K` of `exists_sameSeq_union` is taken to contain a
filter with this condition. -/
theorem exists_sameSeq (h : CollapseLike e κ) {p : W} (hp : p ∈ colP κ) :
    ∃ (ℍ : ForcingNotion U) (K : Generic ℍ) (H : Generic (levyCol κ)) (E : EndEmb H.Ext K.Ext),
      p ∈ H ∧ (∀ x, E (H.chkEmb x) = K.chkEmb (e x)) ∧ SameSeq E K.chkEmb := by
  obtain ⟨z, hz, hpz⟩ := h.caught.exists_mem_collapseFilters h.inacc h.omega1 hp
  obtain ⟨K, hK⟩ := exists_generic _ hz
  obtain ⟨H, E, hH, h1⟩ := h.exists_sameSeq_union K
  exact ⟨_, K, H, E, (hH p).2 ⟨z, hK, hpz⟩, h1⟩

/-- **Truth in the Chang model of a collapse extension.** The Chang model of `U` satisfies a
uniformly definable statement about elements of `W` if and only if the Chang model of every
extension of `W` by `Col(ω, <κ)` does. -/
theorem relP_iff (h : CollapseLike e κ) {n : ℕ} {Φ : ∀ M : ZModel.{u}, (Fin n → M) → Prop}
    (hΦ : UP Φ) (c : Fin n → W) : relP (InChang (V := U)) Φ (fun i => e (c i)) ↔
      ∀ H : Generic (levyCol κ), relP (InChang (V := H.Ext)) Φ fun i => H.chkEmb (c i) := by
  constructor
  · intro h1 H
    by_contra h2
    obtain ⟨p, hp, h3⟩ := UP.exists_forced (Q := fun M c => ¬ relP (InChang (V := M)) Φ c)
      (by prove_up) H (fun i => chk (c i)) h2
    obtain ⟨ℍ, K, H', E, h4, h5, h6⟩ := h.exists_sameSeq (H.mem_P hp)
    exact h3 H' h4 ((h6.relP_iff hΦ fun i => h5 (c i)).2 h1)
  · intro h1
    obtain ⟨ℍ, K, H, E, -, h5, h6⟩ := h.exists_sameSeq (empty_mem_colP κ)
    exact (h6.relP_iff hΦ fun i => h5 (c i)).1 (h1 H)

omit [Countable W] in
/-- The formula of `exists_formula` is definable in each model. -/
theorem _root_.SetModel.UP.dp_cons {n m : ℕ} {Q : ∀ M : ZModel.{u}, M → (Fin n → M) → Prop}
    (hQ : UP fun M (c : Fin (n + 1) → M) => Q M (c 0) fun i => c i.succ)
    {f : (Fin m → W) → W} {w : (Fin m → W) → Fin n → W} (hf : DT f)
    (hw : ∀ i, DT fun d => w d i) : DP fun d => Q ⟨W⟩ (f d) (w d) :=
  (hQ.dp ⟨W⟩).subst (t := Fin.cons f fun i d => w d i) (Fin.cases hf hw)

/-- For a uniformly definable statement `Φ`, one formula gives in each model `W` the truth of `Φ`
in the Chang model of the extensions that look like an extension by `Col(ω, <κ)`. -/
theorem exists_formula {n : ℕ} {Φ : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hΦ : UP Φ) :
    ∃ Q : ∀ M : ZModel.{u}, M → (Fin n → M) → Prop,
      (UP fun M (c : Fin (n + 1) → M) => Q M (c 0) fun i => c i.succ) ∧
      ∀ {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
        [Countable U] {e : EndEmb W U} {κ : W}, CollapseLike e κ → ∀ c : Fin n → W,
          (Q ⟨W⟩ κ c ↔ relP (InChang (V := U)) Φ fun i => e (c i)) := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun M (c : Fin n → M) => relP (InChang (V := M)) Φ c := by prove_up
  refine ⟨fun M κ c => Forces (colP κ) (colR κ) χ ∅ fun i => chk (c i),
    UP.forces χ (by prove_up) (by prove_up) (by prove_up) fun i => by prove_up,
    fun {W U} _ _ _ _ _ _ e κ h c => ?_⟩
  rw [h.relP_iff hΦ]
  refine (forces_iff (ℙ := levyCol κ)).trans ⟨fun h1 H => (hχ ⟨H.Ext⟩ _).2 (h1.2 H ?_),
    fun h1 => ⟨empty_mem_colP κ, fun H _ => (hχ ⟨H.Ext⟩ _).1 (h1 H)⟩⟩
  obtain ⟨a, ha⟩ := H.exists_mem
  exact H.up ha (le_colR.2 ⟨H.mem_P ha, empty_mem_colP κ, fun z hz => (notMem_empty z hz).elim⟩)

omit [Countable U] in
/-- **Small extensions.** If `U` looks like an extension of `W` by `Col(ω, <κ)`, then it looks like
an extension by `Col(ω, <κ)` of each extension of `W` in `U` by a forcing of `V_κ`. -/
theorem small_ext (h : CollapseLike e κ) {ℚ : ForcingNotion W} (hℚ : ℚ.P ∈ Vs κ) (k : Generic ℚ)
    {g : U} (hg : ∀ x, x ∈ g ↔ ∃ q, q ∈ k ∧ x = e q) (E : EndEmb k.Ext U)
    (hE : ∀ a, E (k.val a) = ev g (e a)) : CollapseLike E (k.chkEmb κ) := by
  have hEe : ∀ x, E (k.chkEmb x) = e x := fun x => by
    rw [k.chkEmb_apply, hE, e.map_chk, ev_chk]
  have hO : ∀ a : U, IsOrd a → ∃ b, a = E b := fun a ha =>
    let ⟨b, hb⟩ := h.ord a ha; ⟨_, hb.trans (hEe b).symm⟩
  have hκO : IsOrd κ := h.inacc.1.1.1
  refine ⟨k.isInacc_chk h.inacc hℚ, fun F hF hFv => ?_, by rw [hEe]; exact h.omega1, hO⟩
  -- the values of the sequence have ordinal indices
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ n, n ∈ (omega : U) → app F n ∈ E Y := by
    obtain ⟨β, hβ⟩ := hO _ (isOrd_rk (repl omega (app F)))
    refine ⟨Vs β, fun n hn => ?_⟩
    obtain ⟨v, hv⟩ := hFv n hn
    have h1 := rk_mem (mem_repl_of_mem (F := app F) hn)
    rw [hv, hβ, ← E.map_rk, E.mem_iff] at h1
    rw [hv, E.mem_iff]
    exact (mem_Vs (E.isOrd_iff.1 (hβ ▸ isOrd_rk _))).2 h1
  obtain ⟨α, f, hα, hf, hfY, -⟩ := exists_ordinal_enum Y
  obtain ⟨o, -, ho⟩ := exists_fn (R := fun n y => y ∈ E α ∧ app (E f) y = app F n) (omega : U)
    (fun n hn => by
      obtain ⟨y, hy, h1⟩ := E.mem_map.1 (hY n hn)
      rw [← hfY, mem_ran] at hy
      obtain ⟨ξ, h2⟩ := hy
      obtain ⟨ξ, hξ, h3⟩ := hf.mem_iff.1 h2
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      exact ⟨E ξ, E.mem_iff.2 hξ, by rw [← E.map_app, h1]⟩)
  -- one sequence codes the filter and the indices
  obtain ⟨a₀, ha₀⟩ := k.exists_mem
  have hgc : g ≼ᶜ omega := (leC_of_subset fun x hx => by
    obtain ⟨q, hq, rfl⟩ := (hg x).1 hx
    exact e.mem_iff.2 (k.mem_P hq)).trans
      (EndEmb.countable_of_sizeLt h.omega1 (h.inacc.sizeLt_of_mem hℚ))
  obtain ⟨c, -, hc1, hc2⟩ := exists_enum_omega (e a₀) hgc
  have hc3 : ∀ n, n ∈ (omega : U) → app c n ∈ g := fun n hn =>
    (hc1 n hn).elim (fun h1 => h1) fun h1 => by rw [h1]; exact (hg _).2 ⟨_, ha₀, rfl⟩
  let F' : U := lam omega fun n => opair (app c n) (app o n)
  have hF' : ∀ n, n ∈ (omega : U) → app F' n = opair (app c n) (app o n) := fun n hn => app_lam hn
  obtain ⟨ℚ', hℚ', k', g', hg', a, ha⟩ := h.caught F' (isFn_lam _) fun n hn => by
    obtain ⟨q, -, h1⟩ := (hg _).1 (hc3 n hn)
    obtain ⟨ξ, hξ, h2⟩ := E.mem_map.1 (ho n hn).1
    obtain ⟨b, hb⟩ := h.ord _ (E.isOrd_iff.2 (hα.mem hξ))
    exact ⟨opair q b, by rw [hF' n hn, h1, h2, hb, e.map_opair]⟩
  have hg1 : ∀ q, e q ∈ g' ↔ q ∈ k' :=
    fun q => (hg' _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E₁ : EndEmb k'.Ext U := Generic.evEmb e hg1
  have hE₁ : ∀ x, E₁ (k'.chkEmb x) = e x := fun x => Generic.evEmb_chk e hg1 x
  have ha' : E₁ (k'.val a) = F' := by rw [ha]; exact Generic.evEmb_val e hg1 a
  have hω : ∀ {n}, n ∈ (omega : k'.Ext) → E₁ n ∈ (omega : U) := fun {n} hn => by
    rw [← E₁.map_omega]; exact E₁.mem_iff.2 hn
  have hF₂ : ∀ n, n ∈ (omega : k'.Ext) → E₁ (pfst (app (k'.val a) n)) = app c (E₁ n) :=
    fun n hn => by rw [E₁.map_pfst, E₁.map_app, ha', hF' _ (hω hn), pfst_opair]
  have hs1 : ∀ x, x ∈ repl omega (fun n => pfst (app (k'.val a) n)) ↔
      ∃ q, q ∈ k ∧ x = k'.chkEmb q := fun x => by
    rw [mem_repl]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨q, hq, h1⟩ := (hg _).1 (hc3 _ (hω hn))
      exact ⟨q, hq, E₁.eq_iff.1 (by rw [hF₂ n hn, h1, hE₁])⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨n', hn', h1⟩ := hc2 (e q) ((hg _).2 ⟨q, hq, rfl⟩)
      obtain ⟨n, hn, rfl⟩ := E₁.exists_omega hn'
      exact ⟨n, hn, E₁.eq_iff.1 (by rw [hF₂ n hn, h1, hE₁])⟩
  -- the quotient, and a name for the sequence
  obtain ⟨𝕋, h𝕋, G, hG⟩ := k'.exists_quotient k hs1
  have hG' : ∀ x, x ∈ g' ↔ ∃ t, t ∈ G ∧ x = E t := fun x => by
    rw [hg']
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, (hG _).2 ⟨p, hp, rfl⟩, (hEe p).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hG t).1 ht
      exact ⟨p, hp, hEe p⟩
  refine ⟨𝕋, mem_Vs'.2 ?_, G, g', hG', ?_⟩
  · obtain ⟨β, hβ, h1⟩ := mem_Vs'.1 hℚ'
    refine ⟨k.chkEmb β, k.chkEmb.mem_iff.2 hβ, fun t ht => ?_⟩
    obtain ⟨p, hp, rfl⟩ := k.chkEmb.mem_map.1 (h𝕋 t ht)
    exact (k.chkEmb.mem_Vs_iff (hκO.mem hβ)).2 (h1 p hp)
  · have hG1 : ∀ q, E q ∈ g' ↔ q ∈ G :=
      fun q => (hG' _).trans ⟨fun ⟨q', h1, h2⟩ => E.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
    let E₂ : EndEmb G.Ext U := Generic.evEmb E hG1
    have hE₂ : ∀ x, E₂ (G.chkEmb x) = E x := fun x => Generic.evEmb_chk E hG1 x
    have h1 : E₂ (G.val (k.chkEmb a)) = F' := by
      rw [ha, ← hEe]; exact Generic.evEmb_val E hG1 _
    obtain ⟨b, hb⟩ := G.val_surjective
      (lam omega fun n => app (G.chkEmb f) (psnd (app (G.val (k.chkEmb a)) n)))
    refine ⟨b, ((isFn_lam _).ext hF fun n hn => ?_ : lam omega (fun n =>
      app (E f) (psnd (app F' n))) = F).symm.trans ?_⟩
    · rw [app_lam hn, hF' n hn, psnd_opair]; exact (ho n hn).2
    · rw [← Generic.evEmb_val E hG1 b, hb]
      refine ((congrArg (fun w => lam w _) E₂.map_omega).symm.trans (E₂.map_lam fun w _ => ?_).symm)
      rw [E₂.map_app, hE₂, E₂.map_psnd, E₂.map_app, h1]

end CollapseLike

end Collapse

end Larson2012
