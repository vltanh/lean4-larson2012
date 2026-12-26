module

public import Larson2012.ChangModel.Uniform
public import SetModel.Forcing.SymmetricCollapse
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
  `W` by `Col(ω, <κ)` does (`CollapseLike.relP_iff`).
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

/-- An extension by `Col(ω, <κ)` with a filter that contains a given condition and with the same
`ω`-sequences of ordinals as `U`. -/
theorem exists_sameSeq (h : CollapseLike e κ) {p : W} (hp : p ∈ colP κ) :
    ∃ (ℍ : ForcingNotion U) (K : Generic ℍ) (H : Generic (levyCol κ)) (E : EndEmb H.Ext K.Ext),
      p ∈ H ∧ (∀ x, E (H.chkEmb x) = K.chkEmb (e x)) ∧ SameSeq E K.chkEmb := by
  obtain ⟨ℍ, K, H, E, h1, h2, h3, h4⟩ :=
    h.caught.exists_symmetric h.inacc h.omega1 h.ord hp
  refine ⟨ℍ, K, H, E, h1, h2, fun a ha => ?_, fun a ha => K.exists_eq_chk_of_isOrd ha,
    fun β s hβ hs => ?_, fun β s hβ hs => ?_⟩
  · obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd ha
    obtain ⟨c, rfl⟩ := h.ord b (K.chkEmb.isOrd_iff.1 ha)
    exact ⟨_, h2 c⟩
  · obtain ⟨t, ht⟩ := h4 s hs.isFn fun n hn =>
      let ⟨b, hb⟩ := H.exists_eq_chk_of_isOrd (hβ.mem (hs.app_mem hn)); ⟨b, hb.symm⟩
    exact ⟨t, ht.symm⟩
  · exact h3 s hs.isFn fun n hn => h.ord _ (hβ.mem (hs.app_mem hn))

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

end CollapseLike

end Collapse

end Larson2012
