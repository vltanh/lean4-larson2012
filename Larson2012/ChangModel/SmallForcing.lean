module

public import Larson2012.Basic.ChangModel.Comparison
public import Larson2012.ChangModel.ProductForcing
public import SetModel.HODWoodin.ConeExtender

/-!
# The theory of the Chang model and small forcing (Remark 6.4)

* `relP_chang_iff_of_surjective`, `chang_equiv_of_surjective`: isomorphic models have the same
  truths in their Chang models.
* `chang_equiv_levyCol`: the Chang models of all extensions by `Col(ω, <δ)` are elementarily
  equivalent, for an inaccessible cardinal `δ`, because the construction of the proof of Theorem 6.2
  gives a filter that contains a given condition (`CollapseLike.relP_iff`).
* `exists_levyCol_of_forcEquiv`: if `Col(ω, <δ)` absorbs `ℙ`, then each extension of `V[H]` by
  `Col(ω, <δ)`, for a generic filter `H` on `ℙ`, is an extension of `V` by `Col(ω, <δ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Iso

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] {n : ℕ}
  {Φ : ∀ M : ZModel.{u}, (Fin n → M) → Prop}

theorem relP_chang_iff_of_surjective (hΦ : UP Φ) (E : EndEmb A B) (hE : Function.Surjective E)
    (c : Fin n → A) :
    relP (InChang (V := A)) Φ c ↔ relP (InChang (V := B)) Φ fun i => E (c i) := by
  have h : SameSeq E (EndEmb.id B) := ⟨fun a _ => hE a, fun a _ => ⟨a, rfl⟩,
    fun _ s _ _ => ⟨E s, rfl⟩, fun _ s _ _ => hE s⟩
  exact h.relP_iff hΦ fun _ => rfl

end Iso

section Theory

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B]

/-- The Chang models of `A` and `B` are elementarily equivalent if they have the same truths without
parameters. -/
theorem chang_elementarilyEquivalent (h : ∀ Φ : ∀ M : ZModel.{u}, (Fin 0 → M) → Prop, UP Φ →
    (relP (InChang (V := A)) Φ ![] ↔ relP (InChang (V := B)) Φ ![])) : Chang A ≅[L] Chang B := by
  refine elementarilyEquivalent_iff.2 fun φ => ?_
  have h1 := h (fun M c => BoundedFormula.Realize φ Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩
  rw [SetModel.relP_iff ![] fun i => i.elim0, SetModel.relP_iff ![] fun i => i.elim0] at h1
  have key : ∀ (M : Type u) [L.Structure M] (c : Fin 0 → M),
      BoundedFormula.Realize φ Empty.elim c ↔ M ⊨ φ := fun M _ c =>
    iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  exact (key _ _).symm.trans (h1.trans (key _ _))

/-- Isomorphic models have elementarily equivalent Chang models. -/
theorem chang_equiv_of_surjective (E : EndEmb A B) (hE : Function.Surjective E) :
    Chang A ≅[L] Chang B := chang_elementarilyEquivalent fun Φ hΦ => by
  have h := relP_chang_iff_of_surjective hΦ E hE ![]
  rwa [show (fun i => E (![] i)) = ![] from Subsingleton.elim _ _] at h

end Theory

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}

/-- The Chang models of the extensions by `Col(ω, <δ)` have the same theory, for an inaccessible
cardinal `δ`. -/
theorem chang_equiv_levyCol (hδ : IsInacc δ) (K K' : Generic (levyCol δ)) :
    Chang K.Ext ≅[L] Chang K'.Ext := chang_elementarilyEquivalent fun Φ hΦ => by
  have h := ((K.collapseLike hδ).relP_iff hΦ ![]).trans ((K'.collapseLike hδ).relP_iff hΦ ![]).symm
  rwa [show (fun i => K.chkEmb (![] i)) = ![] from Subsingleton.elim _ _,
    show (fun i => K'.chkEmb (![] i)) = ![] from Subsingleton.elim _ _] at h

omit [Countable V] in
/-- **The absorption of a small forcing.** If `ℙ × Col(ω, <δ)` is forcing equivalent to
`Col(ω, <δ)`, then each extension `V[H][K']` by `ℙ` and `Col(ω, <δ)` is isomorphic to an extension
`V[K]` by `Col(ω, <δ)`, so that their Chang models have the same theory. -/
theorem exists_levyCol_of_forcEquiv {ℙ : ForcingNotion V}
    (ha : ForcEquiv (prodF ℙ (levyCol δ)) (levyCol δ)) (H : Generic ℙ)
    (K' : Generic (levyCol (H.chkEmb δ))) :
    ∃ K : Generic (levyCol δ), Chang K.Ext ≅[L] Chang K'.Ext := by
  obtain ⟨G, E, -, -, hE⟩ := exists_generic_prod (ℚ := levyCol δ) H (H.chkEmb.map_colP δ).symm
    (H.chkEmb.map_colR δ).symm K'
  obtain ⟨K, F, -, hF⟩ := ha.exists_ext G
  exact ⟨K, (chang_equiv_of_surjective F hF).symm.trans (chang_equiv_of_surjective E hE)⟩

end Larson2012
