module

public import Larson2012.ChangModel.Comparison
public import Larson2012.ChangModel.ProductForcing
public import SetModel.StationaryTower.MeasureTransfer
public import SetModel.StationaryTower.SymmetricExtension

/-!
# The theory of the Chang model and small forcing (Remark 6.4)

* `relP_chang_iff_levyCol`: Theorem 6.2 for the truths of the Chang model. If `δ` is a limit of
  cardinals with the strong embeddings of a Woodin cardinal and has these embeddings itself, then
  the Chang model has the same truths as that of each extension by `Col(ω, <δ)`. Strong embeddings
  lift to extensions by forcing notions of `V_δ`, so that the hypotheses hold in these extensions.
* `relP_chang_iff_of_mem_Vs`: Remark 6.4 for the truths of the Chang model.
* `relP_chang_iff_of_surjective`: isomorphic models have the same truths in their Chang models.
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

end Theory

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}
  {Φ : ∀ M : ZModel.{u}, (Fin 0 → M) → Prop}

/-- **The truths of the Chang model in the extension by the Levy collapse.** The proof is that of
Theorem 6.2, with the tower of the stationary sets of countable sets: the generic embedding is
elementary, and its transitive model, the extension by the tower and an extension by `Col(ω, <δ)`
have the same Chang model. -/
theorem relP_chang_iff_levyCol (hΦ : UP Φ) (hδ : HasStrongEmb δ)
    (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) :
    relP (InChang (V := V)) Φ ![] ↔
      ∀ K : Generic (levyCol δ), relP (InChang (V := K.Ext)) Φ ![] := by
  have hl := hδ.1.1.1
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ
  have h1 : SameSeq hπ.emb (EndEmb.id J.Ext) := ⟨fun a ha => hπ.exists_eq_of_isOrd a ha,
    fun a _ => ⟨a, rfl⟩, fun _ s _ _ => ⟨_, rfl⟩, fun β s hβ hs =>
      hπ.exists_eq_of_isFn hl hδ hs.isFn fun n hn =>
        hπ.exists_eq_of_isOrd _ (hβ.mem (hs.app_mem hn))⟩
  have h2 : CollapseLike J.chkEmb δ := ⟨hδ.1, J.caught hδ hsup, J.isOmega1_chk hδ, fun a ha =>
    let ⟨b, hb⟩ := J.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩⟩
  have h3 := up_j_iff (P := fun M c => relP (InChang (V := M)) Φ c)
    (UP.relP_Chang hΦ fun i => .var i) (J.uf (.countable hl)) ![]
  have h4 : relP (InChang (V := (J.uf (.countable hl)).Ult)) Φ ![] ↔
      relP (InChang (V := J.Ext)) Φ ![] := h1.relP_iff hΦ fun i => i.elim0
  have h5 := h2.relP_iff hΦ ![]
  have key : ∀ {A : Type u} [L.Structure A] [IsZF A] (c : Fin 0 → A),
      relP (InChang (V := A)) Φ c = relP (InChang (V := A)) Φ ![] := fun c =>
    congrArg _ (Subsingleton.elim _ _)
  simp only [key] at h3 h5
  exact h3.symm.trans (h4.trans h5)

/-- **Remark 6.4** in terms of truths and strong embeddings, for a forcing notion of `V_δ`. The
extension `V[H][K]` by `ℙ` and `Col(ω, <δ)` is an extension by `Col(ω, <δ)`, by the absorption of
`ℙ` in the Levy collapse. -/
theorem relP_chang_iff_of_mem_Vs (hΦ : UP Φ) (hδ : HasStrongEmb δ)
    (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) {ℙ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (ha : ForcEquiv (prodF ℙ (levyCol δ)) (levyCol δ))
    (H : Generic ℙ) :
    relP (InChang (V := V)) Φ ![] ↔ relP (InChang (V := H.Ext)) Φ ![] := by
  have hl := hδ.1.1.1
  have key : ∀ {A : Type u} [L.Structure A] [IsZF A] (c : Fin 0 → A),
      relP (InChang (V := A)) Φ c = relP (InChang (V := A)) Φ ![] := fun c =>
    congrArg _ (Subsingleton.elim _ _)
  have h1 := H.hasStrongEmb_chk hδ hP hR
  have h2 : ∀ ρ, ρ ∈ H.chkEmb δ → ∃ η, η ∈ H.chkEmb δ ∧ ρ ∈ η ∧ HasStrongEmb η := fun ρ hρ => by
    obtain ⟨ρ, hρ', rfl⟩ := H.chkEmb.mem_map.1 hρ
    obtain ⟨η, hη, h3, h4⟩ := hsup (ρ ∪ (rk ℙ.P ∪ rk ℙ.R)) (hl.1.union_mem hρ'
      (hl.1.union_mem ((mem_Vs hl.1).1 hP) ((mem_Vs hl.1).1 hR)))
    have hηO := hl.1.mem hη
    have h5 : ∀ {x}, IsOrd x → x ⊆ ρ ∪ (rk ℙ.P ∪ rk ℙ.R) → x ∈ η := fun hx h =>
      hx.mem_of_subset_of_mem hηO h h3
    exact ⟨H.chkEmb η, H.chkEmb.mem_iff.2 hη, H.chkEmb.mem_iff.2 (h5 (hl.1.mem hρ')
      fun z hz => mem_union.2 (.inl hz)), H.hasStrongEmb_chk h4
      ((mem_Vs hηO).2 (h5 (isOrd_rk _) fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))))
      ((mem_Vs hηO).2 (h5 (isOrd_rk _) fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))))⟩
  -- each extension of `V[H]` by the Levy collapse is one of `V`
  have h3 : ∀ K' : Generic (levyCol (H.chkEmb δ)), ∃ K : Generic (levyCol δ),
      (relP (InChang (V := K.Ext)) Φ ![] ↔ relP (InChang (V := K'.Ext)) Φ ![]) := fun K' => by
    obtain ⟨G, E, -, -, hE⟩ := exists_generic_prod (ℚ := levyCol δ) H (H.chkEmb.map_colP δ).symm
      (H.chkEmb.map_colR δ).symm K'
    obtain ⟨K, F, -, hF⟩ := ha.exists_ext G
    refine ⟨K, ?_⟩
    have h4 := relP_chang_iff_of_surjective hΦ E hE ![]
    have h5 := relP_chang_iff_of_surjective hΦ F hF ![]
    simp only [key] at h4 h5
    exact h5.symm.trans h4
  -- the truths do not depend on the generic filter
  have h4 : ∀ K : Generic (levyCol δ), relP (InChang (V := K.Ext)) Φ ![] ↔
      relP (InChang (V := V)) Φ ![] := fun K => by
    have h5 := (K.collapseLike hδ.1).relP_iff hΦ ![]
    simp only [key] at h5
    exact h5.trans (relP_chang_iff_levyCol hΦ hδ hsup).symm
  rw [relP_chang_iff_levyCol hΦ h1 h2]
  constructor
  · intro h5 K'
    obtain ⟨K, hK⟩ := h3 K'
    exact hK.1 ((h4 K).2 h5)
  · intro h5
    obtain ⟨K', -⟩ := exists_generic (levyCol (H.chkEmb δ)) (empty_mem_colP _)
    obtain ⟨K, hK⟩ := h3 K'
    exact (h4 K).1 (hK.2 (h5 K'))

end Larson2012
