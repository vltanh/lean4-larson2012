module

public import Larson2012.ChangModel.Absoluteness
public import Larson2012.Sharps.IntermediateSharps

/-!
# `ℝ^#` in the Chang model of small extensions

The theorem that `ℝ^#` is a definable element of the Chang model (`sec7_chang`) turns the sentences
of `ℝ^#` into statements about the Chang model with a sentence as a parameter
(`relP_chang_sharp_iff`). The sentences of the language of `ℝ^#` are fixed by the generic embedding
of Theorem 6.2, so that Theorem 6.2 and Remark 6.4 hold for statements with such parameters
(`relP_chang_sentence_iff_levyCol`, `relP_chang_sentence_iff_of_mem_Vs`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZFC V] {δ z : V}
  {Φ : ∀ M : ZModel.{u}, (Fin 1 → M) → Prop}

/-- The sentence `z` belongs to `ℝ^#` if and only if this is true in the Chang model. -/
theorem relP_chang_sharp_iff {B : V} (hB : IsSharp (Rl V) B) :
    relP (InChang (V := V)) (fun M (c : Fin 1 → M) => ∃ B, IsSharp (Rl M) B ∧ c 0 ∈ B) ![z] ↔
      z ∈ B := by
  obtain ⟨R₀, B₀, h1, rfl, rfl, h2, h3⟩ := hB.exists_chang
  constructor
  · rintro ⟨h4, B₁, h5, h6⟩
    rw [h3 B₁ h5] at h6
    exact (changEmb V).mem_iff.2 h6
  · intro h4
    obtain ⟨z₀, h5, h6⟩ := (changEmb V).mem_map.1 h4
    refine (SetModel.relP_iff ![z₀] fun i => ?_).2 ⟨B₀, h2, h5⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h6

/-- Isomorphic models have the same truths about an element in their Chang models. -/
theorem relP_chang_singleton_iff {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B]
    (hΦ : UP Φ) {E : EndEmb A B} (hE : Function.Surjective E) {a : A} {b : B} (hab : E a = b) :
    relP (InChang (V := A)) Φ ![a] ↔ relP (InChang (V := B)) Φ ![b] := by
  rw [relP_chang_iff_of_surjective hΦ E hE, ← hab]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

variable [Countable V]

/-- **Theorem 6.2 with a sentence as a parameter.** The elementary embedding of the Chang model of
`V` in the Chang model of an extension by `Col(ω, <δ)` fixes the sentences of the language of
`ℝ^#`. -/
theorem relP_chang_sentence_iff_levyCol (hΦ : UP Φ) (hδ : IsWoodinLim δ)
    (hz : z ∈ sentences (Rl V)) : relP (InChang (V := V)) Φ ![z] ↔
      ∀ K : Generic (levyCol δ), relP (InChang (V := K.Ext)) Φ ![K.chkEmb z] := by
  have hs : Suits (some omega) δ :=
    suits_some_of_isInacc hδ.1.1 isCard_omega (Subset.refl _) hδ.1.1.2.1
  obtain ⟨G⟩ := (towF (some omega) δ hs).nonempty_generic
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨π, hπ, -, h1⟩ := exists_sameSeq_tower hδ.1 G
  have h2 : hπ.emb (jElem G z) = G.chkEmb z :=
    map_sentence_eq (i := G.chkEmb) (fun _ => emb_jElem_of_mem_Vs_omega hπ) hz
  have h3 := UP.map_iff (P := fun M c => relP (InChang (V := M)) Φ c)
    (UP.relP_Chang hΦ fun i => .var i) (jElem G) ![z]
  have h4 := h1.relP_iff hΦ (c := fun i => jElem G (![z] i)) (c' := fun i => G.chkEmb (![z] i))
    fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact h2
  refine h3.symm.trans (h4.trans (((collapseLike_tower hδ.1 hδ.2 G).relP_iff hΦ ![z]).trans ?_))
  refine forall_congr' fun K => iff_of_eq (congrArg _ (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

omit [Countable V] in
/-- A Woodin limit of Woodin cardinals remains one in the extensions by partial orders of `V_δ`. -/
theorem IsWoodinLim.chk (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ)
    (hR : ℙ.R ∈ Vs δ) (H : Generic ℙ) : IsWoodinLim (H.chkEmb δ) :=
  ⟨isWoodin_chk H hδ.1 hP hR, (IsLimWoodin.chk ⟨hδ.1.1.isLim, hδ.2⟩ H hP hR).woodin⟩

/-- **Remark 6.4 with a sentence as a parameter**, for a forcing notion of `V_δ`. -/
theorem relP_chang_sentence_iff_of_mem_Vs (hΦ : UP Φ) (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (H : Generic ℙ) (hz : z ∈ sentences (Rl V)) :
    relP (InChang (V := V)) Φ ![z] ↔ relP (InChang (V := H.Ext)) Φ ![H.chkEmb z] := by
  have : Countable H.Ext := inferInstanceAs (Countable (Quotient _))
  have ha := remark6_4_absorption hδ.1.1.1.isCard (hδ.1.1.sizeLt_of_mem hP)
  -- each extension of `V[H]` by the Levy collapse is one of `V`
  have h1 : ∀ K' : Generic (levyCol (H.chkEmb δ)), ∃ K : Generic (levyCol δ),
      (relP (InChang (V := K.Ext)) Φ ![K.chkEmb z] ↔
        relP (InChang (V := K'.Ext)) Φ ![K'.chkEmb (H.chkEmb z)]) := fun K' => by
    obtain ⟨G, E, -, hE', hE⟩ := exists_generic_prod (ℚ := levyCol δ) H
      (H.chkEmb.map_colP δ).symm (H.chkEmb.map_colR δ).symm K'
    obtain ⟨K, F, hF', hF⟩ := ha.exists_ext G
    exact ⟨K, (relP_chang_singleton_iff hΦ hF (hF' z)).symm.trans
      (relP_chang_singleton_iff hΦ hE (hE' z))⟩
  -- the truths do not depend on the generic filter
  have h2 : ∀ K : Generic (levyCol δ), relP (InChang (V := K.Ext)) Φ ![K.chkEmb z] ↔
      relP (InChang (V := V)) Φ ![z] := fun K => by
    have : Countable K.Ext := inferInstanceAs (Countable (Quotient _))
    refine Iff.trans ?_ (((K.collapseLike hδ.1.1).relP_iff hΦ ![z]).trans ?_)
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · rw [relP_chang_sentence_iff_levyCol hΦ hδ hz]
      refine forall_congr' fun K => iff_of_eq (congrArg _ (funext fun i => ?_))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  have hz' : H.chkEmb z ∈ sentences (Rl H.Ext) :=
    sentences_mono (H.chkEmb.forall_mem.2 fun r hr => H.chkEmb.mem_Rl_iff.2 hr) _
      (by rw [← H.chkEmb.map_sentences]; exact H.chkEmb.mem_iff.2 hz)
  rw [relP_chang_sentence_iff_levyCol hΦ (hδ.chk hP hR H) hz']
  constructor
  · intro h3 K'
    obtain ⟨K, hK⟩ := h1 K'
    exact hK.1 ((h2 K).2 h3)
  · intro h3
    obtain ⟨K', -⟩ := exists_generic (levyCol (H.chkEmb δ)) (empty_mem_colP _)
    obtain ⟨K, hK⟩ := h1 K'
    exact (h2 K).1 (hK.2 (h3 K'))

end Larson2012
