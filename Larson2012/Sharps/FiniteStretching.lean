module

public import Larson2012.Sharps.MembershipSentences
public import Larson2012.Basic.SetTheory.FiniteSequences

/-!
# Stretching remarkable indiscernibles by a well-founded limit (Section 7)

Let `A` be the set of the reals of `L(A)`, and let `B` be the theory of an infinite set of
remarkable indiscernibles for a model `L_γ(A)` of ZF. If the relation `∈` between the terms of
`Γ(B, α)` that the sentences in `B` give (`SntMem`) is well-founded, for a limit ordinal `α`, then
there is a set of remarkable indiscernibles of order type `α` with the theory `B` for a model
`L_β(A)` of ZF (`IsRem.exists_stretch`).

The models `Γ(B, n)` for finite `n` exist, because they are collapses of hulls in `L_γ(A)`. The
model for `α` is their direct limit along the finite subsets of `α`. Every point of the limit is the
value of a term with constants from a finite subset of `α`, so the limit is well-founded by the
hypothesis (`wf_fins`). Remarkability is a statement about finitely many indiscernibles and is
inherited from `L_γ(A)` (`IsRem.of_theory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V]
  {A B D E I J N c d e e' f i b p s x y α β γ δ σ ι : V}

/-! ### Finitely many indiscernibles -/

/-- The order type of a finite set of ordinals is a natural number. -/
theorem ot_mem_omega_of_mem_fins (hS : ∀ a, a ∈ E → IsOrd a) (hE : E ∈ fins I) :
    ot E ∈ (omega : V) := (isCard_omega.mem_iff (isOrd_ot hS)).2 fun h =>
  not_omega_leC_of_mem_fins hE (h.trans (ot_leC hS))

/-- A finite set of ordinals is mapped into an infinite set of ordinals by an order preserving
relation. -/
theorem exists_presMem (hI : ∀ a, a ∈ I → IsOrd a) (hJ : ∀ a, a ∈ J → IsOrd a)
    (hJω : omega ⊆ ot J) (hE : E ∈ fins I) : ∃ σ, σ ⊆ prod I J ∧ PresMem σ ∧
      ∀ ι, ι ∈ E → ∃ j, j ∈ J ∧ opair ι j ∈ σ := by
  have hEI := fins_subset hE
  have hEO : ∀ a, a ∈ E → IsOrd a := fun a ha => hI a (hEI a ha)
  have hE1 := ot_mem_omega_of_mem_fins hEO hE
  obtain ⟨σ, hσ, h1⟩ : ∃ σ, σ ⊆ prod I J ∧ ∀ x y, opair x y ∈ σ ↔
      (x ∈ I ∧ y ∈ J) ∧ x ∈ E ∧ col J y = col E x :=
    ⟨sep (prod I J) fun w => pfst w ∈ E ∧ col J (psnd w) = col E (pfst w),
      fun w hw => ((mem_sep (by prove_def)).1 hw).1, fun x y => by
        rw [mem_sep (by prove_def), pfst_opair, psnd_opair, opair_mem_prod]⟩
  refine ⟨σ, hσ, fun x x' y y' hx hy => ?_, fun ι hι => ?_⟩
  · obtain ⟨⟨-, h2⟩, h3, h4⟩ := (h1 _ _).1 hx
    obtain ⟨-, -, h6⟩ := (h1 _ _).1 hy
    rw [← col_mem_col_iff_ot hEO h3, ← h4, ← h6, col_mem_col_iff_ot hJ h2]
  · obtain ⟨j, hj, h2⟩ := mem_ot.1 (hJω _ (isOrd_omega.1 _ hE1 _ (col_mem_ot hι)))
    exact ⟨j, hj, (h1 _ _).2 ⟨⟨hEI _ hι, hj⟩, hι, h2.symm⟩⟩

/-- The set of the values of a finite sequence is finite. -/
theorem IsIncr.repl_mem_fins (hN : N ∈ (omega : V)) (he : IsIncr e N I) :
    repl N (app e) ∈ fins I :=
  SetModel.repl_mem_fins (self_mem_fins hN) fun _ hi => he.1.app_mem hi

namespace IsRem

variable (h : IsRem A γ J) (hγ : IsOrd γ) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
  (hJ : omega ⊆ ot J)

include h hγ hA hJ in
/-- **Remarkable indiscernibles from their theory.** Let the theory of the increasing sequences from
`I` in `L_β(A)` be the theory of the remarkable indiscernibles `J` for `L_γ(A)`. If every element of
`L_β(A)` is definable from elements of `A` and `I`, and if the order type of `I` is a limit ordinal,
then `I` is an unbounded set of remarkable indiscernibles for `L_β(A)`. -/
theorem of_theory (hZ : IsZFs (Lv A γ)) (hβ : IsOrd β) (hI : I ⊆ β) (hl : IsLim (ot I))
    (hth : ∀ N e c p, N ∈ (omega : V) → IsIncr e N I → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      (opair c p ∈ emTh A γ J ↔ interp e p ∈ Sat (Lv A β) c))
    (hdef : ∀ x, x ∈ Lv A β → ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ I) ∧
      DefBy (Lv A β) d s x) : IsRem A β I := by
  have hIO : ∀ a, a ∈ I → IsOrd a := fun a ha => hβ.mem (hI a ha)
  have hJO := h.isOrd_mem hγ
  have hL := isTrans_Lv A β
  have hL' := isTrans_Lv A γ
  have hAL : ∀ δ, A ⊆ Lv A δ := fun δ => isTrans_Lv A δ _ (self_mem_Lv A δ)
  -- the elementary correspondence for a finite set of indiscernibles
  have key : ∀ E, E ∈ fins I → ∃ σ, Cor (Lv A β) (Lv A γ) (idR A ∪ σ) ∧ PresMem σ ∧
      (∀ ι, ι ∈ E → ∃ j, j ∈ J ∧ opair ι j ∈ σ) := fun E hE => by
    obtain ⟨σ, h1, h2, h3⟩ := exists_presMem hIO hJO hJ hE
    refine ⟨σ, ⟨fun w hw => ?_, fun c hc q hq => ?_⟩, h2, h3⟩
    · rcases mem_union.1 hw with hw | hw
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (idR_subset _ hw)
        exact opair_mem_prod.2 ⟨hAL _ _ ha, hAL _ _ hb⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1 _ hw)
        exact opair_mem_prod.2 ⟨ord_subset_Lv A hβ _ (hI _ ha),
          ord_subset_Lv A hγ _ (h.subset _ hb)⟩
    · obtain ⟨N, e, e', p, hN, he, he', hp, h4, h5⟩ := exists_interp_pair hA hIO hJO h1 h2 hq
      rw [← h4, ← h5, ← hth N e c p hN he hc hp, h.mem_emTh_iff hA hN he' hc hp]
  -- the image of an increasing sequence and of an element that is defined from it
  have himg : ∀ {σ N e : V}, Cor (Lv A β) (Lv A γ) (idR A ∪ σ) → PresMem σ → N ∈ (omega : V) →
      IsIncr e N I → (∀ i, i ∈ N → ∃ j, j ∈ J ∧ opair (app e i) j ∈ σ) →
      ∃ f, IsIncr f N J ∧ (∀ i, i ∈ N → opair (app e i) (app f i) ∈ σ) ∧
        ∀ c p x, c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) → DefBy (Lv A β) c (interp e p) x →
          ∃ y, DefBy (Lv A γ) c (interp f p) y ∧
            opair x y ∈ corCl (Lv A β) (Lv A γ) (idR A ∪ σ) := by
    intro σ N e hC hm hN he h1
    obtain ⟨f, hf, h2⟩ := exists_fn_of_mem_omega (R := fun i j => j ∈ J ∧ opair (app e i) j ∈ σ)
      hN h1
    refine ⟨f, ⟨hf.isFunc fun i hi => (h2 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h2 i hi).2,
      fun c p x hc hp hx => ?_⟩
    · have hi := (isOrd_of_mem_omega hN).1 _ hj _ hij
      exact (hm _ _ _ _ (h2 i hi).2 (h2 j hj).2).1 (he.2 i j hj hij)
    · obtain ⟨q, hq, h3, h4⟩ := exists_interp_eq (ρ := idR A ∪ σ) (e := e) (e' := f) hA
        (fun w hw => mem_union.2 (.inl hw)) hN (fun i hi => mem_union.2 (.inr (h2 i hi).2)) hp
      obtain ⟨y, h5, h6⟩ := hC.exists_image hc hq (h3 ▸ hx)
      exact ⟨y, h4 ▸ h5, h6⟩
  refine ⟨hI, fun ξ hξ => ?_, fun N e e' c p hN he he' hc hp => ?_,
    fun N m e e' c p x x' hN hmN he he' hee hc hp hx hx' hxm => ?_⟩
  · -- unbounded
    obtain ⟨c, s, hc, hs, h1⟩ := hdef ξ (ord_subset_Lv A hβ _ hξ)
    obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA hIO hs
    obtain ⟨ι, hι, h2⟩ := he.exists_above hIO hl hN
    have hF := insert_mem_fins (he.repl_mem_fins hN) hι
    obtain ⟨σ, hC, hm, h3⟩ := key _ hF
    obtain ⟨j, hj, h4⟩ := h3 ι (mem_union.2 (.inr (by simp)))
    obtain ⟨f, hf, h5, h6⟩ := himg hC hm hN he fun i hi =>
      h3 _ (mem_union.2 (.inl ((mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩)))
    obtain ⟨y, h7, h8⟩ := h6 c p ξ hc hp h1
    refine ⟨ι, hι, (hC.corCl.mem_iff h8 (hC.subset_corCl _ (mem_union.2 (.inr h4)))).2 ?_⟩
    have hy : y ∈ dhull (Lv A γ) (A ∪ (J ∩ j)) := mem_dhull.2 ⟨c, _, hc, interp_mem hA hN
      (hf.1.isFn.isFunc fun i hi => mem_inter.2 ⟨hf.1.app_mem hi,
        (hm _ _ _ _ (h5 i hi) h4).1 (h2 i hi)⟩) hp, h7⟩
    have hyO : IsOrd y := (hC.corCl.isOrd_iff hL hL' h8).1 (hβ.mem hξ)
    have hjO := hJO j hj
    obtain ⟨j', hj', h9⟩ := h.unbounded _ (hγ.union_mem (hZ.mem_of_isOrd hγ hyO h7.1)
      (h.subset _ hj))
    have hjO' := hJO j' hj'
    exact (h.mem_iff_of_mem_dhull hγ hA hy hj hj' (hjO.mem_of_subset_of_mem hjO'
      (fun z hz => mem_union.2 (.inr hz)) h9)).1 (hyO.mem_of_subset_of_mem hjO'
        (fun z hz => mem_union.2 (.inl hz)) h9)
  · rw [← hth N e c p hN he hc hp, hth N e' c p hN he' hc hp]
  · -- remarkable
    have hNO := isOrd_of_mem_omega hN
    obtain ⟨σ, hC, hm, h3⟩ := key _ (union_mem_fins (he.repl_mem_fins hN) (he'.repl_mem_fins hN))
    obtain ⟨f, hf, h5, h6⟩ := himg hC hm hN he fun i hi =>
      h3 _ (mem_union.2 (.inl ((mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩)))
    obtain ⟨f', hf', h5', h6'⟩ := himg hC hm hN he' fun i hi =>
      h3 _ (mem_union.2 (.inr ((mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩)))
    obtain ⟨y, h7, h8⟩ := h6 c p x hc hp hx
    obtain ⟨y', h7', h8'⟩ := h6' c p x' hc hp hx'
    refine (hC.corCl.eq_iff h8 h8').2 (h.remarkable N m f f' c p y y' hN hmN hf hf'
      (fun i hi => ?_) hc hp h7 h7' ((hC.corCl.mem_iff h8
        (hC.subset_corCl _ (mem_union.2 (.inr (h5 m hmN))))).1 hxm))
    have hiN := hNO.1 _ hmN _ hi
    exact hC.right_unique (mem_union.2 (.inr (h5 i hiN)))
      (mem_union.2 (.inr (hee i hi ▸ h5' i hiN)))

end IsRem

/-! ### The limit of the models for the finite sets of indices -/

theorem isDirCover_fins (α : V) : IsDirCover (fins α) α :=
  ⟨fun _ => fins_subset, empty_mem_fins α, fun _ _ => union_mem_fins,
    fun ξ hξ => ⟨_, singleton_mem_fins hξ, by simp⟩⟩

/-- Two assignments that are related by `ρ` have related values. -/
theorem exists_assign_pair {ρ τ X : V} (h : ∀ x, x ∈ X → opair (app σ x) (app τ x) ∈ ρ)
    (hs : s ∈ FinSeq X) : ∃ q, q ∈ FinSeq ρ ∧ fsq q = assign σ s ∧ snq q = assign τ s := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s) fun i => opair (app σ (app s i)) (app τ (app s i)) :=
    ⟨_, rfl⟩
  have h2 : IsFn q (dom s) := hq ▸ isFn_lam _
  have h3 : ∀ i, i ∈ dom s → app q i = opair (app σ (app s i)) (app τ (app s i)) :=
    fun i hi => hq ▸ app_lam hi
  have h4 := h2.dom_eq
  refine ⟨q, mem_FinSeq_of_isFunc hd (h2.isFunc fun i hi => h3 i hi ▸ h _ (hf.app_mem hi)),
    (h4 ▸ isFn_fsq q).ext (isFn_assign σ s) fun i hi => ?_,
    (h4 ▸ isFn_snq q).ext (isFn_assign τ s) fun i hi => ?_⟩
  · rw [app_fsq_of_mem (h4.symm ▸ hi), h3 i hi, pfst_opair, app_assign hi]
  · rw [app_snq_of_mem (h4.symm ▸ hi), h3 i hi, psnd_opair, app_assign hi]

/-- Every element of the model is the value of a term with constants from `A ∪ D`. -/
theorem IsFrame.exists_term {φ : V} (h : IsFrame A B D β I φ) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hAD : ∀ a, a ∈ A → a ∉ D) (hx : x ∈ Lv A β) : ∃ c s, c ∈ Vs (omega : V) ∧
      s ∈ FinSeq (A ∪ D) ∧ DefBy (Lv A β) c (assign (frameVal A D φ) s) x := by
  obtain ⟨d, s, hd, hs, h1⟩ := h.1.exists_defBy hA hx
  have hsd := mem_FinSeq_dom hs
  obtain ⟨r, hr, h2⟩ := exists_fn_of_mem_omega (R := fun i y => y ∈ A ∪ D ∧
    app (frameVal A D φ) y = app s i) hsd.1 fun i hi => by
      rcases mem_union.1 (hsd.2.app_mem hi) with h3 | h3
      · exact ⟨_, mem_union.2 (.inl h3), app_frameVal_real h3⟩
      · obtain ⟨ξ, hξ, h4⟩ := h.2.2.2 _ h3
        exact ⟨ξ, mem_union.2 (.inr hξ), (app_frameVal_ord hAD hξ).trans h4⟩
  refine ⟨d, r, hd, mem_FinSeq_of_isFunc hsd.1 (hr.isFunc fun i hi => (h2 i hi).1), ?_⟩
  have hd' := hr.dom_eq
  rwa [show assign (frameVal A D φ) r = s from (hd' ▸ isFn_assign _ r).ext hsd.2.isFn
    fun i hi => by rw [app_assign (hd'.symm ▸ hi)]; exact (h2 i hi).2]

/-- **The direct limit of the models for the finite sets of indices is well-founded** if the
relation `∈` between the terms of `Γ(B, α)` is well-founded. -/
theorem wf_fins {b i f : V} (hA : IsBase A) (hα : IsOrd α) (hAα : ∀ a, a ∈ A → a ∉ α)
    (hF : ∀ D, D ∈ fins α → IsFrame A B D (app b D) (app i D) (app f D))
    (hwf : ∀ T, T ⊆ sharpTerms A α → (∃ t, t ∈ T) →
      ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ SntMem A B α t' t) :
    ElemSys.WF (fins α) (fun D => Lv A (app b D)) (embJ A b f) := by
  intro S hS ⟨z₀, hz₀⟩
  have hAD : ∀ {D}, D ∈ fins α → ∀ a, a ∈ A → a ∉ D := fun hD a ha h' =>
    hAα a ha (fins_subset hD a h')
  -- the terms for the points in `S`
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, t ∈ T ↔ t ∈ sharpTerms A α ∧ ∃ z, z ∈ S ∧
      psnd t ∈ FinSeq (A ∪ pfst z) ∧ DefBy (Lv A (app b (pfst z))) (pfst t)
        (assign (frameVal A (pfst z) (app f (pfst z))) (psnd t)) (psnd z) :=
    ⟨sep (sharpTerms A α) fun t => ∃ z, z ∈ S ∧ psnd t ∈ FinSeq (A ∪ pfst z) ∧
      DefBy (Lv A (app b (pfst z))) (pfst t)
        (assign (frameVal A (pfst z) (app f (pfst z))) (psnd t)) (psnd z),
      fun t => mem_sep (by prove_def)⟩
  have hmono : ∀ {D E s : V}, D ⊆ E → s ∈ FinSeq (A ∪ D) → s ∈ FinSeq (A ∪ E) := fun hDE hs =>
    FinSeq_mono (fun z hz => mem_union.2 ((mem_union.1 hz).imp id (hDE z))) _ hs
  have h1 : ∀ z, z ∈ S → ∃ t, t ∈ T ∧ psnd t ∈ FinSeq (A ∪ pfst z) ∧
      DefBy (Lv A (app b (pfst z))) (pfst t)
        (assign (frameVal A (pfst z) (app f (pfst z))) (psnd t)) (psnd z) := fun z hz => by
    obtain ⟨hD, hx, -⟩ := hS z hz
    obtain ⟨c, s, hc, hs, h2⟩ := (hF _ hD).exists_term hA.notMem (hAD hD) hx
    refine ⟨opair c s, (hT _).2 ⟨opair_mem_prod.2 ⟨hc, hmono (fins_subset hD) hs⟩, z, hz, ?_⟩, ?_⟩
    all_goals rw [pfst_opair, psnd_opair]; exact ⟨hs, h2⟩
  obtain ⟨t₀, ht₀, -⟩ := h1 z₀ hz₀
  obtain ⟨t, ht, hmin⟩ := hwf T (fun t ht => ((hT t).1 ht).1) ⟨t₀, ht₀⟩
  obtain ⟨htα, z, hz, hsz, hdz⟩ := (hT t).1 ht
  refine ⟨z, hz, fun w hw ⟨E, x, y, hE, hwE, hzE, hx, hy, hxy⟩ => ?_⟩
  obtain ⟨t', ht', hsw, hdw⟩ := h1 w hw
  obtain ⟨c, s, hc, -, rfl⟩ := mem_prod.1 htα
  obtain ⟨c', s', hc', -, rfl⟩ := mem_prod.1 ((hT t').1 ht').1
  rw [pfst_opair, psnd_opair] at hdz hdw
  rw [psnd_opair] at hsz hsw
  -- the values in the model for `E`
  have key : ∀ {D c s x x'}, D ∈ fins α → D ⊆ E → c ∈ Vs (omega : V) → s ∈ FinSeq (A ∪ D) →
      DefBy (Lv A (app b D)) c (assign (frameVal A D (app f D)) s) x →
      opair x x' ∈ embJ A b f D E →
        DefBy (Lv A (app b E)) c (assign (frameVal A E (app f E)) s) x' := by
    intro D c s x x' hD hDE hc hs h2 h3
    have hC := ((hF D hD).cor (hF E hE) hA.notMem (fun _ h => (mem_inter.1 h).1 : D ∩ E ⊆ D)
      fun _ h => (mem_inter.1 h).2)
    obtain ⟨q, hq, h4, h5⟩ := exists_assign_pair (σ := frameVal A D (app f D))
      (τ := frameVal A E (app f E)) (ρ := embJ A b f D E) (fun x hx => hC.subset_corCl _ (by
        rcases mem_union.1 hx with hx | hx
        · rw [app_frameVal_real hx, app_frameVal_real hx]; exact idR_mem_baseR hx
        · rw [app_frameVal_ord (hAD hD) hx, app_frameVal_ord (hAD hE) (hDE x hx)]
          exact opair_mem_baseR (mem_inter.2 ⟨hx, hDE x hx⟩))) hs
    exact h5 ▸ hC.corCl.defBy_snd hc hq (h4 ▸ h2) h3
  refine hmin _ ht' ((hF E hE).sntMem (hAD hE) hA.notMem
    (fun a ha => hα.mem (fins_subset hE a ha)) (fins_subset hE) hc' (hmono hwE hsw) hc
      (hmono hzE hsz) hxy (key (hS w hw).1 hwE hc' hsw hdw hx) (key (hS z hz).1 hzE hc hsz hdz hy))

/-- **Stretching along a limit ordinal.** Let `B` be the theory of an infinite set of remarkable
indiscernibles for a model `L_γ(A)` of ZF. If the relation `∈` between the terms of `Γ(B, α)` is
well-founded, for a limit ordinal `α`, then `B` is the theory of a set of remarkable indiscernibles
of order type `α` for a model `L_β(A)` of ZF. -/
theorem IsRem.exists_stretch (h : IsRem A γ J) (hγ : IsOrd γ) (hA : IsBase A)
    (hZ : IsZFs (Lv A γ)) (hJ : omega ⊆ ot J) (hα : IsLim α) (hAα : ∀ a, a ∈ A → a ∉ α)
    (hwf : ∀ T, T ⊆ sharpTerms A α → (∃ t, t ∈ T) →
      ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ SntMem A (emTh A γ J) α t' t) :
    ∃ β I, IsOrd β ∧ IsZFs (Lv A β) ∧ IsRem A β I ∧ emTh A β I = emTh A γ J ∧ ot I = α := by
  have hP := isDirCover_fins α
  obtain ⟨b, i, f, N, k, hN⟩ := exists_isLimM (B := emTh A γ J) hA hα.1 hP (fun D hD => by
    have hO := hP.isOrd hα.1 hD
    obtain ⟨X, hXJ, hX⟩ := exists_subset_ot (h.isOrd_mem hγ) (isOrd_ot hO)
      (Subset.trans (mem_omega_subset (ot_mem_omega_of_mem_fins hO hD)) hJ)
    exact hX ▸ h.exists_isEM hγ hA hZ hXJ) fun b i f hF => wf_fins hA hα.1 hAα hF hwf
  obtain ⟨φ, h1, h2⟩ := hN.exists_enum
  obtain ⟨β, I, hβ, rfl, hZβ, hIβ, hot, hI, hdef⟩ := hN.exists_level h2 h1
  have hth : ∀ N e c p, N ∈ (omega : V) → IsIncr e N I → c ∈ Vs (omega : V) →
      p ∈ FinSeq (A ∪ N) → (opair c p ∈ emTh A γ J ↔ interp e p ∈ Sat (Lv A β) c) :=
    fun N e c p hN' he hc hp => hN.theory h2 (fun ι hι => (hI ι).1 hι) hN' he hc hp
  have hR := h.of_theory hγ hA.notMem hJ hZ hβ hIβ (hot ▸ hα) hth hdef
  refine ⟨β, I, hβ, hZβ, hR, ?_, hot⟩
  suffices ∀ c p, c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ omega) →
      (opair c p ∈ emTh A β I ↔ opair c p ∈ emTh A γ J) by
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (emTh_subset A β I z hz)
      exact (this c p hc hp).1 hz
    · obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (emTh_subset A γ J z hz)
      exact (this c p hc hp).2 hz
  intro c p hc hp
  obtain ⟨M, hM, hp'⟩ := exists_mem_FinSeq_union hp
  obtain ⟨e, he, -⟩ := exists_isIncr (hR.isOrd_mem hβ) (isOrd_of_mem_omega hM)
    (hot ▸ hα.1.1 _ (omega_induction (P := fun n => n ∈ α) (by prove_def) (empty_mem_lim hα)
      (fun _ _ => hα.2.2 _) hM))
  rw [hR.mem_emTh_iff hA.notMem hM he hc hp', hth M e c p hM he hc hp']

end Larson2012
