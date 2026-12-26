module

public import Larson2012.Basic.SetTheory.Bijections
public import SetModel.UniversallyBaire.HomogeneousTrees
public import SetModel.SetTheory.WoodinLimit

/-!
# Trees on ordinals

A tree on `ω × Y` can be replaced by a tree on `ω × α`, for an ordinal `α`, that has the same
projection in all outer models (`exists_ordinal_trees`): the tree `treePull S α π` consists of the
pairs `(s, t)` with `(s, π ∘ t) ∈ S`, for a function `π` from `α` onto `Y`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {S Y α π ρ j t n x y : V}

theorem isFunc_cmp (hj : IsFunc j Y α) (ht : IsFunc t n Y) : IsFunc (cmp j t) n α := by
  rw [cmp, ht.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hj.app_mem (ht.app_mem hi)

theorem app_cmp {i : V} (hi : i ∈ dom t) : app (cmp j t) i = app j (app t i) := app_lam hi

theorem cmp_rst_of_subset (ht : IsFunc t x Y) (hn : n ⊆ x) :
    cmp j (rst t n) = rst (cmp j t) n := by
  have h1 : IsFn (cmp j t) x := by rw [cmp, ht.dom_eq]; exact isFn_lam _
  refine IsFn.ext (x := n) ?_ (h1.rst hn) fun i hi => ?_
  · rw [cmp, (ht.rst hn).dom_eq]; exact isFn_lam _
  · rw [app_cmp (by rwa [(ht.rst hn).dom_eq]), ht.app_rst hn hi, h1.app_rst hn hi,
      app_cmp (by rw [ht.dom_eq]; exact hn i hi)]

/-- If `π ∘ ρ` is the identity on `Y`, then `π ∘ (ρ ∘ t) = t` for `t : n → Y`. -/
theorem cmp_cmp_of_section (hρ : ∀ y, y ∈ Y → app π (app ρ y) = y) (ht : IsFunc t n Y) :
    cmp π (cmp ρ t) = t := by
  have h1 : dom (cmp ρ t) = n := by rw [cmp, (isFn_lam _).dom_eq, ht.dom_eq]
  refine IsFn.ext (x := n) (by rw [cmp, h1]; exact isFn_lam _) ht.isFn fun i hi => ?_
  rw [app_cmp (by rwa [h1]), app_cmp (by rwa [ht.dom_eq]), hρ _ (ht.app_mem hi)]

/-- The tree of the pairs `(s, t)` of finite sequences, with `t` in `α`, such that
`(s, π ∘ t) ∈ S`. -/
noncomputable def treePull (S α π : V) : V :=
  sep (prod (FinSeq omega) (FinSeq α)) fun z => opair (pfst z) (cmp π (psnd z)) ∈ S

@[defn] protected theorem DT.treePull {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => treePull (f c) (g c) (h c) := by unfold SetModel.treePull; prove_def

theorem mem_treePull {s : V} : opair s t ∈ treePull S α π ↔
    (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq α) ∧ opair s (cmp π t) ∈ S := by
  rw [treePull, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem isTreeOn_treePull (hS : IsTreeOn S Y) : IsTreeOn (treePull S α π) α := by
  have key : ∀ s t, opair s t ∈ treePull S α π →
      ∃ n, n ∈ (omega : V) ∧ IsFunc s n omega ∧ IsFunc t n α := fun s t h => by
    obtain ⟨⟨-, ht⟩, h1⟩ := mem_treePull.1 h
    obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
    obtain ⟨n, hn, h2, h3⟩ := hS.exists_of_mem h1
    have h4 : k = n := by rw [← h3.dom_eq, cmp, (isFn_lam _).dom_eq, ht.dom_eq]
    exact ⟨n, hn, h2, h4 ▸ ht⟩
  refine ⟨fun z hz => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨n, hn, h1, h2⟩ := key s t hz
    exact ⟨n, hn, s, t, h1, h2, rfl⟩
  · obtain ⟨n, hn, h1, h2⟩ := key s t h
    have h3 := hS.2 _ _ m (mem_treePull.1 h).2 hm
    have h4 : ∀ l, l ∈ (omega : V) → l ⊆ n → opair (rst s l) (rst (cmp π t) l) ∈ S →
        opair (rst s l) (rst t l) ∈ treePull S α π := fun l hl hln h5 =>
      mem_treePull.2 ⟨⟨mem_FinSeq.2 ⟨l, hl, h1.rst hln⟩, mem_FinSeq.2 ⟨l, hl, h2.rst hln⟩⟩, by
        rwa [cmp_rst_of_subset h2 hln]⟩
    rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hn) with h5 | rfl | h5
    · exact h4 m hm ((isOrd_of_mem_omega hn).1 m h5) h3
    · exact h4 m hm (Subset.refl _) h3
    · have h6 : ∀ {f Z : V}, IsFunc f n Z → rst f m = f := fun {f Z} hf =>
        ext fun p => mem_rst_iff.trans (and_iff_left_of_imp fun hp => by
          obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 _ hp)
          exact ⟨a, (isOrd_of_mem_omega hm).1 n h5 a ha, b, rfl⟩)
      rw [h6 h1, h6 h2]; exact h

end ZF

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U) {S Y α π ρ : W}

/-- The tree `treePull S α π` has the projection of `S` in every outer model. -/
theorem proj_treePull (hπ : IsFunc π α Y) (hρ : IsFunc ρ Y α)
    (h : ∀ y, y ∈ Y → app π (app ρ y) = y) :
    proj (e (treePull S α π)) (e α) = proj (e S) (e Y) := by
  -- the initial segments of a real and of a sequence in `e Z` come from `W`
  have key : ∀ {Z : W} {x y : U}, IsFunc x omega omega → IsFunc y omega (e Z) →
      ∀ m, m ∈ (omega : U) → ∃ s t, s ∈ FinSeq omega ∧ t ∈ FinSeq Z ∧ rst x m = e s ∧
        rst y m = e t := fun {Z x y} hx hy m hm => by
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨s, hs, h1⟩ := e.exists_fin_func hm'
      (by rw [e.map_omega]; exact hx.rst (mem_omega_subset hm))
    obtain ⟨t, ht, h2⟩ := e.exists_fin_func hm' (hy.rst (mem_omega_subset hm))
    exact ⟨s, t, mem_FinSeq.2 ⟨m, hm', hs⟩, mem_FinSeq.2 ⟨m, hm', ht⟩, h1, h2⟩
  refine ext fun x => ?_
  rw [mem_proj, mem_proj]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, hb⟩ => ?_, fun ⟨y, hy, hb⟩ => ?_⟩
  · refine ⟨cmp (e π) y, isFunc_cmp (e.isFunc_iff.2 hπ) hy, fun m hm => ?_⟩
    have h1 := hb m hm
    rw [← cmp_rst_of_subset hy (mem_omega_subset hm)]
    obtain ⟨s, t, hs, ht, h2, h3⟩ := key hx hy m hm
    rw [h2, h3, ← e.map_opair, e.mem_iff] at h1
    rw [h2, h3, ← e.map_cmp, ← e.map_opair, e.mem_iff]
    exact (mem_treePull.1 h1).2
  · refine ⟨cmp (e ρ) y, isFunc_cmp (e.isFunc_iff.2 hρ) hy, fun m hm => ?_⟩
    have h1 := hb m hm
    rw [← cmp_rst_of_subset hy (mem_omega_subset hm)]
    obtain ⟨s, t, hs, ht, h2, h3⟩ := key hx hy m hm
    rw [h2, h3, ← e.map_opair, e.mem_iff] at h1
    rw [h2, h3, ← e.map_cmp, ← e.map_opair, e.mem_iff]
    obtain ⟨n, hn, ht⟩ := mem_FinSeq.1 ht
    refine mem_treePull.2 ⟨⟨hs, mem_FinSeq.2 ⟨n, hn, isFunc_cmp hρ ht⟩⟩, ?_⟩
    rwa [cmp_cmp_of_section h ht]

end EndEmb

/-- **Trees on ordinals.** Two trees on `ω × Y` and `ω × Y'` can be replaced by trees on `ω × α`, for
one ordinal `α`, with the same projections in `V` and in all outer models. -/
theorem exists_ordinal_trees {V : Type u} [L.Structure V] [IsZFC V] {S T Y Y' : V}
    (hS : IsTreeOn S Y) (hT : IsTreeOn T Y') : ∃ α S' T', IsOrd α ∧ IsTreeOn S' α ∧ IsTreeOn T' α ∧
    (proj S' α = proj S Y ∧ proj T' α = proj T Y') ∧
    ∀ {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U),
      proj (e S') (e α) = proj (e S) (e Y) ∧ proj (e T') (e α) = proj (e T) (e Y') := by
  have h1 : Y ⊆ Y ∪ Y' := fun z hz => mem_union.2 (.inl hz)
  have h2 : Y' ⊆ Y ∪ Y' := fun z hz => mem_union.2 (.inr hz)
  obtain ⟨ρ, hρ⟩ := exists_bij_card (Y ∪ Y')
  obtain ⟨π, hπ, h3, -⟩ := hρ.exists_inv
  have key : ∀ {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U),
      proj (e (treePull S (card (Y ∪ Y')) π)) (e (card (Y ∪ Y'))) = proj (e S) (e Y) ∧
        proj (e (treePull T (card (Y ∪ Y')) π)) (e (card (Y ∪ Y'))) = proj (e T) (e Y') := by
    refine fun e => ⟨?_, ?_⟩
    · rw [e.proj_treePull hπ.1.1 hρ.1.1 h3, (e.isTreeOn hS).proj_eq (e.subset_iff.2 h1)]
    · rw [e.proj_treePull hπ.1.1 hρ.1.1 h3, (e.isTreeOn hT).proj_eq (e.subset_iff.2 h2)]
  exact ⟨card (Y ∪ Y'), treePull S _ π, treePull T _ π, (card_spec _).1.1, isTreeOn_treePull hS,
    isTreeOn_treePull hT, key (EndEmb.id V), key⟩

end SetModel
