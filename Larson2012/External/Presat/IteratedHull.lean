module

public import Larson2012.External.Presat.EndExtension
public import Larson2012.Basic.SetTheory.FiniteSequences
public import Larson2012.Basic.SetTheory.ConstructibleCollapse

/-!
# The iterated hull and its collapse

Let `U` be a `κ`-complete nonprincipal ultrafilter on the uncountable cardinal `κ`, let `X` be a
countable elementary submodel of `V_Λ` with `U ∈ X`, and let `Y` be the stage `κ` of the chain
`hullChain` of the iterated hulls of `X`. The transitive collapses of the stages are the iterates of
the transitive collapse of `X` by its image of `U`, so that they are constructible from a real that
codes the collapse of `X`.

The companion notes contain only the step and its repetition: the collapse of an end-extension by a
seed is the ultrapower of the collapse of the submodel (Remark 1.21 there), and the step can be
repeated (Remark 1.22 there). Example 4.7 of the paper says that the collapses are the iteration of
length `κ` of the first collapse `M`, and that they therefore belong to `L[M]`. In this file the
last collapse is computed in `L(r)`, for a real `r`, from the seeds `γ_η` of the stages, `η < κ`,
which are indiscernible over `X`. This computation is in neither text.

* `IsExtendable.exists_term`: each element of `Y` is the value of a Skolem function at the pair of
  an element of `X` and a finite sequence of seeds.
* `IsExtendable.indiscernible`: the truth of a predicate with parameters in `X` at an increasing
  sequence of seeds depends only on the length of the sequence.
* `IsExtendable.exists_real_inL_col`: the membership relation of `Y` is coded by the order of `κ`
  and by a set of pairs of terms with natural numbers in place of the indices of the seeds, and this
  set is coded by a real `r`. So the collapse of `Y` is computed in `L(r)`.
* `IsExtendable.ot_hullChain`: the order type of `Y ∩ κ` is `κ`.

The result for a measurable cardinal `κ` is `exists_closedSeq_inL`: the `A ⊆ V_κ` such that `A ∩ κ`
has the order type `κ` and the transitive collapse of `A` is constructible from a real meet the
closed sets of `P(V_κ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {Λ g c X κ U : V}

/-! ### The seeds of the iterated hull -/

variable (Λ g c X κ U) in
/-- The sequence of the seeds of the stages of the chain of the iterated hulls of `X`. -/
noncomputable def seedSeq : V := lam κ fun η => seed κ U (hullChain Λ g c X κ U η)

@[defn] protected theorem DT.seedSeq {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DT fun d => seedSeq (f d) (g d) (h d) (k d) (l d) (m d) := by
  unfold Larson2012.seedSeq; prove_def

namespace IsExtendable

variable (h : IsExtendable Λ g c κ U X)

include h

omit h in
theorem app_seedSeq {η : V} (hη : η ∈ κ) :
    app (seedSeq Λ g c X κ U) η = seed κ U (hullChain Λ g c X κ U η) := app_lam hη

theorem seedSeq_mem {η ξ : V} (hξ : ξ ⊆ κ) (hη : η ∈ ξ) :
    app (seedSeq Λ g c X κ U) η ∈ hullChain Λ g c X κ U ξ := by
  rw [app_seedSeq (hξ η hη)]; exact h.seed_mem hξ hη

/-- The sequences of seeds with indices below `ξ` belong to the stage `ξ`. -/
theorem cmp_seedSeq_mem {ξ s : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hs : s ∈ FinSeq ξ) :
    cmp (seedSeq Λ g c X κ U) s ∈ hullChain Λ g c X κ U ξ :=
  (h.isElem_hullChain hξ hξ').FinSeq_subset h.lim h.alg _
    (cmp_mem_FinSeq hs fun _ hη => h.seedSeq_mem hξ hη)

/-- The elements of the stage `ξ` are the values of the Skolem functions at the pairs of an element
of `X` and a finite sequence of seeds with indices below `ξ`. -/
theorem exists_term {ξ z : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hz : z ∈ hullChain Λ g c X κ U ξ) :
    ∃ f, f ∈ Sk (Vs Λ) g c ∧ ∃ x, x ∈ X ∧ ∃ s, s ∈ FinSeq ξ ∧
      z = app f (opair x (cmp (seedSeq Λ g c X κ U) s)) := by
  let Γ : V := seedSeq Λ g c X κ U
  refine IsOrd.induction (P := fun ξ => ξ ⊆ κ → ∀ z, z ∈ hullChain Λ g c X κ U ξ →
    ∃ f, f ∈ Sk (Vs Λ) g c ∧ ∃ x, x ∈ X ∧ ∃ s, s ∈ FinSeq ξ ∧
      z = app f (opair x (cmp Γ s))) (fun ξ hξ' ih hξ z hz => ?_) hξ' (by prove_def) hξ z hz
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hκ := h.meas.card.1
  have hΓ : ∀ {ξ s}, IsOrd ξ → ξ ⊆ κ → s ∈ FinSeq ξ → cmp Γ s ∈ Vs Λ := fun h1 h2 hs =>
    (h.isElem_hullChain h2 h1).1 _ (h.cmp_seedSeq_mem h2 h1 hs)
  rcases mem_hullChain.1 hz with hz | ⟨η, hη, hz⟩
  · obtain ⟨f, hf, hf'⟩ := (by prove_sk : SkF (Vs Λ) g c fun z => pfst z)
    refine ⟨f, hf, z, hz, ∅, empty_mem_FinSeq ξ, ?_⟩
    rw [← hf' _ (hB.opair_mem _ _ (hX.1 z hz) (hΓ hξ' hξ (empty_mem_FinSeq ξ)))]
    simp only [pfst_opair]
  · obtain ⟨f, hf, y, hy, rfl⟩ := mem_hullAt.1 hz
    obtain ⟨f', hf', x, hx, s, hs, rfl⟩ := ih η hη (hκ.1 η (hξ η hη)) y hy
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    -- the terms of the stage `η` are terms in the longer sequence
    obtain ⟨F, hF, hF'⟩ := (by prove_sk : SkF (Vs Λ) g c fun z => app f (opair (app f'
      (opair (pfst (pfst z)) (cmp (psnd z) (psnd (psnd (pfst z))))))
      (app (psnd z) (pfst (psnd (pfst z))))))
    have hη' := mem_FinSeq.2 ⟨k, hk, hs⟩
    have hs' : IsFunc s k ξ := hs.isFn.isFunc fun i hi =>
      hξ'.trans (hs.app_mem hi) hη
    have hsn := isFunc_snoc hs' hη
    have hsn' := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hsn⟩
    have hid : lam k (fun i => i) ∈ X := hX.FinSeq_subset hl hB _ (mem_FinSeq.2 ⟨k, hk,
      (isFn_lam k).isFunc fun i hi => by
        rw [app_lam hi]; exact hX.omega_subset hl hB i (isOrd_omega.1 k hk i hi)⟩)
    have hx' := hX.opair_mem hx (hX.opair_mem (hX.omega_subset hl hB k hk) hid)
    refine ⟨F, hF, _, hx', snoc s η, hsn', ?_⟩
    rw [← hF' _ (hB.opair_mem _ _ (hX.1 _ hx') (hΓ hξ' hξ hsn'))]
    simp only [pfst_opair, psnd_opair]
    rw [← cmp_cmp hsn (isFunc_lam_id k), cmp_snoc_lam_id hs' hη, app_cmp hsn (by simp),
      app_snoc_last hs' hη, app_seedSeq (hξ η hη)]

/-- The truth of a predicate at an increasing sequence of seeds of length `k + 1` is the truth of a
predicate at its restriction to `k`. -/
theorem exists_restrict {k r x : V} (hk : k ∈ (omega : V)) (hr : r ∈ Sk (Vs Λ) g c) (hx : x ∈ X) :
    ∃ r', r' ∈ Sk (Vs Λ) g c ∧ ∃ x', x' ∈ X ∧ ∀ s, IsInc s (succ k) κ →
      (app r (opair x (cmp (seedSeq Λ g c X κ U) s)) = ∅ ↔
        app r' (opair x' (cmp (seedSeq Λ g c X κ U) (cmp s (lam k fun i => i)))) = ∅) := by
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hκ := h.meas.card.1
  let Γ : V := seedSeq Λ g c X κ U
  let R : V → V → Prop := fun y ξ => app r (opair (pfst (pfst y)) (psnd y ∪
    upair (opair (pfst (psnd (pfst y))) ξ) (opair (pfst (psnd (pfst y))) ξ))) = ∅
  have hR : SkP (Vs Λ) g c fun z => R (pfst z) (psnd z) := by
    dsimp only [R]; prove_sk
  obtain ⟨r', hr', h1⟩ := (by dsimp only [R]; prove_sk : SkP (Vs Λ) g c fun z =>
    ∃ A, A ∈ Vs Λ ∧ (A ∈ psnd (psnd (pfst z)) ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ A → R z ξ))
  have hx' : opair x (opair k U) ∈ X :=
    hX.opair_mem hx (hX.opair_mem (hX.omega_subset hl hB k hk) h.mem)
  refine ⟨r', hr', _, hx', fun s hs => ?_⟩
  have hη : app s k ∈ κ := hs.1.app_mem (by simp)
  have h2 := h.hullChain_of_mem hη
  have hv := h.cmp_seedSeq_mem (hκ.1 _ hη) (hκ.mem hη) (mem_FinSeq.2 ⟨k, hk, hs.isFunc_restrict⟩)
  have hy := h2.elem.opair_mem (subset_hullChain _ _ hx') hv
  have h3 := h2.isSeed.iff_ae hl hB h2.elem h2.meas h2.mem hR hy
  have hUΛ := hX.1 U h.mem
  have hκΛ : κ ∈ Vs Λ := hB.trans _ hUΛ _ h.meas.compl.univ_mem
  -- the predicate holds at the last seed if and only if it holds almost everywhere
  have h4 : (∃ A, A ∈ Vs Λ ∧ (A ∈ U ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ A →
      R (opair (opair x (opair k U)) (cmp Γ (cmp s (lam k fun i => i)))) ξ)) ↔
      sep κ (R (opair (opair x (opair k U)) (cmp Γ (cmp s (lam k fun i => i))))) ∈ U := by
    refine ⟨fun ⟨A, hA, hAU, h5⟩ => ?_, fun h5 => ⟨_, hB.trans _ hUΛ _ h5, h5, fun ξ _ hξ =>
      ((mem_sep (by prove_def)).1 hξ).2⟩⟩
    refine h.meas.compl.mono _ _ hAU (fun ξ hξ => (mem_sep (by prove_def)).2
      ⟨h.meas.compl.subset _ hAU ξ hξ, h5 ξ (hB.trans _ hA ξ hξ) hξ⟩) fun ξ hξ =>
        ((mem_sep (by prove_def)).1 hξ).1
  have h6 := h1 _ (h2.elem.1 _ hy)
  simp only [pfst_opair, psnd_opair] at h6
  rw [← h6, h4, ← h3]
  have ht : IsFunc (cmp Γ s) (succ k) (Vs Λ) := isFunc_cmp hs.1 fun ξ hξ =>
    (h.isElem_hullChain (Subset.refl κ) hκ).1 _ (h.seedSeq_mem (Subset.refl κ) hξ)
  have h7 := eq_union_last ht
  rw [app_cmp hs.1 (by simp), app_seedSeq hη, ← cmp_cmp hs.1 (isFunc_lam_id k)] at h7
  simp only [R, pfst_opair, psnd_opair]
  rw [← h7]

/-- **The seeds are indiscernible.** The truth of a predicate with parameters in `X` at an
increasing sequence of seeds depends only on the length of the sequence. -/
theorem indiscernible {k : V} (hk : k ∈ (omega : V)) : ∀ r, r ∈ Sk (Vs Λ) g c → ∀ x, x ∈ X →
    ∀ s s', IsInc s k κ → IsInc s' k κ →
      (app r (opair x (cmp (seedSeq Λ g c X κ U) s)) = ∅ ↔
        app r (opair x (cmp (seedSeq Λ g c X κ U) s')) = ∅) := by
  refine omega_induction (P := fun k => ∀ r, r ∈ Sk (Vs Λ) g c → ∀ x, x ∈ X → ∀ s s',
    IsInc s k κ → IsInc s' k κ → (app r (opair x (cmp (seedSeq Λ g c X κ U) s)) = ∅ ↔
      app r (opair x (cmp (seedSeq Λ g c X κ U) s')) = ∅)) (by prove_def)
    (fun r _ x _ s s' hs hs' => ?_) (fun k hk ih r hr x hx s s' hs hs' => ?_) hk
  · rw [hs.1.ext hs'.1 fun i hi => (notMem_empty i hi).elim]
  · obtain ⟨r', hr', x', hx', h1⟩ := h.exists_restrict hk hr hx
    rw [h1 s hs, h1 s' hs']
    exact ih r' hr' x' hx' _ _ (hs.restrict (isOrd_of_mem_omega hk))
      (hs'.restrict (isOrd_of_mem_omega hk))

/-- The membership relation between two terms depends only on the order of the indices of their
seeds. -/
theorem term_mem_iff {k u u' f f' x x' p q : V} (hk : k ∈ (omega : V)) (hu : IsInc u k κ)
    (hu' : IsInc u' k κ) (hf : f ∈ Sk (Vs Λ) g c) (hf' : f' ∈ Sk (Vs Λ) g c) (hx : x ∈ X)
    (hx' : x' ∈ X) (hp : p ∈ FinSeq k) (hq : q ∈ FinSeq k) :
    (app f (opair x (cmp (seedSeq Λ g c X κ U) (cmp u p))) ∈
      app f' (opair x' (cmp (seedSeq Λ g c X κ U) (cmp u q)))) ↔
    app f (opair x (cmp (seedSeq Λ g c X κ U) (cmp u' p))) ∈
      app f' (opair x' (cmp (seedSeq Λ g c X κ U) (cmp u' q))) := by
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hκ := h.meas.card.1
  obtain ⟨r, hr, h1⟩ := (by prove_sk : SkP (Vs Λ) g c fun z =>
    app f (opair (pfst (pfst (pfst z))) (cmp (psnd z) (pfst (psnd (pfst z))))) ∈
      app f' (opair (psnd (pfst (pfst z))) (cmp (psnd z) (psnd (psnd (pfst z))))))
  have hsub : ∀ p, p ∈ FinSeq k → p ∈ X := fun p hp => hX.FinSeq_subset hl hB _
    (SetModel.FinSeq_subset (Subset.trans (isOrd_omega.1 k hk) (hX.omega_subset hl hB)) _ hp)
  have hy := hX.opair_mem (hX.opair_mem hx hx') (hX.opair_mem (hsub p hp) (hsub q hq))
  have key : ∀ u, IsInc u k κ → (app r (opair (opair (opair x x') (opair p q))
      (cmp (seedSeq Λ g c X κ U) u)) = ∅ ↔
        app f (opair x (cmp (seedSeq Λ g c X κ U) (cmp u p))) ∈
          app f' (opair x' (cmp (seedSeq Λ g c X κ U) (cmp u q)))) := fun u hu => by
    obtain ⟨m, -, hp⟩ := mem_FinSeq.1 hp
    obtain ⟨m', -, hq⟩ := mem_FinSeq.1 hq
    have h2 := (h.isElem_hullChain (Subset.refl κ) hκ).1 _
      (h.cmp_seedSeq_mem (Subset.refl κ) hκ (mem_FinSeq.2 ⟨k, hk, hu.1⟩))
    rw [← h1 _ (hB.opair_mem _ _ (hX.1 _ hy) h2)]
    simp only [pfst_opair, psnd_opair]
    rw [cmp_cmp hu.1 hp, cmp_cmp hu.1 hq]
  rw [← key u hu, ← key u' hu']
  exact h.indiscernible hk r hr _ hy u u' hu hu'

/-- **The collapse of the iterated hull is constructible from a real.** If `X` is countable, then
for some real `r` the values of the transitive collapse of the stage `κ` of the chain belong to
`L(r)`. -/
theorem exists_real_inL_col (hX : X ≼ᶜ omega) : ∃ r, r ∈ Rl V ∧
    ∀ y, y ∈ hullChain Λ g c X κ U κ → InL r (col (hullChain Λ g c X κ U κ) y) := by
  have hκ := h.meas.card.1
  let Γ : V := seedSeq Λ g c X κ U
  -- an enumeration of the pairs of a Skolem function and an element of `X`
  obtain ⟨x₀, hx₀⟩ := h.elem.2.1
  have hD : prod (Sk (Vs Λ) g c) X ≼ᶜ omega := by
    obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
    exact (prod_leC (h1.sizeLt_iff.1 (sizeLt_Sk h1.smallCard)) hX).trans (square_leC (.refl _))
  obtain ⟨f₀, hf₀, -⟩ := (.id : SkF (Vs Λ) g c fun x => x)
  obtain ⟨e, -, he, he'⟩ := exists_enum_omega (opair f₀ x₀) hD
  have hmem : ∀ i, i ∈ (omega : V) →
      pfst (app e i) ∈ Sk (Vs Λ) g c ∧ psnd (app e i) ∈ X := fun i hi => by
    have h1 : app e i ∈ prod (Sk (Vs Λ) g c) X := (he i hi).elim id fun h1 =>
      h1 ▸ opair_mem_prod.2 ⟨hf₀, hx₀⟩
    obtain ⟨a, b, ha, hb, h2⟩ := mem_prod.1 h1
    rw [h2, pfst_opair, psnd_opair]; exact ⟨ha, hb⟩
  let v : V → V := fun a =>
    app (pfst (app e (pfst a))) (opair (psnd (app e (pfst a))) (cmp Γ (psnd a)))
  -- the code of the membership relation
  let T : V := prod omega (FinSeq omega)
  let C : V := sep (prod T T) fun w => v (pfst w) ∈ v (psnd w)
  have hC : C ⊆ Vs omega := fun w hw => by
    have h1 : ∀ a, a ∈ T → a ∈ Vs omega := fun a ha => by
      obtain ⟨i, p, hi, hp, rfl⟩ := mem_prod.1 ha
      exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega hi) (FinSeq_subset_Vs_omega
        (SetModel.FinSeq_subset (fun _ => ord_mem_Vs isLim_omega) _ hp))
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep (by prove_def)).1 hw).1
    exact opair_mem_Vs isLim_omega (h1 a ha) (h1 b hb)
  have key : ∀ k u i j p q, k ∈ (omega : V) → IsInc u k κ → i ∈ (omega : V) → j ∈ (omega : V) →
      p ∈ FinSeq k → q ∈ FinSeq k → (v (opair i (cmp u p)) ∈ v (opair j (cmp u q)) ↔
        opair (opair i p) (opair j q) ∈ C) := fun k u i j p q hk hu hi hj hp hq => by
    have hkω := isOrd_omega.1 k hk
    have h1 := h.term_mem_iff hk hu (isInc_lam_id (isOrd_of_mem_omega hk)
      (Subset.trans hkω h.meas.omega_subset)) (hmem i hi).1 (hmem j hj).1 (hmem i hi).2
      (hmem j hj).2 hp hq
    rw [mem_sep (by prove_def), opair_mem_prod, opair_mem_prod, opair_mem_prod]
    obtain ⟨m, -, hp'⟩ := mem_FinSeq.1 hp
    obtain ⟨m', -, hq'⟩ := mem_FinSeq.1 hq
    rw [cmp_lam_id hp', cmp_lam_id hq'] at h1
    simp only [v, pfst_opair, psnd_opair]
    exact h1.trans (iff_and_self.2 fun _ => ⟨⟨hi, SetModel.FinSeq_subset hkω p hp⟩, hj,
      SetModel.FinSeq_subset hkω q hq⟩)
  obtain ⟨r, hr, hrC⟩ := exists_real_inL hC
  have hYe := h.isElem_hullChain (Subset.refl κ) hκ
  refine ⟨r, hr, fun y hy => ?_⟩
  refine inL_col (S := prod omega (FinSeq κ)) (v := v) ?_ (inL_orderRel hκ hrC) (fun a ha => ?_)
    (fun y hy => ?_) (fun a b ha hb => ?_) (by prove_def) hy
  · let κ' : classSub (InL r) := ⟨κ, InL.ord r hκ⟩
    have h1 : InL.emb r (prod omega (FinSeq κ')) = prod omega (FinSeq κ) := by
      rw [EndEmb.map_prod, EndEmb.map_omega, EndEmb.map_FinSeq]; rfl
    exact h1 ▸ (prod omega (FinSeq κ')).property
  · obtain ⟨i, s, hi, hs, rfl⟩ := mem_prod.1 ha
    simp only [v, pfst_opair, psnd_opair]
    exact hYe.2.2.2 _ (hmem i hi).1 _ (hYe.opair_mem (subset_hullChain _ _ (hmem i hi).2)
      (h.cmp_seedSeq_mem (Subset.refl κ) hκ hs))
  · obtain ⟨f, hf, x, hx, s, hs, rfl⟩ := h.exists_term (Subset.refl κ) hκ hy
    obtain ⟨i, hi, h1⟩ := he' _ (opair_mem_prod.2 ⟨hf, hx⟩)
    exact ⟨opair i s, opair_mem_prod.2 ⟨hi, hs⟩, by simp only [v, pfst_opair, psnd_opair, h1]; rfl⟩
  · rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨ha, hb⟩]
    obtain ⟨i, s, hi, hs, rfl⟩ := mem_prod.1 ha
    obtain ⟨j, t, hj, ht, rfl⟩ := mem_prod.1 hb
    constructor
    · intro h1
      obtain ⟨k, hk, u, hu, p, hp, q, hq, rfl, rfl⟩ := exists_isInc_cmp hκ hs ht
      refine ⟨k, hk, u, mem_FinSeq.2 ⟨k, hk, hu.1⟩, hu, p, hp, q, hq, ?_⟩
      simp only [pfst_opair, psnd_opair, true_and]
      exact (key k u i j p q hk hu hi hj hp hq).1 h1
    · rintro ⟨k, hk, u, -, hu, p, hp, q, hq, h1⟩
      simp only [pfst_opair, psnd_opair] at h1
      obtain ⟨rfl, rfl, h1⟩ := h1
      exact (key k u i j p q hk hu hi hj hp hq).2 h1

/-- The elements of `κ` in the stage `κ` of the chain have the order type `κ`. -/
theorem ot_hullChain : ot (hullChain Λ g c X κ U κ ∩ κ) = κ := by
  have hκc := h.meas.card
  have hκ := hκc.1
  have hκκ := Subset.refl κ
  have hYo : ∀ a, a ∈ hullChain Λ g c X κ U κ ∩ κ → IsOrd a := fun a ha =>
    hκ.mem (mem_inter.1 ha).2
  refine Subset.antisymm (fun a ha => ?_) (hκc.subset_of_leC (isOrd_ot hYo)
    ((h.leC_hullChain hκκ hκ).trans (leC_ot hYo)))
  -- a proper initial segment is contained in an earlier stage of the chain
  obtain ⟨b, hb, rfl⟩ := (mem_ot_iff hYo).1 ha
  obtain ⟨hbY, hbκ⟩ := mem_inter.1 hb
  obtain ⟨η, hη, hbη⟩ := (mem_hullChain_lim h.meas.isLim).1 hbY
  have h1 : hullChain Λ g c X κ U κ ∩ κ ∩ b ⊆ hullChain Λ g c X κ U η := fun z hz => by
    obtain ⟨hz, hzb⟩ := mem_inter.1 hz
    have hzo := hκ.trans hzb hbκ
    refine ((h.hullChain_endExt hκκ hκ hη).mem_iff ?_).2 (mem_inter.1 hz).1
    rw [mem_Vs (isOrd_dl hκ _), rk_ord (hκ.mem hzo)]
    exact mem_sUnion.2 ⟨b, mem_inter.2 ⟨hbη, hbκ⟩, hzb⟩
  have hSo : ∀ a, a ∈ hullChain Λ g c X κ U κ ∩ κ ∩ b → IsOrd a := fun a ha =>
    hYo a (mem_inter.1 ha).1
  obtain ⟨ν, hν, h2⟩ := (h.hullChain_of_mem hη).small
  exact (hκc.mem_iff (isOrd_ot hSo)).2 fun h3 => hκc.2 ν hν
    (h3.trans ((ot_leC hSo).trans ((leC_of_subset h1).trans h2)))

end IsExtendable

/-- Each set belongs to a countable elementary submodel that is extendable below the measurable
cardinal `κ`. -/
theorem IsMeasOn.exists_isExtendable (hU : IsMeasOn U κ) (a : V) :
    ∃ Λ g c X, IsExtendable Λ g c κ U X ∧ a ∈ X ∧ X ≼ᶜ omega := by
  obtain ⟨Λ, g, hΛ, hc, hB⟩ := exists_isAlg_mem (opair U a)
  obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
  let S : V := upair (opair U a) (opair U a)
  have hS : SizeLt S ω₁ := h1.smallCard.singleton _
  have hX := isElem_Hull hB (S := S) (fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hc) ⟨opair U a, by simp [S]⟩
  have h2 := h1.sizeLt_iff.1 (sizeLt_Hull (B := Vs Λ) (g := g) (c := opair U a) h1.smallCard hS)
  have h3 := hX.const_mem
  refine ⟨Λ, g, _, _, ⟨hΛ, hB, hX, hU, ?_, omega, hU.omega_mem, h2⟩, ?_, h2⟩
  · simpa using hX.pfst_mem hB h3
  · simpa using hX.psnd_mem hB h3

/-- The transitive collapse of the trace of `Y` on a transitive set `W ∈ Y` is the value of the
collapse of `Y` at `W`. -/
theorem ot_inter_of_isTrans {Y W : V} (hW : IsTrans W) : ot (Y ∩ W) = col Y W := by
  have h1 : ∀ y, y ∈ Y ∩ W → col Y y = col (Y ∩ W) y := fun y hy =>
    col_congr (T := W) (fun w hw _ z hz _ => hW w hw z hz)
      (fun z hz => by rw [mem_inter]; exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩)
      (fun w hw _ z hz _ => hW w hw z hz) (mem_inter.1 hy).2 (mem_inter.1 hy).1
  refine ext fun z => ?_
  rw [mem_ot, mem_col]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (mem_inter.1 hy).2, (mem_inter.1 hy).1, (h1 y hy).symm⟩
  · rintro ⟨y, hyW, hyY, rfl⟩
    exact ⟨y, mem_inter.2 ⟨hyY, hyW⟩, h1 y (mem_inter.2 ⟨hyY, hyW⟩)⟩

/-- Let `κ` be a measurable cardinal, and let `f` be a function on the finite sequences of elements
of `V_κ`. Some subset `A` of `V_κ` is closed under `f`, `A ∩ κ` has the order type `κ`, and the
transitive collapse of `A` is constructible from a real. -/
theorem exists_closedSeq_inL {f : V} (hκ : IsMeasurable κ)
    (hf : IsFunc f (FinSeq (Vs κ)) (Vs κ)) :
    ∃ A, A ⊆ Vs κ ∧ ClosedSeq f A ∧ ot (A ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot A) := by
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  obtain ⟨Λ, g, c, X, h, hfX, hX⟩ := hU.exists_isExtendable f
  have hκo := hU.card.1
  obtain ⟨r, hr, h1⟩ := h.exists_real_inL_col hX
  have hY := h.isElem_hullChain (Subset.refl κ) hκo
  have hsub := subset_hullChain (Λ := Λ) (g := g) (c := c) (X := X) (κ := κ) (U := U) κ
  refine ⟨hullChain Λ g c X κ U κ ∩ Vs κ, fun z hz => (mem_inter.1 hz).2,
    hY.closedSeq_inter h.lim h.alg hf (hsub f hfX), ?_, r, hr, ?_⟩
  · rw [show hullChain Λ g c X κ U κ ∩ Vs κ ∩ κ = hullChain Λ g c X κ U κ ∩ κ from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ord_mem_Vs hU.isLim h.2⟩, h.2⟩⟩]
    exact h.ot_hullChain
  · rw [ot_inter_of_isTrans (isTrans_Vs hκo)]
    exact h1 _ (hY.Vs_mem h.lim h.alg hκo (hU.mem_of_mem h.lim h.alg hY (hsub U h.mem)))

end Larson2012
