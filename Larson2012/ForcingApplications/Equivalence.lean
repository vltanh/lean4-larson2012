module

public import Larson2012.ForcingApplications.BooleanAlgebras

/-!
# Compositions and products of dense embeddings

* `IsDenseEmb.trans`: the composition of dense embeddings.
* `IsDenseEmb.exists_ro`: if `ℙ` has a dense embedding in `ℚ`, then `ℚ` has one in the regular open
  algebra of `ℙ`.
* `ForcEquiv.trans`: forcing equivalence is transitive.
* `IsDenseEmb.prod_right`: a dense embedding of `ℙ` in `ℚ` gives one of `ℙ × ℝ` in `ℚ × ℝ`.
* `forcEquiv_prodF_comm`: `ℙ × ℚ` and `ℚ × ℙ` are forcing equivalent.
* `forcEquiv_of_forall_comp`: two partial orders whose conditions are pairwise compatible are
  forcing equivalent.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℚ ℝ : ForcingNotion V} {e f : V}

/-! ### Compatible conditions -/

theorem Comp.symm {p q : V} (h : Comp ℙ p q) : Comp ℙ q p :=
  let ⟨r, h1, h2⟩ := h; ⟨r, h2, h1⟩

theorem Comp.mono {p q p' q' : V} (h : Comp ℙ p q) (hp : Le ℙ.P ℙ.R p p') (hq : Le ℙ.P ℙ.R q q') :
    Comp ℙ p' q' :=
  let ⟨r, h1, h2⟩ := h; ⟨r, ℙ.isPoset.trans h1 hp, ℙ.isPoset.trans h2 hq⟩

theorem Comp.exists_gen [Countable V] {p q : V} (h : Comp ℙ p q) :
    ∃ G : Generic ℙ, p ∈ G ∧ q ∈ G := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨G, hG⟩ := exists_generic ℙ h1.1
  exact ⟨G, G.up hG h1, G.up hG h2⟩

theorem comp_self {p : V} (hp : p ∈ ℙ.P) : Comp ℙ p p :=
  ⟨p, ℙ.isPoset.refl hp, ℙ.isPoset.refl hp⟩

theorem le_prodF {p q p' q' : V} : Le (prodF ℙ ℚ).P (prodF ℙ ℚ).R (opair p q) (opair p' q') ↔
    Le ℙ.P ℙ.R p p' ∧ Le ℚ.P ℚ.R q q' := by
  refine (le_sep_iff (P := prod ℙ.P ℚ.P) (Q := fun p q =>
    Le ℙ.P ℙ.R (pfst p) (pfst q) ∧ Le ℚ.P ℚ.R (psnd p) (psnd q)) (by prove_def)).trans ?_
  simp only [pfst_opair, psnd_opair, opair_mem_prod]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩, h⟩⟩

theorem comp_prodF {p q p' q' : V} :
    Comp (prodF ℙ ℚ) (opair p q) (opair p' q') ↔ Comp ℙ p p' ∧ Comp ℚ q q' := by
  constructor
  · rintro ⟨r, h1, h2⟩
    obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 h1.1
    exact ⟨⟨a, (le_prodF.1 h1).1, (le_prodF.1 h2).1⟩, ⟨b, (le_prodF.1 h1).2, (le_prodF.1 h2).2⟩⟩
  · rintro ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩⟩
    exact ⟨opair a b, le_prodF.2 ⟨h1, h3⟩, le_prodF.2 ⟨h2, h4⟩⟩

theorem le_colSeq {X s t : V} : Le (colSeq X).P (colSeq X).R s t ↔
    s ∈ FinSeq X ∧ t ∈ FinSeq X ∧ t ⊆ s :=
  le_sep_iff (P := FinSeq X) (Q := fun p q => q ⊆ p) (by prove_def)

/-! ### Dense embeddings -/

theorem IsDenseEmb.trans (h : IsDenseEmb ℙ ℚ e) (h' : IsDenseEmb ℚ ℝ f) :
    IsDenseEmb ℙ ℝ (lam ℙ.P fun p => app f (app e p)) := by
  have h1 : ∀ p, p ∈ ℙ.P → app (lam ℙ.P fun p => app f (app e p)) p = app f (app e p) :=
    fun p hp => app_lam hp
  refine ⟨(isFn_lam _).isFunc fun p hp => ?_, fun p q hpq => ?_, fun p q hp hq hpq => ?_,
    fun q hq => ?_⟩
  · rw [h1 p hp]; exact h'.func.app_mem (h.func.app_mem hp)
  · rw [h1 p hpq.1, h1 q hpq.2.1]; exact h'.mono _ _ (h.mono _ _ hpq)
  · rw [h1 p hp, h1 q hq] at hpq
    exact h.comp _ _ hp hq (h'.comp _ _ (h.func.app_mem hp) (h.func.app_mem hq) hpq)
  · obtain ⟨r, hr, h2⟩ := h'.dense q hq
    obtain ⟨p, hp, h3⟩ := h.dense r hr
    exact ⟨p, hp, by rw [h1 p hp]; exact ℝ.isPoset.trans (h'.mono _ _ h3) h2⟩

/-- If `ℙ` has a dense embedding `e` in `ℚ`, then `ℚ` has a dense embedding in the regular open
algebra of `ℙ`: a condition `c` is sent to the set of the `p` below which the `p'` with `e(p') ≤ c`
are dense. -/
theorem IsDenseEmb.exists_ro (h : IsDenseEmb ℙ ℚ e) : ∃ f, IsDenseEmb ℚ (roF ℙ) f := by
  let U : V → V := fun c => sep ℙ.P fun p => ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧
    Le ℚ.P ℚ.R (app e r) c
  have hU : ∀ c p, p ∈ U c ↔ p ∈ ℙ.P ∧ ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧
    Le ℚ.P ℚ.R (app e r) c := fun c p => mem_sep
  have h1 : ∀ c, U c ∈ roB ℙ := fun c => reg_mem_roB (by prove_def)
  have h2 : ∀ c, c ∈ ℚ.P → ∃ p, p ∈ U c ∧ Le ℚ.P ℚ.R (app e p) c := fun c hc => by
    obtain ⟨p, hp, h3⟩ := h.dense c hc
    exact ⟨p, (hU c p).2 ⟨hp, fun q hq => ⟨q, ℙ.isPoset.refl hq.1,
      ℚ.isPoset.trans (h.mono _ _ hq) h3⟩⟩, h3⟩
  have h3 : ∀ c, c ∈ ℚ.P → U c ∈ (roF ℙ).P := fun c hc =>
    mem_cbaP_ro.2 ⟨h1 c, (h2 c hc).imp fun _ => And.left⟩
  have h4 : ∀ c, c ∈ ℚ.P → app (lam ℚ.P U) c = U c := fun c hc => app_lam hc
  refine ⟨lam ℚ.P U, (isFn_lam _).isFunc fun c hc => h4 c hc ▸ h3 c hc, fun c d hcd => ?_,
    fun c d hc hd ⟨W, hW1, hW2⟩ => ?_, fun W hW => ?_⟩
  · rw [h4 c hcd.1, h4 d hcd.2.1]
    refine le_cbaR.2 ⟨h3 c hcd.1, h3 d hcd.2.1, le_roR.2 ⟨h1 c, h1 d, fun p hp => ?_⟩⟩
    obtain ⟨h5, h6⟩ := (hU c p).1 hp
    exact (hU d p).2 ⟨h5, fun q hq => (h6 q hq).imp fun r hr =>
      ⟨hr.1, ℚ.isPoset.trans hr.2 hcd⟩⟩
  · rw [h4 c hc] at hW1
    rw [h4 d hd] at hW2
    obtain ⟨p, hp⟩ := (mem_cbaP_ro.1 (le_cbaR.1 hW1).1).2
    obtain ⟨h5, h6⟩ := (hU c p).1 ((le_roR.1 (le_cbaR.1 hW1).2.2).2.2 p hp)
    obtain ⟨r, h7, h8⟩ := h6 p (ℙ.isPoset.refl h5)
    obtain ⟨t, h9, h10⟩ := ((hU d p).1 ((le_roR.1 (le_cbaR.1 hW2).2.2).2.2 p hp)).2 r h7
    exact ⟨_, ℚ.isPoset.trans (h.mono _ _ h9) h8, h10⟩
  · obtain ⟨h5, p, hp⟩ := mem_cbaP_ro.1 hW
    have h6 := (mem_roB.1 h5).1 p hp
    have h7 := h.func.app_mem h6
    refine ⟨app e p, h7, ?_⟩
    rw [h4 _ h7]
    refine le_cbaR.2 ⟨h3 _ h7, hW, le_roR.2 ⟨h1 _, h5, fun q hq => ?_⟩⟩
    obtain ⟨h8, h9⟩ := (hU _ q).1 hq
    refine ((mem_roB.1 h5).2 q h8).1 fun r hr => ?_
    obtain ⟨t, h10, h11⟩ := h9 r hr
    obtain ⟨w, h12, h13⟩ := h.comp t p h10.1 h6 ⟨_, ℚ.isPoset.refl h11.1, h11⟩
    exact ⟨w, ℙ.isPoset.trans h12 h10, mem_of_le_ro h5 hp h13⟩

/-- Forcing equivalence is transitive. -/
theorem ForcEquiv.trans (h : ForcEquiv ℙ ℚ) (h' : ForcEquiv ℚ ℝ) : ForcEquiv ℙ ℝ := by
  obtain ⟨𝔹, e, f, he, hf⟩ := h
  obtain ⟨ℂ, e', f', he', hf'⟩ := h'
  obtain ⟨i, hi⟩ := hf.exists_ro
  obtain ⟨j, hj⟩ := he'.exists_ro
  exact ⟨roF ℚ, _, _, he.trans hi, hf'.trans hj⟩

/-- The product of a dense embedding with a partial order. -/
theorem IsDenseEmb.prod_right (h : IsDenseEmb ℙ ℚ e) (ℝ : ForcingNotion V) :
    IsDenseEmb (prodF ℙ ℝ) (prodF ℚ ℝ)
      (lam (prod ℙ.P ℝ.P) fun z => opair (app e (pfst z)) (psnd z)) := by
  have h1 : ∀ p r, p ∈ ℙ.P → r ∈ ℝ.P →
      app (lam (prod ℙ.P ℝ.P) fun z => opair (app e (pfst z)) (psnd z)) (opair p r) =
        opair (app e p) r := fun p r hp hr => by
    rw [app_lam (opair_mem_prod.2 ⟨hp, hr⟩), pfst_opair, psnd_opair]
  refine ⟨(isFn_lam _).isFunc fun z hz => ?_, fun z w hzw => ?_, fun z w hz hw hzw => ?_,
    fun w hw => ?_⟩
  · obtain ⟨p, r, hp, hr, rfl⟩ := mem_prod.1 hz
    rw [h1 p r hp hr]; exact opair_mem_prod.2 ⟨h.func.app_mem hp, hr⟩
  · obtain ⟨p, r, hp, hr, rfl⟩ := mem_prod.1 hzw.1
    obtain ⟨q, s, hq, hs, rfl⟩ := mem_prod.1 hzw.2.1
    rw [h1 p r hp hr, h1 q s hq hs]
    exact le_prodF.2 ⟨h.mono _ _ (le_prodF.1 hzw).1, (le_prodF.1 hzw).2⟩
  · obtain ⟨p, r, hp, hr, rfl⟩ := mem_prod.1 hz
    obtain ⟨q, s, hq, hs, rfl⟩ := mem_prod.1 hw
    rw [h1 p r hp hr, h1 q s hq hs] at hzw
    exact comp_prodF.2 ⟨h.comp _ _ hp hq (comp_prodF.1 hzw).1, (comp_prodF.1 hzw).2⟩
  · obtain ⟨q, r, hq, hr, rfl⟩ := mem_prod.1 hw
    obtain ⟨p, hp, h2⟩ := h.dense q hq
    exact ⟨opair p r, opair_mem_prod.2 ⟨hp, hr⟩, by
      rw [h1 p r hp hr]; exact le_prodF.2 ⟨h2, ℝ.isPoset.refl hr⟩⟩

/-- Forcing equivalence is preserved by products with a partial order. -/
theorem ForcEquiv.prod_right (h : ForcEquiv ℙ ℚ) (ℝ : ForcingNotion V) :
    ForcEquiv (prodF ℙ ℝ) (prodF ℚ ℝ) :=
  let ⟨_, _, _, he, hf⟩ := h
  ⟨_, _, _, he.prod_right ℝ, hf.prod_right ℝ⟩

/-- The two factors of a product can be exchanged. -/
theorem forcEquiv_prodF_comm (ℙ ℚ : ForcingNotion V) : ForcEquiv (prodF ℙ ℚ) (prodF ℚ ℙ) := by
  have h1 : ∀ p q, p ∈ ℙ.P → q ∈ ℚ.P →
      app (lam (prod ℙ.P ℚ.P) fun z => opair (psnd z) (pfst z)) (opair p q) = opair q p :=
    fun p q hp hq => by
      rw [app_lam (opair_mem_prod.2 ⟨hp, hq⟩), pfst_opair, psnd_opair]
  refine IsDenseEmb.forcEquiv (e := lam (prod ℙ.P ℚ.P) fun z => opair (psnd z) (pfst z))
    ⟨(isFn_lam _).isFunc fun z hz => ?_, fun z w hzw => ?_, fun z w hz hw hzw => ?_,
      fun w hw => ?_⟩
  · obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hz
    rw [h1 p q hp hq]; exact opair_mem_prod.2 ⟨hq, hp⟩
  · obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hzw.1
    obtain ⟨p', q', hp', hq', rfl⟩ := mem_prod.1 hzw.2.1
    rw [h1 p q hp hq, h1 p' q' hp' hq']
    exact le_prodF.2 (le_prodF.1 hzw).symm
  · obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hz
    obtain ⟨p', q', hp', hq', rfl⟩ := mem_prod.1 hw
    rw [h1 p q hp hq, h1 p' q' hp' hq'] at hzw
    exact comp_prodF.2 (comp_prodF.1 hzw).symm
  · obtain ⟨q, p, hq, hp, rfl⟩ := mem_prod.1 hw
    exact ⟨opair p q, opair_mem_prod.2 ⟨hp, hq⟩, by
      rw [h1 p q hp hq]; exact le_prodF.2 ⟨ℚ.isPoset.refl hq, ℙ.isPoset.refl hp⟩⟩

/-- Two partial orders whose conditions are pairwise compatible are forcing equivalent: both have a
dense embedding in the partial order with one element. -/
theorem forcEquiv_of_forall_comp (hP : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → Comp ℙ p q)
    (hQ : ∀ p q, p ∈ ℚ.P → q ∈ ℚ.P → Comp ℚ p q) : ForcEquiv ℙ ℚ := by
  have h0 : (∅ : V) ∈ FinSeq ∅ := empty_mem_FinSeq ∅
  have h1 : ∀ s : V, s ∈ FinSeq ∅ → s = ∅ := fun s hs => by
    obtain ⟨n, -, hs⟩ := mem_FinSeq.1 hs
    refine eq_empty_iff.2 fun z hz => ?_
    obtain ⟨a, b, -, hb, -⟩ := mem_prod.1 (hs.1 z hz)
    exact notMem_empty b hb
  have key : ∀ {ℝ : ForcingNotion V}, (∀ p q, p ∈ ℝ.P → q ∈ ℝ.P → Comp ℝ p q) →
      IsDenseEmb ℝ (colSeq ∅) (lam ℝ.P fun _ => ∅) := fun {ℝ} h => by
    refine ⟨(isFn_lam _).isFunc fun p hp => by rw [app_lam hp]; exact h0, fun p q hpq => ?_,
      fun p q hp hq _ => h p q hp hq, fun s hs => ?_⟩
    · rw [app_lam hpq.1, app_lam hpq.2.1]; exact (colSeq ∅).isPoset.refl h0
    · obtain ⟨p, hp⟩ := ℝ.isPoset.1
      exact ⟨p, hp, by rw [app_lam hp, h1 s hs]; exact (colSeq ∅).isPoset.refl h0⟩
  exact ⟨_, _, _, key hP, key hQ⟩

end Larson2012
