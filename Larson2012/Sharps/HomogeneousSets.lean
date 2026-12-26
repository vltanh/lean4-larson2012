module

public import Larson2012.Sharps.RemarkableIndiscernibles
public import Larson2012.Sharps.SetsOfReals
public import SetModel.Suslin.InfinitaryCodes

/-!
# Remarkable indiscernibles from homogeneous sets (Section 7)

Let `R` be a sequence of relations `R_k`, `k < ω`, between the elements of a set `E` and the finite
sequences of ordinals. A set `H` of ordinals is homogeneous for `R` (`IsHomog`) if, for each
`ξ ∈ H`, each finite sequence `s` of ordinals below `ξ` and each `x ∈ E`, the relation `R_k` holds
of `x` and `s ⌢ ξ` if and only if `R_{k+1}` holds of `x` and `s`. In this way `R_k(x, u)` does not
depend on the last entries of `u`, if they are increasing and belong to `H` (`IsHomog.iff`).

If `R_0` is the satisfaction relation of `L_γ(A)` for the sentences of the language of `A^#`, then a
homogeneous set `H` that is unbounded in `γ` consists of remarkable indiscernibles
(`isRem_of_homog`). This is the argument with the partitions of finite sequences for normal
measures.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A E H N R c e e' k l m p s u u' v x x' z γ ξ : V}

/-! ### Homogeneous sets -/

/-- The set `H` is homogeneous for the sequence `R` of relations between elements of `E` and finite
sequences of ordinals. -/
def IsHomog (E R H : V) : Prop := ∀ k ξ s x, k ∈ (omega : V) → ξ ∈ H → s ∈ FinSeq ξ → x ∈ E →
  (opair x (snoc s ξ) ∈ app R k ↔ opair x s ∈ app R (succ k))

@[defn] protected theorem DP.isHomog {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsHomog (f c) (g c) (h c) := by unfold Larson2012.IsHomog; prove_def

/-- A function on a successor ordinal is the extension of its restriction by its last value. -/
theorem eq_snoc_rst {M : V} (hu : IsFunc u (succ N) M) (hN : IsOrd N) :
    u = snoc (rst u N) (app u N) := by
  have h1 : N ⊆ succ N := fun i hi => mem_succ.2 (.inl hi)
  have h2 : N ∈ succ N := mem_succ.2 (.inr rfl)
  have h3 := hu.rst h1
  refine hu.isFn.ext (isFunc_snoc h3 (hu.app_mem h2)).isFn fun i hi => ?_
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem h3 (hu.app_mem h2) hi, hu.app_rst h1 hi]
  · rw [app_snoc_last h3 (hu.app_mem h2)]

/-- **The values on increasing sequences from a homogeneous set.** If two finite sequences of
ordinals of the same length agree below `l`, and from `l` on their entries belong to the homogeneous
set `H` and are larger than all entries before them, then they have the same relations `R_k`. -/
theorem IsHomog.iff (h : IsHomog E R H) (hx : x ∈ E) (hl : IsOrd l) (hN : N ∈ (omega : V)) :
    ∀ k u u', k ∈ (omega : V) → IsFunc u N γ → IsFunc u' N γ →
      (∀ i, i ∈ N → i ∈ l → app u i = app u' i) →
      (∀ i, i ∈ N → i ∉ l → app u i ∈ H ∧ ∀ j, j ∈ i → app u j ∈ app u i) →
      (∀ i, i ∈ N → i ∉ l → app u' i ∈ H ∧ ∀ j, j ∈ i → app u' j ∈ app u' i) →
      (opair x u ∈ app R k ↔ opair x u' ∈ app R k) := by
  refine omega_induction (P := fun N => ∀ k u u', k ∈ (omega : V) → IsFunc u N γ → IsFunc u' N γ →
      (∀ i, i ∈ N → i ∈ l → app u i = app u' i) →
      (∀ i, i ∈ N → i ∉ l → app u i ∈ H ∧ ∀ j, j ∈ i → app u j ∈ app u i) →
      (∀ i, i ∈ N → i ∉ l → app u' i ∈ H ∧ ∀ j, j ∈ i → app u' j ∈ app u' i) →
      (opair x u ∈ app R k ↔ opair x u' ∈ app R k)) (by prove_def)
    (fun k u u' _ hu hu' _ _ _ => ?_) (fun N hN ih k u u' hk hu hu' h1 h2 h3 => ?_) hN
  · rw [hu.isFn.ext hu'.isFn fun i hi => (notMem_empty _ hi).elim]
  · have hNO := isOrd_of_mem_omega hN
    have hs : N ∈ succ N := mem_succ.2 (.inr rfl)
    have hsub : N ⊆ succ N := fun i hi => mem_succ.2 (.inl hi)
    by_cases hNl : N ∈ l
    · rw [hu.isFn.ext hu'.isFn fun i hi => h1 i hi <| (mem_succ.1 hi).elim (hl.1 _ hNl i) (· ▸ hNl)]
    · -- the last entry is removed
      have hr : ∀ {v}, IsFunc v (succ N) γ → (∀ i, i ∈ succ N → i ∉ l →
          app v i ∈ H ∧ ∀ j, j ∈ i → app v j ∈ app v i) →
          (opair x v ∈ app R k ↔ opair x (rst v N) ∈ app R (succ k)) := fun {v} hv h4 => by
        have h5 := h4 N hs hNl
        conv_lhs => rw [eq_snoc_rst hv hNO]
        refine h k _ _ x hk h5.1 (mem_FinSeq.2 ⟨N, hN, (hv.rst hsub).isFn.isFunc fun i hi => ?_⟩) hx
        rw [hv.app_rst hsub hi]; exact h5.2 i hi
      have hr' : ∀ {v}, IsFunc v (succ N) γ → (∀ i, i ∈ succ N → i ∉ l →
          app v i ∈ H ∧ ∀ j, j ∈ i → app v j ∈ app v i) → ∀ i, i ∈ N → i ∉ l →
          app (rst v N) i ∈ H ∧ ∀ j, j ∈ i → app (rst v N) j ∈ app (rst v N) i :=
        fun {v} hv h4 i hi hil => by
          rw [hv.app_rst hsub hi]
          exact ⟨(h4 i (hsub i hi) hil).1, fun j hj => by
            rw [hv.app_rst hsub (hNO.1 _ hi j hj)]; exact (h4 i (hsub i hi) hil).2 j hj⟩
      rw [hr hu h2, hr hu' h3]
      exact ih _ _ _ (succ_mem_omega hk) (hu.rst hsub) (hu'.rst hsub) (fun i hi hil => by
        rw [hu.app_rst hsub hi, hu'.app_rst hsub hi]; exact h1 i (hsub i hi) hil) (hr' hu h2)
          (hr' hu' h3)

/-! ### Indiscernibles for `L_γ(A)` -/

theorem succ_mem_succ_iff_of_isOrd (hN : IsOrd N) : succ x ∈ succ N ↔ x ∈ N := by
  refine ⟨fun h => ?_, fun h => mem_succ.2 ?_⟩
  · have h1 : x ∈ succ x := mem_succ.2 (.inr rfl)
    exact (mem_succ.1 h).elim (fun h => hN.1 _ h x h1) fun h => h ▸ h1
  · refine ((hN.mem h).succ.subset_iff hN).1 fun z hz => ?_
    exact (mem_succ.1 hz).elim (hN.1 _ h z) (· ▸ h)

/-- The sequence `x ⌢ e` for a finite sequence `e` of length `N`. -/
theorem exists_cons {M : V} (hN : N ∈ (omega : V)) (he : IsFunc e N M) (hx : x ∈ M) :
    ∃ u, IsFunc u (succ N) M ∧ app u ∅ = x ∧ ∀ i, i ∈ N → app u (succ i) = app e i := by
  obtain ⟨u, hu, h⟩ := exists_fn_of_mem_omega (N := succ N)
    (R := fun j y => (j = ∅ ∧ y = x) ∨ ∃ i, i ∈ N ∧ j = succ i ∧ y = app e i) (succ_mem_omega hN)
    fun j hj => by
      rcases omega_cases (isOrd_omega.1 _ (succ_mem_omega hN) j hj) with rfl | ⟨i, hi, rfl⟩
      · exact ⟨x, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, .inr ⟨i, (succ_mem_succ_iff_of_isOrd (isOrd_of_mem_omega hN)).1 hj,
          rfl, rfl⟩⟩
  have hs : ∀ i, i ∈ N → app u (succ i) = app e i := fun i hi => by
    rcases h (succ i) ((succ_mem_succ_iff_of_isOrd (isOrd_of_mem_omega hN)).2 hi) with
      ⟨h1, -⟩ | ⟨i', -, h1, h2⟩
    · exact (notMem_empty i (h1 ▸ mem_succ.2 (.inr rfl))).elim
    · rw [h2, succ_inj h1]
  have h0 : app u ∅ = x := by
    rcases h ∅ (empty_mem_succ_ord (isOrd_of_mem_omega hN)) with ⟨-, h1⟩ | ⟨i', -, h1, -⟩
    · exact h1
    · exact (notMem_empty i' (h1 ▸ mem_succ.2 (.inr rfl))).elim
  refine ⟨u, hu.isFunc fun j hj => ?_, h0, hs⟩
  rcases h j hj with ⟨-, h1⟩ | ⟨i, hi, -, h1⟩
  · exact h1 ▸ hx
  · exact h1 ▸ he.app_mem hi

/-- The assignment for a sequence of constants whose last entry is a natural number. -/
theorem interp_snoc_num {M : V} (hp : p ∈ FinSeq M) (hm : m ∈ M) (hs : interp e p ∈ FinSeq N)
    (hem : app e m ∈ N) (hmω : m ∈ (omega : V)) :
    interp e (snoc p m) = snoc (interp e p) (app e m) := by
  have hd := dom_snoc hp hm
  have hdi : dom (interp e p) = dom p := (isFn_interp e p).dom_eq
  have h0 : IsFn (snoc (interp e p) (app e m)) (dom (snoc p m)) := by
    rw [hd, ← hdi, ← dom_snoc hs hem]
    exact (mem_FinSeq_dom (snoc_mem_FinSeq hs hem)).2.isFn
  refine (isFn_interp e _).ext h0 fun i hi => ?_
  rw [hd] at hi
  rcases mem_succ.1 hi with h | rfl
  · have h1 := app_snoc hp hm h
    rw [app_snoc hs hem (hdi.symm ▸ h)]
    by_cases h2 : app p i ∈ (omega : V)
    · rw [app_interp_omega (hd.symm ▸ hi) (h1.symm ▸ h2), app_interp_omega h h2, h1]
    · rw [app_interp_real (hd.symm ▸ hi) (h1.symm ▸ h2), app_interp_real h h2, h1]
  · have h1 := app_snoc_dom hp hm
    rw [app_interp_omega (hd.symm ▸ hi) (h1.symm ▸ hmω), h1, ← hdi, app_snoc_dom hs hem]

/-- The constants of a sentence can be renumbered: there is a sequence `p'` of constants such that
the assignment of `x ⌢ e` for `p'` is the assignment of `e` for `p`, followed by `x`. -/
theorem exists_interp_cons (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) : ∃ p', p' ∈ FinSeq (A ∪ succ N) ∧ ∀ f v x, IsFunc f N γ →
      x ∈ γ → app v ∅ = x → (∀ i, i ∈ N → app v (succ i) = app f i) →
        interp v p' = snoc (interp f p) x := by
  obtain ⟨hl, hpf⟩ := mem_FinSeq_dom hp
  have hNO := isOrd_of_mem_omega hN
  obtain ⟨q, hq, h1⟩ := exists_fn_of_mem_omega (R := fun j y =>
    (app p j ∈ (omega : V) ∧ y = succ (app p j)) ∨ (app p j ∉ (omega : V) ∧ y = app p j)) hl
    fun j _ => by
      by_cases h : app p j ∈ (omega : V)
      exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨h, rfl⟩⟩]
  have hval : ∀ {j}, j ∈ dom p → app p j ∈ (omega : V) → app p j ∈ N := fun {j} hj h =>
    (mem_union.1 (hpf.app_mem hj)).resolve_left fun h' => hA _ h' h
  have hqF : IsFunc q (dom p) (A ∪ succ N) := hq.isFunc fun j hj => by
    rcases h1 j hj with ⟨h, h2⟩ | ⟨h, h2⟩
    · rw [h2]
      exact mem_union.2 (.inr ((succ_mem_succ_iff_of_isOrd hNO).2 (hval hj h)))
    · rw [h2]
      exact mem_union.2 (.inl ((mem_union.1 (hpf.app_mem hj)).resolve_right fun h' =>
        h (mem_omega_subset hN _ h')))
  have hqm := mem_FinSeq_of_isFunc hl hqF
  have h0 : ∅ ∈ A ∪ succ N := mem_union.2 (.inr (empty_mem_succ_ord hNO))
  refine ⟨snoc q ∅, snoc_mem_FinSeq hqm h0, fun f v x hf hx hv0 hvs => ?_⟩
  have h2 : interp v q = interp f p := by
    have h3 : IsFn (interp v q) (dom p) := hqF.dom_eq ▸ isFn_interp v q
    refine h3.ext (isFn_interp f p) fun j hj => ?_
    have hj' : j ∈ dom q := hqF.dom_eq.symm ▸ hj
    rcases h1 j hj with ⟨h, h2⟩ | ⟨h, h2⟩
    · rw [app_interp_omega hj' (h2 ▸ succ_mem_omega h), app_interp_omega hj h, h2,
        hvs _ (hval hj h)]
    · rw [app_interp_real hj' (h2 ▸ h), app_interp_real hj h, h2]
  have h3 : interp f p ∈ FinSeq (A ∪ γ) := interp_mem hA hN hf hp
  rw [interp_snoc_num hqm h0 (h2 ▸ h3) (hv0 ▸ mem_union.2 (.inr hx)) empty_mem_omega, h2, hv0]

/-- For each formula there is a formula that says that the element that it defines belongs to a
given set. -/
theorem exists_defBy_mem_code {d : V} (hd : d ∈ Vs (omega : V)) (hl : l ∈ (omega : V)) :
    ∃ d', d' ∈ Vs (omega : V) ∧ ∀ M q x y, q ∈ FinSeq M → x ∈ M → dom q = l → DefBy M d q y →
      (snoc q x ∈ Sat M d' ↔ y ∈ x) := by
  have hl1 := succ_mem_omega hl
  have hf : IsFunc (lam l fun i => i) l (succ l) :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)
  obtain ⟨e, he, h1⟩ := exists_rename_snoc hd hl hl1 hf
  refine ⟨cEx (cAnd e (cMem (succ l) l)), cEx_mem (cAnd_mem he (cMem_mem
    (mem_Vs_omega_of_mem_omega hl1) (mem_Vs_omega_of_mem_omega hl))),
    fun M q x y hq hx hdq hy => ?_⟩
  have hqx := snoc_mem_FinSeq hq hx
  have hdx : dom (snoc q x) = succ l := by rw [dom_snoc hq hx, hdq]
  rw [mem_Sat_cEx hqx]
  have key : ∀ z, z ∈ M → (snoc (snoc q x) z ∈ Sat M (cAnd e (cMem (succ l) l)) ↔
      z = y ∧ z ∈ x) := fun z hz => by
    have h4 : app (snoc (snoc q x) z) l = x := by
      rw [app_snoc hqx hz (hdx.symm ▸ mem_succ.2 (.inr rfl)), ← hdq, app_snoc_dom hq hx]
    have h5 : app (snoc (snoc q x) z) (succ l) = z := by rw [← hdx, app_snoc_dom hqx hz]
    rw [mem_Sat_cAnd (snoc_mem_FinSeq hqx hz), mem_Sat_cMem (snoc_mem_FinSeq hqx hz), h4, h5,
      ← h1 _ _ _ z hq hqx hz hdq hdx fun i hi => by
        rw [app_lam hi, app_snoc hq hx (hdq.symm ▸ hi)], hy.2 z hz]
  exact ⟨fun ⟨z, hz, h'⟩ => by obtain ⟨rfl, h6⟩ := (key z hz).1 h'; exact h6,
    fun h' => ⟨y, hy.1, (key y hy.1).2 ⟨rfl, h'⟩⟩⟩

/-- The satisfaction relation of `L_γ(A)`: the pairs of a sentence of the language of `A^#` and a
finite sequence of ordinals below `γ` that satisfies it. -/
noncomputable def satRel (A γ : V) : V := sep (prod (sentences A) (FinSeq γ)) fun w =>
  interp (psnd w) (psnd (pfst w)) ∈ Sat (Lv A γ) (pfst (pfst w))

@[defn] protected theorem DT.satRel {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => satRel (f c) (g c) := by unfold Larson2012.satRel; prove_def

theorem opair_mem_satRel (hN : N ∈ (omega : V)) (hu : IsFunc u N γ) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) :
    opair (opair c p) u ∈ satRel A γ ↔ interp u p ∈ Sat (Lv A γ) c := by
  rw [satRel, mem_sep (by prove_def), pfst_opair, psnd_opair, pfst_opair, psnd_opair]
  exact and_iff_right (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hc, FinSeq_mono (fun z hz =>
    mem_union.2 ((mem_union.1 hz).imp id (mem_omega_subset hN z))) _ hp⟩,
      mem_FinSeq_of_isFunc hN hu⟩)

/-- **Remarkable indiscernibles from a homogeneous set.** If the relation `R_0` is the satisfaction
relation of `L_γ(A)` for the sentences of the language of `A^#` and `H` is an unbounded subset of
`γ` that is homogeneous for `R`, then `H` consists of remarkable indiscernibles for `L_γ(A)`.

For remarkability, the statement that a formula defines `x` from `e` is a relation between a
sentence and the sequence `x ⌢ e`. If `x < e(m)`, the entries `e(m), e(m+1), …` of this sequence can
be replaced by other elements of `H` that are larger than `x`. -/
theorem isRem_of_homog (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hγ : IsOrd γ) (hH : H ⊆ γ)
    (hu : ∀ ξ, ξ ∈ γ → ∃ ι, ι ∈ H ∧ ξ ∈ ι) (h : IsHomog (sentences A) R H)
    (hR0 : app R ∅ = satRel A γ) : IsRem A γ H := by
  have hR : ∀ N u c p, N ∈ (omega : V) → IsFunc u N γ → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      (opair (opair c p) u ∈ app R ∅ ↔ interp u p ∈ Sat (Lv A γ) c) := fun N u c p hN hu hc hp =>
    hR0 ▸ opair_mem_satRel hN hu hc hp
  have hsen : ∀ {N c p : V}, N ∈ (omega : V) → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      opair c p ∈ sentences A := fun hN hc hp => opair_mem_prod.2 ⟨hc, FinSeq_mono (fun z hz =>
        mem_union.2 ((mem_union.1 hz).imp id (mem_omega_subset hN z))) _ hp⟩
  have hind : ∀ N e e' c p, N ∈ (omega : V) → IsIncr e N H → IsIncr e' N H →
      c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      (interp e p ∈ Sat (Lv A γ) c ↔ interp e' p ∈ Sat (Lv A γ) c) := by
    intro N e e' c p hN he he' hc hp
    have h1 := (he.mono hH).1
    have h2 := (he'.mono hH).1
    rw [← hR N e c p hN h1 hc hp, ← hR N e' c p hN h2 hc hp]
    exact h.iff (hsen hN hc hp) isOrd_empty hN _ _ _ empty_mem_omega h1 h2
      (fun i _ hi => (notMem_empty _ hi).elim)
      (fun i hi _ => ⟨he.1.app_mem hi, fun j => he.2 j i hi⟩)
      fun i hi _ => ⟨he'.1.app_mem hi, fun j => he'.2 j i hi⟩
  -- a definition is preserved if the element is below the first entry that is changed
  have hdef : ∀ N m e e' c p x x', N ∈ (omega : V) → m ∈ N → IsIncr e N H → IsIncr e' N H →
      (∀ i, i ∈ m → app e i = app e' i) → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      DefBy (Lv A γ) c (interp e p) x → DefBy (Lv A γ) c (interp e' p) x' → x ∈ app e m →
      x ∈ app e' m → x = x' := by
    intro N m e e' c p x x' hN hm he he' hee hc hp hx hx' hxm hxm'
    have hNO := isOrd_of_mem_omega hN
    have hmO := hNO.mem hm
    have h1 := (he.mono hH).1
    have h2 := (he'.mono hH).1
    have hxγ : x ∈ γ := hγ.1 _ (h1.app_mem hm) x hxm
    obtain ⟨u, hu, hu0, hus⟩ := exists_cons hN h1 hxγ
    obtain ⟨u', hu', hu0', hus'⟩ := exists_cons hN h2 hxγ
    -- the sentence for the longer sequence
    obtain ⟨p', hp', hpp⟩ := exists_interp_cons (γ := γ) hA hN hp
    have key : ∀ {f v}, IsIncr f N H → app v ∅ = x →
        (∀ i, i ∈ N → app v (succ i) = app f i) → x ∈ app f m →
        ∀ i, i ∈ succ N → i ∉ succ m → app v i ∈ H ∧ ∀ j, j ∈ i → app v j ∈ app v i := by
      intro f v hf hv0 hvs hxf i hi him
      rcases omega_cases (mem_omega_subset (succ_mem_omega hN) i hi) with rfl | ⟨k, hk, rfl⟩
      · exact (him (empty_mem_succ_ord hmO)).elim
      have hkN := (succ_mem_succ_iff_of_isOrd hNO).1 hi
      have hkO := isOrd_of_mem_omega hk
      have hmk : m ⊆ k := (hkO.not_mem_iff hmO).1 fun h' =>
        him ((succ_mem_succ_iff_of_isOrd hmO).2 h')
      have hOf : IsOrd (app f k) := hγ.mem (hH _ (hf.1.app_mem hkN))
      rw [hvs k hkN]
      refine ⟨hf.1.app_mem hkN, fun j hj => ?_⟩
      rcases omega_cases (mem_omega_subset (succ_mem_omega hk) j hj) with rfl | ⟨j, -, rfl⟩
      · rw [hv0]
        rcases (hmO.subset_iff hkO).1 hmk with h' | rfl
        exacts [hOf.1 _ (hf.2 m k hkN h') x hxf, hxf]
      · have hjk := (succ_mem_succ_iff_of_isOrd hkO).1 hj
        rw [hvs j (hNO.1 _ hkN j hjk)]
        exact hf.2 j k hkN hjk
    have h3 := h.iff (hsen (succ_mem_omega hN) hc hp') hmO.succ (succ_mem_omega hN) _ _ _
      empty_mem_omega hu hu' (fun i hi him => by
        rcases omega_cases (mem_omega_subset (succ_mem_omega hN) i hi) with rfl | ⟨k, hk, rfl⟩
        · rw [hu0, hu0']
        · rw [hus k ((succ_mem_succ_iff_of_isOrd hNO).1 hi),
            hus' k ((succ_mem_succ_iff_of_isOrd hNO).1 hi)]
          exact hee k ((succ_mem_succ_iff_of_isOrd hmO).1 him)) (key he hu0 hus hxm)
        (key he' hu0' hus' hxm')
    rw [hR _ u c p' (succ_mem_omega hN) hu hc hp', hR _ u' c p' (succ_mem_omega hN) hu' hc hp',
      hpp e u x h1 hxγ hu0 hus, hpp e' u' x h2 hxγ hu0' hus'] at h3
    exact (hx'.2 x hx.1).1 (h3.1 ((hx.2 x hx.1).2 rfl))
  refine ⟨hH, hu, hind, fun N m e e' c p x x' hN hm he he' hee hc hp hx hx' hxm => ?_⟩
  -- the elements that the formula defines are on the same side of the entry with the number `m`
  have hxm' : x' ∈ app e' m := by
    obtain ⟨d', hd', h1⟩ := exists_defBy_mem_code hc (mem_FinSeq_dom hp).1
    have hmω := mem_omega_subset hN m hm
    have hmA : m ∈ A ∪ N := mem_union.2 (.inr hm)
    have h2 : ∀ {f y}, IsIncr f N H → DefBy (Lv A γ) c (interp f p) y →
        (interp f (snoc p m) ∈ Sat (Lv A γ) d' ↔ y ∈ app f m) := fun {f y} hf hy => by
      have hM : A ∪ H ⊆ Lv A γ := fun z hz => (mem_union.1 hz).elim
        (isTrans_Lv A γ _ (self_mem_Lv A γ) z) fun h' => ord_subset_Lv A hγ _ (hH _ h')
      have h3 := FinSeq_mono hM _ (interp_mem hA hN hf.1 hp)
      have h4 : app f m ∈ Lv A γ := ord_subset_Lv A hγ _ (hH _ (hf.1.app_mem hm))
      rw [interp_snoc_num hp hmA h3 h4 hmω]
      exact h1 _ _ _ y h3 h4 (isFn_interp f p).dom_eq hy
    exact (h2 he' hx').1 ((hind N e e' d' _ hN he he' hd' (snoc_mem_FinSeq hp hmA)).1
      ((h2 he hx).2 hxm))
  have hO : IsOrd (app e m) := hγ.mem (hH _ (he.1.app_mem hm))
  have hO' : IsOrd (app e' m) := hγ.mem (hH _ (he'.1.app_mem hm))
  by_cases hle : app e m ⊆ app e' m
  · exact hdef N m e e' c p x x' hN hm he he' hee hc hp hx hx' hxm (hle x hxm)
  · have hlt : app e' m ∈ app e m := by_contra fun h' => hle ((hO'.not_mem_iff hO).1 h')
    exact (hdef N m e' e c p x' x hN hm he' he (fun i hi => (hee i hi).symm) hc hp hx' hx hxm'
      (hO.1 _ hlt x' hxm')).symm

end Larson2012
