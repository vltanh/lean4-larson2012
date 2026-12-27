module

public import Larson2012.Sharps.Defs
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.SetTheory.ElementaryCorrespondence
public import SetModel.Determinacy.PartitionMeasures
public import SetModel.Suslin.OrdinalDeterminacy

/-!
# Increasing sequences of ordinals and assignments (Section 7)

* `exists_isIncr`, `IsIncr.exists_extend`: a set of ordinals has an increasing sequence of each
  finite length that its order type allows, and shorter sequences can be extended.
* `interp_mem`, `interp_congr`, `interp_snoc`, `interp_snoc_num`: the assignment `interp e p` that a
  finite sequence `p` of constants gives under an increasing sequence `e`.
* `exists_defBy_mem_code`: a formula says that the element that another formula defines belongs to a
  given set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A M N S T e e' i j l m p x ι : V}

/-! ### Increasing sequences -/

theorem IsIncr.mono (h : IsIncr e N S) (hST : S ⊆ T) : IsIncr e N T :=
  ⟨h.1.isFn.isFunc fun _ ha => hST _ (h.1.app_mem ha), h.2⟩

/-- An increasing sequence preserves the order of the indices in both directions. -/
theorem IsIncr.mem_iff (hN : IsOrd N) (he : IsIncr e N S) (hi : i ∈ N) (hj : j ∈ N) :
    app e i ∈ app e j ↔ i ∈ j := by
  refine ⟨fun h => ?_, he.2 i j hj⟩
  rcases (hN.mem hi).trichotomy (hN.mem hj) with h1 | rfl | h1
  · exact h1
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (he.2 j i hi h1)).elim

/-- The increasing enumeration of an initial segment of a set of ordinals. -/
theorem exists_isIncr (hS : ∀ a, a ∈ S → IsOrd a) (hNO : IsOrd N) (hN : N ⊆ ot S) :
    ∃ e, IsIncr e N S ∧ ∀ i, i ∈ N → col S (app e i) = i := by
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun ξ a => a ∈ S ∧ col S a = ξ) N
    (fun ξ hξ => by
      obtain ⟨a, ha, h1⟩ := mem_ot.1 (hN ξ hξ)
      exact ⟨a, ha, h1.symm⟩)
    fun _ _ a b h1 h2 => col_inj_ot hS h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine ⟨g, ⟨hg.isFunc fun i hi => (h1 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h1 i hi).2⟩
  have hi : i ∈ N := hNO.1 _ hj _ hij
  rw [← col_mem_col_iff_ot hS (h1 i hi).1, (h1 i hi).2, (h1 j hj).2]
  exact hij

/-- An element of a set of ordinals whose order type is a limit is below another element. -/
theorem exists_mem_above (hS : ∀ a, a ∈ S → IsOrd a) (hl : IsLim (ot S)) (hι : ι ∈ S) :
    ∃ ι', ι' ∈ S ∧ ι ∈ ι' ∧ col S ι' = succ (col S ι) := by
  obtain ⟨ι', h1, h2⟩ := mem_ot.1 (hl.2.2 _ (col_mem_ot hι))
  exact ⟨ι', h1, (col_mem_col_iff_ot hS hι).1 (h2 ▸ mem_succ.2 (.inr rfl)), h2.symm⟩

/-- A nonempty set of ordinals without a largest element has a limit ordinal as its order type. -/
theorem isLim_ot (hS : ∀ a, a ∈ S → IsOrd a) (h0 : ∃ a, a ∈ S)
    (h1 : ∀ a, a ∈ S → ∃ b, b ∈ S ∧ a ∈ b) : IsLim (ot S) := by
  obtain ⟨a, ha⟩ := h0
  refine ⟨isOrd_ot hS, ⟨_, col_mem_ot ha⟩, fun ξ hξ => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_ot.1 hξ
  obtain ⟨b, hb, hab⟩ := h1 a ha
  have hbO : IsOrd (col S b) := (hS b hb).col.1
  exact (hS a ha).col.1.succ.mem_of_subset_of_mem (isOrd_ot hS) (β := col S b) (fun z hz =>
    (mem_succ.1 hz).elim (hbO.1 _ ((col_mem_col_iff_ot hS ha).2 hab) z)
      fun h => h ▸ (col_mem_col_iff_ot hS ha).2 hab) (col_mem_ot hb)

/-- A finite increasing sequence from a set of ordinals with a limit order type is bounded in the
set. -/
theorem IsIncr.exists_above (hS : ∀ a, a ∈ S → IsOrd a) (hl : IsLim (ot S)) (hN : N ∈ (omega : V))
    (he : IsIncr e N S) : ∃ ι, ι ∈ S ∧ ∀ i, i ∈ N → app e i ∈ ι := by
  rcases omega_cases hN with rfl | ⟨k, hk, rfl⟩
  · obtain ⟨ξ, hξ⟩ := hl.2.1
    obtain ⟨a, ha, -⟩ := mem_ot.1 hξ
    exact ⟨a, ha, fun i hi => (notMem_empty _ hi).elim⟩
  · have hk' : k ∈ succ k := mem_succ.2 (.inr rfl)
    obtain ⟨ι, hι, h1, -⟩ := exists_mem_above hS hl (he.1.app_mem hk')
    refine ⟨ι, hι, fun i hi => ?_⟩
    rcases mem_succ.1 hi with hi | rfl
    · exact (hS ι hι).1 _ h1 _ (he.2 i k hk' hi)
    · exact h1

/-- An increasing sequence can be extended by a larger element. -/
theorem IsIncr.snoc_of (hN : N ∈ (omega : V)) (he : IsIncr e N S) (hι : ι ∈ S)
    (h : ∀ i, i ∈ N → app e i ∈ ι) : IsIncr (snoc e ι) (succ N) S := by
  refine ⟨isFunc_snoc he.1 hι, fun i j hj hij => ?_⟩
  rcases mem_succ.1 hj with hj | rfl
  · rw [app_snoc_of_mem he.1 hι hj,
      app_snoc_of_mem he.1 hι ((isOrd_of_mem_omega hN).1 _ hj _ hij)]
    exact he.2 i j hj hij
  · rw [app_snoc_last he.1 hι, app_snoc_of_mem he.1 hι hij]; exact h i hij

/-- An increasing sequence of length `m ≤ N < ω` from a set of ordinals with a limit order type has
an increasing extension of length `N`. -/
theorem IsIncr.exists_extend (hS : ∀ a, a ∈ S → IsOrd a) (hl : IsLim (ot S)) (hm : m ∈ (omega : V))
    (he : IsIncr e m S) (hN : N ∈ (omega : V)) (hmN : m ⊆ N) :
    ∃ e', IsIncr e' N S ∧ ∀ i, i ∈ m → app e' i = app e i := by
  refine omega_induction (P := fun N => m ⊆ N → ∃ e', IsIncr e' N S ∧
    ∀ i, i ∈ m → app e' i = app e i) (by prove_def) (fun h => ?_) (fun k hk ih h => ?_) hN hmN
  · obtain rfl : m = ∅ := eq_empty_iff.2 fun z hz => notMem_empty _ (h z hz)
    exact ⟨e, he, fun i hi => rfl⟩
  · rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega (succ_mem_omega hk))
      with h1 | h1
    · obtain ⟨e', h2, h3⟩ := ih fun z hz => by
        rcases mem_succ.1 h1 with h1 | rfl
        exacts [(isOrd_of_mem_omega hk).1 _ h1 z hz, hz]
      obtain ⟨ι, hι, h4⟩ := h2.exists_above hS hl hk
      refine ⟨_, h2.snoc_of hk hι h4, fun i hi => ?_⟩
      have h5 : i ∈ k := by
        rcases mem_succ.1 h1 with h1 | rfl
        exacts [(isOrd_of_mem_omega hk).1 _ h1 i hi, hi]
      rw [app_snoc_of_mem h2.1 hι h5, h3 i hi]
    · obtain rfl := Subset.antisymm h h1
      exact ⟨e, he, fun i hi => rfl⟩

/-- The restriction of an increasing finite sequence. -/
theorem IsIncr.rst_of (hN : IsOrd N) (he : IsIncr e N S) (hm : m ∈ N ∨ m = N) :
    IsIncr (rst e m) m S ∧ ∀ i, i ∈ m → app (rst e m) i = app e i := by
  have h1 : m ⊆ N := hm.elim (hN.1 m) fun h => h ▸ Subset.refl _
  have hmO : IsOrd m := hm.elim hN.mem fun h => h ▸ hN
  have h2 : ∀ i, i ∈ m → app (rst e m) i = app e i := fun i hi => he.1.app_rst h1 hi
  refine ⟨⟨he.1.rst h1, fun i j hj hij => ?_⟩, h2⟩
  rw [h2 i (hmO.1 _ hj _ hij), h2 j hj]
  exact he.2 i j (h1 _ hj) hij

/-! ### Assignments -/

theorem app_interp_omega {i : V} (hi : i ∈ dom p) (h : app p i ∈ (omega : V)) :
    app (interp e p) i = app e (app p i) := by rw [interp, app_lam hi, cases_pos h]

theorem app_interp_real {i : V} (hi : i ∈ dom p) (h : app p i ∉ (omega : V)) :
    app (interp e p) i = app p i := by rw [interp, app_lam hi, cases_neg h]

theorem isFn_interp (e p : V) : IsFn (interp e p) (dom p) := isFn_lam _

/-- The values of the assignment are elements of `A` and of `S`. -/
theorem interp_mem (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V)) (he : IsFunc e N S)
    (hp : p ∈ FinSeq (A ∪ N)) : interp e p ∈ FinSeq (A ∪ S) := by
  obtain ⟨k, hk, hp⟩ := mem_FinSeq.1 hp
  have hd := hp.dom_eq
  refine mem_FinSeq.2 ⟨k, hk, (hd ▸ isFn_interp e p).isFunc fun i hi => ?_⟩
  have hi' : i ∈ dom p := hd ▸ hi
  have h1 := mem_union.1 (hp.app_mem hi)
  by_cases h : app p i ∈ (omega : V)
  · rw [app_interp_omega hi' h]
    exact mem_union.2 (.inr (he.app_mem
      (h1.resolve_left fun h2 => hA _ h2 h)))
  · rw [app_interp_real hi' h]
    exact mem_union.2 (.inl (h1.resolve_right fun h2 => h (mem_omega_subset hN _ h2)))

/-- The assignment depends only on the values for the numbers that occur in the sequence of the
constants. -/
theorem interp_congr (hN : N ∈ (omega : V)) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) (h : ∀ i, i ∈ N → app e i = app e' i) : interp e p = interp e' p := by
  refine (isFn_interp e p).ext (isFn_interp e' p) fun i hi => ?_
  rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h1 | h1
  · rw [app_interp_real hi (hA _ h1), app_interp_real hi (hA _ h1)]
  · have h2 := mem_omega_subset hN _ h1
    rw [app_interp_omega hi h2, app_interp_omega hi h2, h _ h1]

/-- A finite sequence of elements of `A` and natural numbers has entries in `A ∪ N` for some
`N < ω`. -/
theorem exists_mem_FinSeq_union (hp : p ∈ FinSeq (A ∪ omega)) :
    ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N) := by
  refine FinSeq_induction (Q := fun p => ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N))
    ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s x hx ⟨N, hN, hs⟩ => ?_) hp
  rcases mem_union.1 hx with hx | hx
  · exact ⟨N, hN, snoc_mem_FinSeq hs (mem_union.2 (.inl hx))⟩
  · have hO := isOrd_omega (V := V)
    refine ⟨N ∪ succ x, hO.union_mem hN (succ_mem_omega hx), snoc_mem_FinSeq
      (FinSeq_mono (fun z hz => ?_) _ hs) (by simp)⟩
    rcases mem_union.1 hz with hz | hz <;> simp [hz]

/-- The assignment for a sequence of constants whose last entry is an element of `A`. -/
theorem interp_snoc (hp : p ∈ FinSeq M) (hx : x ∈ M) (hs : interp e p ∈ FinSeq M)
    (hxω : x ∉ (omega : V)) : interp e (snoc p x) = snoc (interp e p) x := by
  have hd := dom_snoc hp hx
  have hdi : dom (interp e p) = dom p := (isFn_interp e p).dom_eq
  have h0 : IsFn (snoc (interp e p) x) (dom (snoc p x)) := by
    rw [hd, ← hdi, ← dom_snoc hs hx]
    exact (mem_FinSeq_dom (snoc_mem_FinSeq hs hx)).2.isFn
  refine (isFn_interp e _).ext h0 fun i hi => ?_
  rw [hd] at hi
  rcases mem_succ.1 hi with h | rfl
  · have h1 := app_snoc hp hx h
    rw [app_snoc hs hx (hdi.symm ▸ h)]
    by_cases h2 : app p i ∈ (omega : V)
    · rw [app_interp_omega (hd.symm ▸ hi) (h1.symm ▸ h2), app_interp_omega h h2, h1]
    · rw [app_interp_real (hd.symm ▸ hi) (h1.symm ▸ h2), app_interp_real h h2, h1]
  · have h1 := app_snoc_dom hp hx
    rw [app_interp_real (hd.symm ▸ hi) (h1.symm ▸ hxω), h1, ← hdi, app_snoc_dom hs hx]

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

/-! ### Defined elements -/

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

end Larson2012
