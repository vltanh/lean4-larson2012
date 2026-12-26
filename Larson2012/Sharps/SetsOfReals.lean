module

public import Larson2012.Sharps.Frames

/-!
# The sets of `L(A)` and the theory `A^#` (Section 7)

Every subset of `A` in `L(A)` is an element of a model `Γ(B, α)`, where it is defined by a formula
from elements of `A` and indiscernibles. The theory `B` decides which elements of `A` belong to it
(`IsEMTheory.exists_sentence`).

For the coding of sentences by reals, the codes of the sentences `(c, p⌢x)` depend continuously on
the real `x` (`exists_isCts_decode`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A B X M e p x : V}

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

/-- **Every subset of `A` in `L(A)` is definable from the theory of the indiscernibles and a finite
sequence of constants.** The set belongs to a model `Γ(B, α)`, where a formula defines it from
elements of `A` and indiscernibles. -/
theorem IsEMTheory.exists_sentence (hB : IsEMTheory A B) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hX : InL A X) : ∃ c p, c ∈ Vs (omega : V) ∧ p ∈ FinSeq (A ∪ omega) ∧
      ∀ x, x ∈ A → (x ∈ X ↔ opair c (snoc p x) ∈ B) := by
  obtain ⟨γ, hγ, hXγ⟩ := hX
  obtain ⟨β, I, h, h1⟩ := hB.2 γ hγ
  have hXβ : X ∈ Lv A β := Lv_mono (h1 ▸ ot_subset_ord h.isOrd h.subset) _ hXγ
  have hAβ : A ⊆ Lv A β := isTrans_Lv A β _ (self_mem_Lv A β)
  obtain ⟨d, s, hd, hs, h2⟩ := h.exists_defBy hA hXβ
  obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA h.isOrd_mem hs
  have hNω := mem_omega_subset hN
  have hpω : p ∈ FinSeq (A ∪ omega) := FinSeq_mono (fun z hz => mem_union.2
    ((mem_union.1 hz).imp id (hNω z))) _ hp
  have hl : dom p ∈ (omega : V) := (mem_FinSeq_dom hp).1
  have hdi : dom (interp e p) = dom p := (isFn_interp e p).dom_eq
  have hf : IsFunc (lam (dom p) fun i => i) (dom p) (succ (dom p)) :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)
  obtain ⟨d', hd', h3⟩ := exists_rename_snoc hd hl (succ_mem_omega hl) hf
  have hl1 := succ_mem_omega hl
  refine ⟨cEx (cAnd d' (cMem (dom p) (succ (dom p)))), p, cEx_mem (cAnd_mem hd' (cMem_mem
    (mem_Vs_omega_of_mem_omega hl) (mem_Vs_omega_of_mem_omega hl1))), hpω, fun x hx => ?_⟩
  have hsM : interp e p ∈ FinSeq (Lv A β) := FinSeq_mono (fun z hz => (mem_union.1 hz).elim
    (hAβ z) fun h' => ord_subset_Lv A h.isOrd _ (h.subset _ h')) _ hs
  have hxM := hAβ x hx
  have hsx := snoc_mem_FinSeq hsM hxM
  have hdx : dom (snoc (interp e p) x) = succ (dom p) := by rw [dom_snoc hsM hxM, hdi]
  rw [h.theory N e _ _ hN he (cEx_mem (cAnd_mem hd' (cMem_mem (mem_Vs_omega_of_mem_omega hl)
    (mem_Vs_omega_of_mem_omega hl1)))) (snoc_mem_FinSeq hp (mem_union.2 (.inl hx)))]
  have hmp : p ∈ FinSeq (Lv A β ∪ omega) := FinSeq_mono (fun z hz => mem_union.2
    ((mem_union.1 hz).imp (hAβ z) id)) _ hpω
  rw [interp_snoc hmp (mem_union.2 (.inl hxM)) (FinSeq_mono (fun z hz => mem_union.2 (.inl hz)) _
    hsM) (hA x hx), mem_Sat_cEx hsx]
  have key : ∀ z, z ∈ Lv A β → (snoc (snoc (interp e p) x) z ∈
      Sat (Lv A β) (cAnd d' (cMem (dom p) (succ (dom p)))) ↔ z = X ∧ x ∈ z) := fun z hz => by
    have h4 : app (snoc (snoc (interp e p) x) z) (dom p) = x := by
      rw [app_snoc hsx hz (hdx.symm ▸ mem_succ.2 (.inr rfl)), ← hdi, app_snoc_dom hsM hxM]
    have h5 : app (snoc (snoc (interp e p) x) z) (succ (dom p)) = z := by
      rw [← hdx, app_snoc_dom hsx hz]
    rw [mem_Sat_cAnd (snoc_mem_FinSeq hsx hz), mem_Sat_cMem (snoc_mem_FinSeq hsx hz), h4, h5,
      ← h3 _ _ _ z hsM hsx hz hdi hdx fun i hi => by
        rw [app_lam hi, app_snoc hsM hxM (hdi.symm ▸ hi)], h2.2 z hz]
  exact ⟨fun h' => ⟨X, hXβ, (key X hXβ).2 ⟨rfl, h'⟩⟩, fun ⟨z, hz, h'⟩ => by
    obtain ⟨rfl, h6⟩ := (key z hz).1 h'; exact h6⟩

/-! ### The codes of the sentences -/

/-- There is a continuous function `G` such that the row `l` of `G(x)` is `x` and the rows below `l`
are those of a fixed real `r`. -/
theorem exists_isCts_row {l : V} (hl : l ∈ (omega : V)) : ∀ r, r ∈ Rl V → ∃ G, IsCts G ∧
    ∀ x, x ∈ Rl V → row l (app G x) = x ∧ ∀ i, i ∈ l → row i (app G x) = row i r := by
  refine omega_induction (P := fun l => ∀ r, r ∈ Rl V → ∃ G, IsCts G ∧ ∀ x, x ∈ Rl V →
    row l (app G x) = x ∧ ∀ i, i ∈ l → row i (app G x) = row i r) (by prove_def) (fun r hr => ?_)
    (fun l hl ih r hr => ?_) hl
  · refine ⟨_, isCts_jn_left hr, fun x hx => ⟨?_, fun i hi => (notMem_empty _ hi).elim⟩⟩
    rw [app_lam hx, row_empty_jn hx hr]
  · obtain ⟨G, hG, h1⟩ := ih (odd r) (odd_mem hr)
    refine ⟨_, (isCts_const (evn_mem hr)).jn hG, fun x hx => ?_⟩
    have hGx := hG.1.app_mem hx
    rw [app_lam hx, app_lam hx]
    refine ⟨by rw [row_succ_jn (evn_mem hr) hGx hl, (h1 x hx).1], fun i hi => ?_⟩
    rcases omega_cases (mem_omega_subset (succ_mem_omega hl) _ hi) with rfl | ⟨j, hj, rfl⟩
    · rw [row_empty_jn (evn_mem hr) hGx, row_empty]
    · rw [row_succ_jn (evn_mem hr) hGx hj, (h1 x hx).2 j ((mem_succ.1 hi).elim
        (fun h => (isOrd_of_mem_omega hl).1 _ h j (mem_succ.2 (.inr rfl)))
        fun h => h ▸ mem_succ.2 (.inr rfl)), row_succ r hj]

/-- The entries of a sequence of constants that are coded by the rows of a real. -/
theorem exists_row_entries (hp : p ∈ FinSeq (Rl V ∪ omega)) : ∃ r, r ∈ Rl V ∧ ∀ i, i ∈ dom p →
    cases (tg (row i r) = ∅) (tg (odd (row i r))) (odd (row i r)) = app p i := by
  obtain ⟨hd, hp⟩ := mem_FinSeq_dom hp
  obtain ⟨f, hf⟩ : ∃ f, f = lam omega fun i => cases (app p i ∈ (omega : V)) (mk ∅ (cstR (app p i)))
      (cases (i ∈ dom p) (mk (succ ∅) (app p i)) (cstR ∅)) := ⟨_, rfl⟩
  have h1 : ∀ i, i ∈ (omega : V) → app f i = cases (app p i ∈ (omega : V))
      (mk ∅ (cstR (app p i))) (cases (i ∈ dom p) (mk (succ ∅) (app p i)) (cstR ∅)) :=
    fun i hi => hf ▸ app_lam hi
  have h2 : ∀ i, i ∈ dom p → app p i ∉ (omega : V) → app p i ∈ Rl V := fun i hi h =>
    (mem_union.1 (hp.app_mem hi)).resolve_right h
  have h0 := empty_mem_omega (V := V)
  have h3 : IsFunc f omega (Rl V) := (hf ▸ isFn_lam _ : IsFn f omega).isFunc fun i hi => by
    rw [h1 i hi]
    by_cases h : app p i ∈ (omega : V)
    · rw [cases_pos h]; exact mk_mem h0 (cstR_mem h)
    rw [cases_neg h]
    by_cases h' : i ∈ dom p
    · rw [cases_pos h']; exact mk_mem (succ_mem_omega h0) (h2 i h' h)
    · rw [cases_neg h']; exact cstR_mem h0
  obtain ⟨r, hr, h4⟩ := exists_row h3
  refine ⟨r, hr, fun i hi => ?_⟩
  have hiω := mem_omega_subset hd _ hi
  rw [h4 i hiω, h1 i hiω]
  by_cases h : app p i ∈ (omega : V)
  · rw [cases_pos h, tg_mk h0 (cstR_mem h), cases_pos rfl, odd_mk h0 (cstR_mem h), tg,
      app_cstR h0]
  · rw [cases_neg h, cases_pos hi, tg_mk (succ_mem_omega h0) (h2 i hi h),
      cases_neg (succ_ne_empty _), odd_mk (succ_mem_omega h0) (h2 i hi h)]

/-- **The codes of the sentences `(c, p⌢x)` depend continuously on the real `x`.** -/
theorem exists_isCts_decode {u c : V} (hu : IsEnumHF u) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (Rl V ∪ omega)) : ∃ F, IsCts F ∧ ∀ x, x ∈ Rl V →
      decode u (app F x) = opair c (snoc p x) := by
  obtain ⟨k, hk, rfl⟩ := hu.2 c hc
  obtain ⟨r, hr, h1⟩ := exists_row_entries hp
  have hd := (mem_FinSeq_dom hp).1
  obtain ⟨G, hG, h2⟩ := exists_isCts_row hd r hr
  have h0 := empty_mem_omega (V := V)
  have hd1 := succ_mem_omega hd
  refine ⟨_, (isCts_mk hk).comp ((isCts_mk hd1).comp (hG.comp (isCts_mk (succ_mem_omega h0)))),
    fun x hx => ?_⟩
  have hx1 := mk_mem (succ_mem_omega h0) hx
  have hGx := hG.1.app_mem hx1
  have hx2 := mk_mem hd1 hGx
  have hxu : x ∈ Rl V ∪ omega := mem_union.2 (.inl hx)
  rw [app_lam hx, app_lam hx, app_lam hx, app_lam hx, app_lam hGx, app_lam hx2, decode,
    tg_mk hk hx2, odd_mk hk hx2, tg_mk hd1 hGx, odd_mk hd1 hGx]
  congr 1
  have hs := (mem_FinSeq_dom (snoc_mem_FinSeq hp hxu)).2
  rw [dom_snoc hp hxu] at hs
  refine (isFn_lam _).ext hs.isFn fun i hi => ?_
  rw [app_lam hi]
  rcases mem_succ.1 hi with h | rfl
  · rw [(h2 _ hx1).2 i h, h1 i h, app_snoc hp hxu h]
  · rw [(h2 _ hx1).1, tg_mk (succ_mem_omega h0) hx, cases_neg (succ_ne_empty _),
      odd_mk (succ_mem_omega h0) hx, app_snoc_dom hp hxu]

end Larson2012
