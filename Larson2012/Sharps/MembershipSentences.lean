module

public import Larson2012.Sharps.ModelIndiscernibles

/-!
# The relation `∈` between terms in the models of the theory (Section 7)

* `exists_memSentence`: for two terms there is a sentence that expresses in every set `M`, for every
  assignment of the constants, that the first term defines an element of the element that the second
  term defines.
* `Mem.termMem`: the relation `Mem` of the conditions `IsThy` is contained in the relation `TermMem`
  for `α = ω`.
* `IsFrame.termMem_iff`: in a model `Γ(B, α)` with the increasing enumeration `φ` of its
  indiscernibles, `TermMem A B α t t'` holds if and only if the element that `t` defines is an
  element of the element that `t'` defines.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B C D F I M N X c c' d e p q s s' t t' x y α β σ φ : V}

/-- The sentence that `Snt` gives for the formula `v₀ ∈ v₁` and two terms. -/
theorem snt_iff_mem (hσ : ∀ x, x ∈ X → app σ x ∈ M) (hq : q ∈ FinSeq X) (hc : c ∈ Vs (omega : V))
    (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq X)
    (hR : Rep C F q (snoc (snoc ∅ (opair c s)) (opair c' s')))
    (hS : Snt (dom q) (cMem ∅ (num 1)) C F d) : assign σ q ∈ Sat M d ↔
      ∃ x y, x ∈ y ∧ DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have hy : opair c' s' ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc', hs'⟩
  have h0 := empty_mem_FinSeq (prod (Vs omega) (FinSeq X))
  have k1 := snoc_mem_FinSeq h0 hx
  have key : ∀ {x y}, x ∈ M → y ∈ M →
      (snoc (snoc ∅ x) y ∈ Sat M (cMem ∅ (num 1)) ↔ x ∈ y) := fun hx hy => by
    obtain ⟨h4, h5, h6⟩ := IsTermMod.app_snoc_snoc hx hy
    rw [mem_Sat_cMem h4, h5, h6]
  rw [snt_iff_vals hσ hq (snoc_mem_FinSeq k1 hy) hR hS]
  simp only [vals_snoc k1 hy, vals_snoc h0 hx, vals_empty]
  constructor
  · rintro ⟨_, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, h3⟩
    exact ⟨x, y, (key h1.1 h2.1).1 h3, h1, h2⟩
  · rintro ⟨x, y, h3, h1, h2⟩
    exact ⟨_, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, (key h1.1 h2.1).2 h3⟩

/-- **The sentence `t ∈ t'`** for two terms `t = (c, s)` and `t' = (c', s')`. -/
theorem exists_memSentence (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq X) : ∃ d q, d ∈ Vs (omega : V) ∧ q ∈ FinSeq X ∧
      ∀ M σ, (∀ x, x ∈ X → app σ x ∈ M) → (assign σ q ∈ Sat M d ↔
        ∃ x y, x ∈ y ∧ DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y) := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have hy : opair c' s' ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc', hs'⟩
  obtain ⟨C, F, q, -, -, hq, hR⟩ := exists_rep (snoc_mem_FinSeq (snoc_mem_FinSeq
    (empty_mem_FinSeq _) hx) hy)
  obtain ⟨d, hd, hS⟩ := exists_snt (cMem_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))) (mem_FinSeq_dom hq).1 hR.2.1
  exact ⟨d, q, hd, hq, fun M σ hσ => snt_iff_mem hσ hq hc hs hc' hs' hR hS⟩

/-- The relation `Mem` of the conditions on the theory is contained in the relation `∈` of
`Γ(B, ω)`. -/
theorem Mem.termMem (hA : IsRealsOf A) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq (A ∪ omega))
    (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq (A ∪ omega))
    (h : Mem (FinSeq (A ∪ omega)) B c s c' s') : TermMem A B omega (opair c s) (opair c' s') := by
  obtain ⟨C, -, F, -, q, hq, h1, h2, h3, K, -, rfl, h4, d, hd, h5, h6⟩ := h
  have hx : opair c s ∈ prod (Vs omega) (FinSeq (A ∪ omega)) := opair_mem_prod.2 ⟨hc, hs⟩
  have hy : opair c' s' ∈ prod (Vs omega) (FinSeq (A ∪ omega)) := opair_mem_prod.2 ⟨hc', hs'⟩
  have h0 := empty_mem_FinSeq (prod (Vs (omega : V)) (FinSeq (A ∪ omega)))
  have k1 := snoc_mem_FinSeq h0 hx
  have hd1 : dom (snoc ∅ (opair c s)) = num 1 := by rw [dom_snoc h0 hx, dom_empty_eq]; rfl
  have hR : Rep C F q (snoc (snoc ∅ (opair c s)) (opair c' s')) := by
    refine ⟨h1.trans (by rw [dom_snoc k1 hy, hd1]; rfl), h4, ?_⟩
    rw [IsTermMod.forall_isTm_snoc k1 hy, IsTermMod.forall_isTm_snoc h0 hx, hd1, dom_empty_eq]
    exact ⟨⟨fun i hi => (notMem_empty i hi).elim, h2⟩, h3⟩
  obtain ⟨N, hN, hq'⟩ := exists_mem_FinSeq_union hq
  obtain ⟨f, hf⟩ : ∃ f, f = lam N fun i => i := ⟨_, rfl⟩
  have h7 : ∀ i, i ∈ N → app f i = i := fun i hi => hf ▸ app_lam hi
  have h8 : IsIncr f N omega := ⟨(hf ▸ isFn_lam _ : IsFn f N).isFunc fun i hi => by
    rw [h7 i hi]; exact mem_omega_subset hN _ hi, fun i j hj hij => by
      rwa [h7 j hj, h7 i ((isOrd_of_mem_omega hN).1 _ hj _ hij)]⟩
  refine ⟨d, q, hd, hq, ⟨N, f, q, hN, h8, hq', interp_id hA.notMem_omega hN h7 hq', h6⟩,
    fun M σ hσ => ?_⟩
  simp only [pfst_opair, psnd_opair]
  exact snt_iff_mem (fun x hx => hσ.app_mem hx) hq hc hs hc' hs' hR h5

/-! ### The values of terms in a model `Γ(B, α)` -/

/-- The assignment that is the identity on `A` and `φ` on `D`. -/
noncomputable def frameVal (A D φ : V) : V := lam (A ∪ D) fun x => cases (x ∈ A) x (app φ x)

@[defn] protected theorem DT.frameVal {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => frameVal (f c) (g c) (h c) := by unfold frameVal; prove_def

theorem app_frameVal_real (hx : x ∈ A) : app (frameVal A D φ) x = x := by
  rw [frameVal, app_lam (mem_union.2 (.inl hx)), cases_pos hx]

theorem app_frameVal_ord (hAD : ∀ a, a ∈ A → a ∉ D) (hx : x ∈ D) :
    app (frameVal A D φ) x = app φ x := by
  rw [frameVal, app_lam (mem_union.2 (.inr hx)), cases_neg fun h => hAD x h hx]

namespace IsFrame

variable (h : IsFrame A B D β I φ) (hAD : ∀ a, a ∈ A → a ∉ D)
include h hAD

theorem frameVal_mem : ∀ x, x ∈ A ∪ D → app (frameVal A D φ) x ∈ Lv A β := fun x hx => by
  rcases mem_union.1 hx with hx | hx
  · rw [app_frameVal_real hx]; exact isTrans_Lv A β _ (self_mem_Lv A β) x hx
  · rw [app_frameVal_ord hAD hx]
    exact ord_subset_Lv A h.1.isOrd _ (h.1.subset _ (h.app_mem hx))

/-- The value of the assignment `interp e p` for an increasing sequence `e` of indices. -/
theorem assign_interp (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V))
    (he : IsIncr e N D) (hp : p ∈ FinSeq (A ∪ N)) : ∃ f, IsIncr f N I ∧
      interp f p = assign (frameVal A D φ) (interp e p) := by
  obtain ⟨f, hf⟩ : ∃ f, f = lam N fun i => app φ (app e i) := ⟨_, rfl⟩
  have h1 : ∀ i, i ∈ N → app f i = app φ (app e i) := fun i hi => hf ▸ app_lam hi
  refine ⟨f, ⟨(hf ▸ isFn_lam _ : IsFn f N).isFunc fun i hi => ?_, fun i j hj hij => ?_⟩, ?_⟩
  · rw [h1 i hi]; exact h.app_mem (he.1.app_mem hi)
  · have hi := (isOrd_of_mem_omega hN).1 _ hj _ hij
    rw [h1 i hi, h1 j hj, ← h.2.2.1 _ _ (he.1.app_mem hi) (he.1.app_mem hj)]
    exact he.2 i j hj hij
  · have hd := (isFn_interp e p).dom_eq
    refine (isFn_interp f p).ext (hd ▸ isFn_assign _ (interp e p)) fun i hi => ?_
    rw [app_assign (hd.symm ▸ hi)]
    rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h2 | h2
    · rw [app_interp_real hi (hA _ h2), app_interp_real hi (hA _ h2), app_frameVal_real h2]
    · have h3 := mem_omega_subset hN _ h2
      rw [app_interp_omega hi h3, app_interp_omega hi h3, h1 _ h2,
        app_frameVal_ord hAD (he.1.app_mem h2)]

/-- Truth in the model for a set `D ⊆ α` of indices is truth in `Γ(B, α)`. -/
theorem says_of_mem_Sat (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hDO : ∀ a, a ∈ D → IsOrd a)
    (hDα : D ⊆ α) (hd : d ∈ Vs (omega : V)) (hq : q ∈ FinSeq (A ∪ D))
    (h1 : assign (frameVal A D φ) q ∈ Sat (Lv A β) d) : Says A B α d q := by
  obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA hDO hq
  obtain ⟨f, hf, h2⟩ := h.assign_interp hAD hA hN he hp
  exact ⟨N, e, p, hN, he.mono hDα, hp, rfl, (h.1.theory N f d p hN hf hd hp).2 (h2 ▸ h1)⟩

/-- In the model `Γ(B, α)` the sentences of the theory are true. -/
theorem mem_Sat_of_says (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hd : d ∈ Vs (omega : V))
    (h1 : Says A B D d q) : assign (frameVal A D φ) q ∈ Sat (Lv A β) d := by
  obtain ⟨N, e, p, hN, he, hp, rfl, h2⟩ := h1
  obtain ⟨f, hf, h3⟩ := h.assign_interp hAD hA hN he hp
  exact h3 ▸ (h.1.theory N f d p hN hf hd hp).1 h2

/-- If two terms with constants from `D ⊆ α` define elements `x ∈ y` in the model for `D`, then the
relation `∈` of `Γ(B, α)` holds between them. -/
theorem termMem (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hDO : ∀ a, a ∈ D → IsOrd a) (hDα : D ⊆ α)
    (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq (A ∪ D)) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq (A ∪ D)) (hxy : x ∈ y)
    (hx : DefBy (Lv A β) c (assign (frameVal A D φ) s) x)
    (hy : DefBy (Lv A β) c' (assign (frameVal A D φ) s') y) :
    TermMem A B α (opair c s) (opair c' s') := by
  have hsub : ∀ x, x ∈ A ∪ D → x ∈ A ∪ α := fun x hx =>
    mem_union.2 ((mem_union.1 hx).imp id (hDα x))
  obtain ⟨d, q, hd, hq, h1⟩ := exists_memSentence hc hs hc' hs'
  refine ⟨d, q, hd, FinSeq_mono hsub _ hq, h.says_of_mem_Sat hAD hA hDO hDα hd hq
    ((h1 _ _ (h.frameVal_mem hAD)).2 ⟨x, y, hxy, hx, hy⟩), fun M σ hσ => ?_⟩
  simp only [pfst_opair, psnd_opair]
  exact h1 M σ fun x hx => hσ.app_mem (hsub x hx)

/-- **The relation `TermMem` is the relation `∈` between the values of the terms** in the model
`Γ(B, α)`. -/
theorem termMem_iff (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hDO : ∀ a, a ∈ D → IsOrd a)
    (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq (A ∪ D)) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq (A ∪ D)) : TermMem A B D (opair c s) (opair c' s') ↔
      ∃ x y, x ∈ y ∧ DefBy (Lv A β) c (assign (frameVal A D φ) s) x ∧
        DefBy (Lv A β) c' (assign (frameVal A D φ) s') y := by
  refine ⟨fun ⟨d, q, hd, _, h1, h2⟩ => ?_, fun ⟨x, y, hxy, hx, hy⟩ =>
    h.termMem hAD hA hDO (Subset.refl _) hc hs hc' hs' hxy hx hy⟩
  have h3 := h2 (Lv A β) (frameVal A D φ) ((isFn_lam _).isFunc (h.frameVal_mem hAD))
  simp only [pfst_opair, psnd_opair] at h3
  exact h3.1 (h.mem_Sat_of_says hAD hA hd h1)

end IsFrame

end Larson2012
