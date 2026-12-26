module

public import Larson2012.Sharps.HullCollapse
public import Larson2012.Sharps.Stretching

/-!
# Models from remarkable indiscernibles (Section 7)

Let `L_γ(A)` be a model of ZF, and let `I` be an unbounded subset of `γ` that consists of remarkable
indiscernibles for `L_γ(A)` over the elements of `A` (`IsRem`). For a set `X ⊆ I`, the collapse of
the hull of `A ∪ X` in `L_γ(A)` is a model `Γ(B, α)`, where `B` is the theory of the finite
increasing sequences from `I` (`emTh`) and `α` is the order type of `X` (`IsRem.exists_isEM`).

If the order type of `I` is uncountable, then the models for countable `α` exist, and by the
criterion for countable ordinals all models `Γ(B, α)` exist (`IsRem.isEMTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B I M N X S T c d e e' m p s x x' y ι ι' γ δ : V}

/-! ### Increasing finite sequences -/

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

/-- The assignment depends only on the values for the numbers that occur in the sequence of the
constants. -/
theorem interp_congr (hN : N ∈ (omega : V)) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) (h : ∀ i, i ∈ N → app e i = app e' i) : interp e p = interp e' p := by
  refine (isFn_interp e p).ext (isFn_interp e' p) fun i hi => ?_
  rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h1 | h1
  · rw [app_interp_real hi (hA _ h1), app_interp_real hi (hA _ h1)]
  · have h2 := mem_omega_subset hN _ h1
    rw [app_interp_omega hi h2, app_interp_omega hi h2, h _ h1]

/-! ### Remarkable indiscernibles -/

/-- Any two increasing sequences from `I` of the same finite length satisfy the same formulas in
`L_γ(A)`, with constants for the elements of `A`. -/
def IsInd (A γ I : V) : Prop := ∀ N e e' c p, N ∈ (omega : V) → IsIncr e N I → IsIncr e' N I →
  c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
    (interp e p ∈ Sat (Lv A γ) c ↔ interp e' p ∈ Sat (Lv A γ) c)

@[defn] protected theorem DP.isInd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsInd (f c) (g c) (h c) := by unfold Larson2012.IsInd; prove_def

/-- An order preserving relation between indiscernibles is elementary. -/
theorem IsInd.cor {σ : V} (h : IsInd A γ I) (hγ : IsOrd γ) (hI : I ⊆ γ)
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hσ : σ ⊆ prod I I) (hm : PresMem σ) :
    Cor (Lv A γ) (Lv A γ) (idR A ∪ σ) := by
  have hIO : ∀ a, a ∈ I → IsOrd a := fun a ha => hγ.mem (hI a ha)
  have hAL : A ⊆ Lv A γ := isTrans_Lv A γ _ (self_mem_Lv A γ)
  have hIL : I ⊆ Lv A γ := fun a ha => ord_subset_Lv A hγ _ (hI _ ha)
  refine ⟨fun w hw => ?_, fun c hc q hq => ?_⟩
  · rcases mem_union.1 hw with hw | hw
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      exact opair_mem_prod.2 ⟨hAL _ ha, hAL _ hb⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hσ _ hw)
      exact opair_mem_prod.2 ⟨hIL _ ha, hIL _ hb⟩
  · obtain ⟨N, e, e', p, hN, he, he', hp, h1, h2⟩ := exists_interp_pair hA hIO hIO
      hσ hm hq
    rw [← h1, ← h2]
    exact h N e e' c p hN he he' hc hp

/-- The set `I` is an unbounded subset of `γ` that consists of remarkable indiscernibles for
`L_γ(A)` over the elements of `A`:

* any two increasing sequences from `I` of the same finite length satisfy the same formulas in
  `L_γ(A)`, with constants for the elements of `A`;
* if a formula defines the ordinal `x` from an increasing sequence `e` of length `N`, and
  `x < e(m)` for some `m < N`, then it defines `x` from every sequence that agrees with `e` below
  `m`. -/
structure IsRem (A γ I : V) : Prop where
  subset : I ⊆ γ
  unbounded : ∀ ξ, ξ ∈ γ → ∃ ι, ι ∈ I ∧ ξ ∈ ι
  indisc : IsInd A γ I
  remarkable : ∀ N m e e' c p x x', N ∈ (omega : V) → m ∈ N → IsIncr e N I → IsIncr e' N I →
    (∀ i, i ∈ m → app e i = app e' i) → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      DefBy (Lv A γ) c (interp e p) x → DefBy (Lv A γ) c (interp e' p) x' → x ∈ app e m → x = x'

/-- The theory of the finite increasing sequences from `I` in `L_γ(A)`. -/
noncomputable def emTh (A γ I : V) : V := sep (sentences A) fun z => ∃ N e, N ∈ (omega : V) ∧
  IsIncr e N I ∧ psnd z ∈ FinSeq (A ∪ N) ∧ interp e (psnd z) ∈ Sat (Lv A γ) (pfst z)

@[defn] protected theorem DT.emTh {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => emTh (f c) (g c) (h c) := by unfold Larson2012.emTh; prove_def

theorem emTh_subset (A γ I : V) : emTh A γ I ⊆ sentences A := fun z hz => by
  rw [emTh, mem_sep] at hz; exact hz.1

/-- The restriction of an increasing finite sequence. -/
theorem IsIncr.rst_of (hN : IsOrd N) (he : IsIncr e N S) (hm : m ∈ N ∨ m = N) :
    IsIncr (rst e m) m S ∧ ∀ i, i ∈ m → app (rst e m) i = app e i := by
  have h1 : m ⊆ N := hm.elim (hN.1 m) fun h => h ▸ Subset.refl _
  have hmO : IsOrd m := hm.elim hN.mem fun h => h ▸ hN
  have h2 : ∀ i, i ∈ m → app (rst e m) i = app e i := fun i hi => he.1.app_rst h1 hi
  refine ⟨⟨he.1.rst h1, fun i j hj hij => ?_⟩, h2⟩
  rw [h2 i (hmO.1 _ hj _ hij), h2 j hj]
  exact he.2 i j (h1 _ hj) hij

namespace IsRem

variable (h : IsRem A γ I) (hγ : IsOrd γ) (hA : ∀ a, a ∈ A → a ∉ (omega : V))

include h hA in
/-- The theory of the increasing sequences is decided by each of them. -/
theorem mem_emTh_iff (hN : N ∈ (omega : V)) (he : IsIncr e N I) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) : opair c p ∈ emTh A γ I ↔ interp e p ∈ Sat (Lv A γ) c := by
  have hpω : p ∈ FinSeq (A ∪ omega) := FinSeq_mono (fun z hz => mem_union.2
    ((mem_union.1 hz).imp id (mem_omega_subset hN z))) _ hp
  rw [emTh, mem_sep, psnd_opair, pfst_opair]
  refine ⟨fun ⟨_, N', e', hN', he', hp', h1⟩ => ?_, fun h1 =>
    ⟨opair_mem_prod.2 ⟨hc, hpω⟩, N, e, hN, he, hp, h1⟩⟩
  -- the common part of the two sequences
  have hNO := isOrd_of_mem_omega hN
  have hNO' := isOrd_of_mem_omega hN'
  obtain ⟨m, hm, hmN, hmN', hpm⟩ : ∃ m, m ∈ (omega : V) ∧ (m ∈ N ∨ m = N) ∧ (m ∈ N' ∨ m = N') ∧
      p ∈ FinSeq (A ∪ m) := by
    rcases hNO.trichotomy hNO' with h2 | h2 | h2
    exacts [⟨N, hN, .inr rfl, .inl h2, hp⟩, ⟨N, hN, .inr rfl, .inr h2, hp⟩,
      ⟨N', hN', .inl h2, .inr rfl, hp'⟩]
  obtain ⟨h2, h3⟩ := he.rst_of hNO hmN
  obtain ⟨h2', h3'⟩ := he'.rst_of hNO' hmN'
  rw [← interp_congr hm hA hpm h3, h.indisc m _ _ c p hm h2 h2' hc hpm,
    interp_congr hm hA hpm h3']
  exact h1

include h hγ in
theorem isOrd_mem : ∀ a, a ∈ I → IsOrd a := fun a ha => hγ.mem (h.subset a ha)

include h hγ hA in
/-- An order preserving relation between indiscernibles is elementary. -/
theorem cor {σ : V} (hσ : σ ⊆ prod I I) (hm : PresMem σ) :
    Cor (Lv A γ) (Lv A γ) (idR A ∪ σ) := IsInd.cor h.indisc hγ h.subset hA hσ hm

include h hγ hA in
/-- An element that is definable from indiscernibles below `ι'` is an element of `ι` if and only if
it is an element of `ι'`, for all indiscernibles `ι > ι'`. -/
theorem mem_iff_of_mem_dhull (hx : x ∈ dhull (Lv A γ) (A ∪ (I ∩ ι'))) (hι' : ι' ∈ I) (hι : ι ∈ I)
    (hlt : ι' ∈ ι) : x ∈ ι ↔ x ∈ ι' := by
  have hιO := h.isOrd_mem hγ ι hι
  have hιO' := h.isOrd_mem hγ ι' hι'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = idR (I ∩ ι') ∪ upair (opair ι ι') (opair ι ι') := ⟨_, rfl⟩
  have hmσ : ∀ {a b : V}, opair a b ∈ σ → (a ∈ I ∧ a ∈ ι' ∧ b = a) ∨ (a = ι ∧ b = ι') :=
    fun {a b} hw => by
      rw [hσ, mem_union, opair_mem_idR, mem_upair, or_self, opair_inj, mem_inter] at hw
      exact hw.imp_left fun h => ⟨h.1.1, h.1.2, h.2⟩
  have hC := h.cor hγ hA (σ := σ) (fun w hw => by
      rw [hσ, mem_union] at hw
      rcases hw with hw | hw
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (idR_subset _ hw)
        exact opair_mem_prod.2 ⟨(mem_inter.1 ha).1, (mem_inter.1 hb).1⟩
      · rw [mem_upair, or_self] at hw; exact hw ▸ opair_mem_prod.2 ⟨hι, hι'⟩)
    fun a a' b b' ha hb => by
      rcases hmσ ha with ⟨-, h1, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmσ hb with ⟨-, h2, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact iff_of_true (hιO.1 _ hlt _ h1) h1
      · exact iff_of_false (fun h3 => mem_asymm h3 (hιO.1 _ hlt _ h2)) fun h3 => mem_asymm h3 h2
      · exact iff_of_false (mem_irrefl _) (mem_irrefl _)
  obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
  obtain ⟨q, hq, h2, h3⟩ := exists_diag hs
  have hqσ : q ∈ FinSeq (idR A ∪ σ) := FinSeq_mono (fun w hw => by
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨-, rfl⟩ := opair_mem_idR.1 hw
    exact mem_union.2 ((mem_union.1 ha).imp (fun h => opair_mem_idR.2 ⟨h, rfl⟩) fun h =>
      hσ ▸ mem_union.2 (.inl (opair_mem_idR.2 ⟨h, rfl⟩)))) _ hq
  exact hC.corCl.mem_iff (opair_mem_corCl.2 ⟨d, q, hd, hqσ, h2 ▸ h1, h3 ▸ h1⟩)
    (hC.subset_corCl _ (mem_union.2 (.inr (hσ ▸ mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))))

include h hγ hA in
/-- **Remarkability for sets of indiscernibles.** Let `X ⊆ I` and `ι ∈ X`, and let the order type of
`X ∩ ι` be a limit ordinal. An ordinal below `ι` that is definable from elements of `A` and `X` is
definable from elements of `A` and `X ∩ ι`: the larger indiscernibles in the definition can be
replaced by elements of `X ∩ ι`. -/
theorem mem_dhull_below (hX : X ⊆ I) (hι : ι ∈ X) (hl : IsLim (ot (X ∩ ι)))
    (hx : x ∈ dhull (Lv A γ) (A ∪ X)) (hxι : x ∈ ι) : x ∈ dhull (Lv A γ) (A ∪ (X ∩ ι)) := by
  have hXO : ∀ a, a ∈ X → IsOrd a := fun a ha => h.isOrd_mem hγ a (hX a ha)
  have hYO : ∀ a, a ∈ X ∩ ι → IsOrd a := fun a ha => hXO a (mem_inter.1 ha).1
  obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
  obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA hXO hs
  have hNO := isOrd_of_mem_omega hN
  -- the number `m` of the values below `ι`
  obtain ⟨m, hm, h2, h3⟩ := hNO.exists_least (P := fun i => ¬ (i ∈ N ∧ app e i ∈ ι))
    fun h' => mem_irrefl _ h'.1
  have h4 : ∀ i, i ∈ m → i ∈ N ∧ app e i ∈ ι := fun i hi => not_not.1 (h3 i hi)
  have hmN : m ⊆ N := fun i hi => (h4 i hi).1
  have hmω : m ∈ (omega : V) := by
    rcases (hm.subset_iff hNO).1 hmN with h5 | rfl
    exacts [(isOrd_omega).1 _ hN _ h5, hN]
  obtain ⟨h5, h6⟩ := he.rst_of hNO ((hm.subset_iff hNO).1 hmN)
  have h7 : IsIncr (rst e m) m (X ∩ ι) := ⟨h5.1.isFn.isFunc fun i hi =>
    mem_inter.2 ⟨h5.1.app_mem hi, h6 i hi ▸ (h4 i hi).2⟩, h5.2⟩
  obtain ⟨e', he', h8⟩ := h7.exists_extend hYO hl hmω hN hmN
  by_cases hmem : m ∈ N
  · -- the formula defines an element from the new sequence
    have heI := he.mono hX
    have heI' := he'.mono fun a ha => hX a (mem_inter.1 ha).1
    obtain ⟨d', hd', h9⟩ := exists_defBy_code hd (mem_FinSeq_dom hp).1
    have hsM : ∀ {f : V}, IsIncr f N I → interp f p ∈ FinSeq (Lv A γ) := fun hf =>
      FinSeq_mono (fun z hz => (mem_union.1 hz).elim
        (isTrans_Lv A γ _ (self_mem_Lv A γ) z) fun h' => ord_subset_Lv A hγ _ (h.subset _ h')) _
          (interp_mem hA hN hf.1 hp)
    have hdom : ∀ f : V, dom (interp f p) = dom p := fun f => (isFn_interp f p).dom_eq
    obtain ⟨x', hx'⟩ := (h9 _ _ (hsM heI') (hdom _)).1 ((h.indisc N e e' d' p hN heI heI' hd' hp).1
      ((h9 _ _ (hsM heI) (hdom _)).2 ⟨x, h1⟩))
    have h10 : x ∈ app e m := by
      have h11 : ¬ app e m ∈ ι := fun h' => h2 ⟨hmem, h'⟩
      exact ((hXO _ (he.1.app_mem hmem)).not_mem_iff (hXO ι hι)).1 h11 x hxι
    obtain rfl := h.remarkable N m e e' d p x x' hN hmem heI heI' (fun i hi => by
      rw [h8 i hi, h6 i hi]) hd hp h1 hx' h10
    exact mem_dhull.2 ⟨d, _, hd, interp_mem hA hN he'.1 hp, hx'⟩
  · obtain rfl : m = N := ((hm.subset_iff hNO).1 hmN).resolve_left hmem
    refine mem_dhull.2 ⟨d, _, hd, interp_mem hA hN (h7.1) hp, ?_⟩
    rwa [interp_congr hN hA hp h6]

include h hγ hA in
/-- An element that is definable from indiscernibles in a set `Y ⊆ I` with a limit order type is
definable from the indiscernibles below some element of `Y`. -/
theorem exists_bound_of_mem_dhull {Y : V} (hY : Y ⊆ I) (hl : IsLim (ot Y))
    (hx : x ∈ dhull (Lv A γ) (A ∪ Y)) : ∃ ι, ι ∈ Y ∧ x ∈ dhull (Lv A γ) (A ∪ (I ∩ ι)) := by
  have hYO : ∀ a, a ∈ Y → IsOrd a := fun a ha => h.isOrd_mem hγ a (hY a ha)
  obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
  obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA hYO hs
  obtain ⟨ι, hι, h2⟩ := he.exists_above hYO hl hN
  exact ⟨ι, hι, mem_dhull.2 ⟨d, _, hd, interp_mem hA hN (he.1.isFn.isFunc fun i hi =>
    mem_inter.2 ⟨hY _ (he.1.app_mem hi), h2 i hi⟩) hp, h1⟩⟩

/-- A definition from elements of `A` and of a set `T` is transferred by an elementary
correspondence that is the identity on `A`. -/
theorem _root_.SetModel.Cor.exists_defBy_union {M M' ρ T T' : V} (hC : Cor M M' ρ)
    (hAρ : ∀ a, a ∈ A → opair a a ∈ ρ) (hT : ∀ x, x ∈ T → ∃ y, y ∈ T' ∧ opair x y ∈ ρ)
    (hx : x ∈ dhull M (A ∪ T)) (hxy : opair x y ∈ ρ) :
    ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ T') ∧ DefBy M' d s y := by
  obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
  obtain ⟨q, hq, rfl⟩ := exists_fsq_eq (ρ := sep ρ fun w => psnd w ∈ A ∪ T') (fun a ha => by
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, by rw [mem_sep, psnd_opair]; exact ⟨hAρ a ha, mem_union.2 (.inl ha)⟩⟩
    · obtain ⟨b, hb, hab⟩ := hT a ha
      exact ⟨b, by rw [mem_sep, psnd_opair]; exact ⟨hab, mem_union.2 (.inr hb)⟩⟩) hs
  have h2 : sep ρ (fun w => psnd w ∈ A ∪ T') ⊆ prod M (A ∪ T') := fun w hw => by
    rw [mem_sep] at hw
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hC.1 w hw.1)
    exact opair_mem_prod.2 ⟨ha, by simpa using hw.2⟩
  have h3 : q ∈ FinSeq ρ := FinSeq_mono (fun w hw => by rw [mem_sep] at hw; exact hw.1) _ hq
  exact ⟨d, snq q, hd, snq_mem_FinSeq h2 hq, hC.defBy_snd hd h3 h1 hxy⟩

include h hγ in
/-- **The models of the theory of remarkable indiscernibles.** For `X ⊆ I`, the collapse of the hull
of `A ∪ X` in `L_γ(A)` is a model `Γ(B, α)`, for the order type `α` of `X`. -/
theorem exists_isEM (hB : IsBase A) (hZ : IsZFs (Lv A γ)) (hX : X ⊆ I) :
    ∃ β J, IsEM A (emTh A γ I) β J ∧ ot J = ot X := by
  have hA := hB.notMem
  have hIO := h.isOrd_mem hγ
  have hXO : ∀ a, a ∈ X → IsOrd a := fun a ha => hIO a (hX a ha)
  have hIL : I ⊆ Lv A γ := fun a ha => ord_subset_Lv A hγ _ (h.subset _ ha)
  have hS : A ∪ X ⊆ Lv A γ := fun a ha => (mem_union.1 ha).elim
    (isTrans_Lv A γ _ (self_mem_Lv A γ) a) fun h' => hIL a (hX a h')
  obtain ⟨β, ρ, hβ, hZβ, hC, h1, h2, h3⟩ := exists_collapse_dhull hB hγ hZ
    (fun a ha => mem_union.2 (.inl ha)) hS
  have hM := isTrans_Lv A γ
  have hN := isTrans_Lv A β
  -- the images of the indiscernibles
  obtain ⟨φ, hφ, h4⟩ := exists_fn_of_unique (R := fun x y => opair x y ∈ ρ) X
    (fun x hx => (h1 x).2 (subset_dhull hS _ (mem_union.2 (.inr hx))))
    fun x _ y y' h h' => hC.right_unique h h'
  obtain ⟨J, hJ⟩ : ∃ J, ∀ y, y ∈ J ↔ ∃ x, x ∈ X ∧ y = app φ x :=
    ⟨repl X (app φ), fun y => mem_repl (by prove_def)⟩
  have hφJ : ∀ {x}, x ∈ X → app φ x ∈ J := fun hx => (hJ _).2 ⟨_, hx, rfl⟩
  have hφi : ∀ x x', x ∈ X → x' ∈ X → (x ∈ x' ↔ app φ x ∈ app φ x') := fun x x' hx hx' =>
    hC.mem_iff (h4 x hx) (h4 x' hx')
  have hON : ∀ {x y}, opair x y ∈ ρ → (y ∈ β ↔ x ∈ γ) := fun {x y} hxy => by
    have h5 := hC.isOrd_iff hM hN hxy
    exact ⟨fun hy => hZ.mem_of_isOrd hγ (h5.2 (hβ.mem hy)) (hC.fst_mem hxy),
      fun hx => hZβ.mem_of_isOrd hβ (h5.1 (hγ.mem hx)) (hC.snd_mem hxy)⟩
  have hJβ : J ⊆ β := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (hJ y).1 hy
    exact (hON (h4 x hx)).2 (h.subset _ (hX x hx))
  have hJO : ∀ a, a ∈ J → IsOrd a := fun a ha => hβ.mem (hJβ a ha)
  have hφF : IsFunc φ X J := hφ.isFunc fun x => hφJ
  have hφs : ∀ y, y ∈ J → ∃ x, x ∈ X ∧ app φ x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (hJ y).1 hy; exact ⟨x, hx, rfl⟩
  have hot : ot X = ot J := ot_eq_ot hXO hJO hφF hφi hφs
  -- every element of the hull is below an indiscernible of `X`, if the order type is a limit
  have hunb : ∀ {x y}, IsLim (ot X) → opair x y ∈ ρ → y ∈ β → ∃ ι, ι ∈ X ∧ x ∈ ι := by
    intro x y hl hxy hy
    have hx := (h1 x).1 ⟨y, hxy⟩
    obtain ⟨ι', hι', h5⟩ := h.exists_bound_of_mem_dhull hγ hA hX hl hx
    have hxγ := (hON hxy).1 hy
    obtain ⟨ι, hι, h6⟩ := h.unbounded _ (hγ.union_mem hxγ (h.subset _ (hX _ hι')))
    have hιO := hIO ι hι
    have hxO := hγ.mem hxγ
    have h7 : x ∈ ι := hxO.mem_of_subset_of_mem hιO (fun z hz => mem_union.2 (.inl hz)) h6
    have h8 : ι' ∈ ι := (hXO ι' hι').mem_of_subset_of_mem hιO (fun z hz => mem_union.2 (.inr hz)) h6
    exact ⟨ι', hι', (h.mem_iff_of_mem_dhull hγ hA h5 (hX _ hι') hι h8).1 h7⟩
  refine ⟨β, J, IsEM.of_defBy hA hβ hZβ hJβ (fun δ hδ hδl h5 => ?_) (fun hl δ hδ => ?_)
    (fun N e c p hN' he hc hp => ?_) (fun y hy => ?_) (fun ι hι hl y hy => ?_), hot.symm⟩
  · -- closed
    obtain ⟨x, hx⟩ := h2 δ (ord_subset_Lv A hβ _ hδ)
    have hxO : IsOrd x := hγ.mem ((hON hx).1 hδ)
    -- the indiscernibles below `x`
    obtain ⟨Y, hY⟩ : ∃ Y, Y = X ∩ x := ⟨_, rfl⟩
    have hYm : ∀ {ι}, ι ∈ X → (ι ∈ Y ↔ app φ ι ∈ δ) := fun {ι} hι => by
      rw [hY, mem_inter, and_iff_right hι]; exact hC.mem_iff (h4 ι hι) hx
    have hYX : Y ⊆ X := fun z hz => by rw [hY] at hz; exact (mem_inter.1 hz).1
    have hYl : IsLim (ot Y) := by
      refine isLim_ot (fun a ha => hXO a (hYX a ha)) ?_ fun a ha => ?_
      · obtain ⟨ξ, hξ⟩ := hδl.2.1
        obtain ⟨ι, hι, h6, -⟩ := h5 ξ hξ
        obtain ⟨z, hz, rfl⟩ := hφs ι hι
        exact ⟨z, (hYm hz).2 h6⟩
      · obtain ⟨ι, hι, h6, h7⟩ := h5 _ ((hYm (hYX a ha)).1 ha)
        obtain ⟨z, hz, rfl⟩ := hφs ι hι
        exact ⟨z, (hYm hz).2 h6, (hφi a z (hYX a ha) hz).2 h7⟩
    by_cases hYX' : ∃ ι, ι ∈ X ∧ ι ∉ Y
    · -- the least indiscernible that is not below `x`
      obtain ⟨ι₀, hι₀, hι₀'⟩ := hYX'
      obtain ⟨ι, -, ⟨hι, hιY⟩, h6⟩ := (hXO ι₀ hι₀).exists_least (P := fun ι => ι ∈ X ∧ ι ∉ Y)
        ⟨hι₀, hι₀'⟩
      have h7 : Y = X ∩ ι := ext fun z => by
        rw [mem_inter]
        refine ⟨fun hz => ⟨hYX z hz, ?_⟩, fun hz => by_contra fun h' => h6 z hz.2 ⟨hz.1, h'⟩⟩
        rcases (hXO z (hYX z hz)).trichotomy (hXO ι hι) with h8 | rfl | h8
        · exact h8
        · exact (hιY hz).elim
        · rw [hY] at hz hιY
          exact (hιY (mem_inter.2 ⟨hι, hxO.1 _ (mem_inter.1 hz).2 _ h8⟩)).elim
      rcases (hXO ι hι).trichotomy hxO with h8 | rfl | h8
      · exact (hιY (hY ▸ mem_inter.2 ⟨hι, h8⟩)).elim
      · exact (hJ δ).2 ⟨ι, hι, hC.right_unique hx (h4 ι hι)⟩
      · -- `x` would be definable from the smaller indiscernibles and below one of them
        have h9 := h.mem_dhull_below hγ hA hX hι (h7 ▸ hYl) ((h1 x).1 ⟨δ, hx⟩) h8
        obtain ⟨ι', hι', h10⟩ := h.exists_bound_of_mem_dhull hγ hA
          (fun a ha => hX a (hYX a (h7 ▸ ha))) (h7 ▸ hYl) h9
        have h11 := (h.mem_iff_of_mem_dhull hγ hA h10 (hX _ (mem_inter.1 hι').1) (hX _ hι)
          (mem_inter.1 hι').2).1 h8
        rw [← h7, hY] at hι'
        exact (mem_asymm h11 (mem_inter.1 hι').2).elim
    · push Not at hYX'
      have h6 : Y = X := Subset.antisymm hYX hYX'
      obtain ⟨ι, hι, h7⟩ := hunb (h6 ▸ hYl) hx hδ
      have h8 := hYX' ι hι
      rw [hY] at h8
      exact (mem_asymm h7 (mem_inter.1 h8).2).elim
  · -- unbounded
    obtain ⟨x, hx⟩ := h2 δ (ord_subset_Lv A hβ _ hδ)
    obtain ⟨ι, hι, h5⟩ := hunb (hot ▸ hl) hx hδ
    exact ⟨_, hφJ hι, (hC.mem_iff hx (h4 ι hι)).1 h5⟩
  · -- the theory
    obtain ⟨f, hf, h5⟩ := exists_fn_of_mem_omega (R := fun i x => x ∈ X ∧ app φ x = app e i) hN'
      fun i hi => hφs _ (he.1.app_mem hi)
    have h6 : IsIncr f N X := ⟨hf.isFunc fun i hi => (h5 i hi).1, fun i j hj hij => by
      have hi := (isOrd_of_mem_omega hN').1 _ hj _ hij
      rw [hφi _ _ (h5 i hi).1 (h5 j hj).1, (h5 i hi).2, (h5 j hj).2]
      exact he.2 i j hj hij⟩
    obtain ⟨q, hq, h7, h8⟩ := exists_interp_eq (e := f) (e' := e) (ρ := ρ) hA (fun w hw => by
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      obtain ⟨ha, rfl⟩ := opair_mem_idR.1 hw
      exact h3 _ ha) hN' (fun i hi => (h5 i hi).2 ▸ h4 _ (h5 i hi).1) hp
    rw [h.mem_emTh_iff hA hN' (h6.mono hX) hc hp, ← h7, ← h8]
    exact hC.2 c hc q hq
  · -- definable
    obtain ⟨x, hx⟩ := h2 y hy
    exact hC.exists_defBy_union h3 (fun ι hι => ⟨_, hφJ hι, h4 ι hι⟩) ((h1 x).1 ⟨y, hx⟩) hx
  · -- remarkable
    obtain ⟨ξ, hξ, rfl⟩ := hφs ι hι
    obtain ⟨x, hx⟩ := h2 y (hN _ (hC.snd_mem (h4 ξ hξ)) y hy)
    have h5 : IsLim (ot (X ∩ ξ)) := ot_inter_eq_ot hXO hJO hφF hφi hφs hξ ▸ hl
    refine hC.exists_defBy_union h3 (T := X ∩ ξ) (fun ι hι => ?_)
      (h.mem_dhull_below hγ hA hX hξ h5 ((h1 x).1 ⟨y, hx⟩) ((hC.mem_iff hx (h4 ξ hξ)).2 hy)) hx
    obtain ⟨h6, h7⟩ := mem_inter.1 hι
    exact ⟨_, mem_inter.2 ⟨hφJ h6, (hφi ι ξ h6 hξ).1 h7⟩, h4 ι h6⟩

include h hγ in
/-- **Existence from remarkable indiscernibles.** If the order type of the set `I` of remarkable
indiscernibles for `L_γ(A)` is at least every countable ordinal, then the theory of the increasing
sequences from `I` has models `Γ(B, α)` for all ordinals `α`. -/
theorem isEMTheory (hDC : DC V) (hB : IsBase A) (hZ : IsZFs (Lv A γ))
    (hI : ∀ δ, IsOrd δ → δ ≼ᶜ omega → δ ⊆ ot I) : IsEMTheory A (emTh A γ I) := by
  refine (isEMTheory_iff_countable hDC hB (emTh_subset A γ I)).2 fun δ hδ hδ' => ?_
  have hIO := h.isOrd_mem hγ
  obtain ⟨e, he, -⟩ := exists_isIncr hIO hδ (hI δ hδ hδ')
  obtain ⟨X, hX⟩ : ∃ X, ∀ ι, ι ∈ X ↔ ∃ ξ, ξ ∈ δ ∧ ι = app e ξ :=
    ⟨repl δ (app e), fun ι => mem_repl (by prove_def)⟩
  have hXI : X ⊆ I := fun ι hι => by
    obtain ⟨ξ, hξ, rfl⟩ := (hX ι).1 hι; exact he.1.app_mem hξ
  obtain ⟨β, J, h1, h2⟩ := h.exists_isEM hγ hB hZ hXI
  refine ⟨β, J, h1, h2.trans ?_⟩
  rw [← ot_of_isOrd hδ]
  refine (ot_eq_ot (φ := e) (fun a ha => hδ.mem ha) (fun a ha => hIO a (hXI a ha))
    (he.1.isFn.isFunc fun ξ hξ => (hX _).2 ⟨ξ, hξ, rfl⟩) (fun ξ η hξ hη => ?_) fun ι hι => ?_).symm
  · refine ⟨he.2 ξ η hη, fun h' => ?_⟩
    rcases (hδ.mem hξ).trichotomy (hδ.mem hη) with h3 | rfl | h3
    · exact h3
    · exact (mem_irrefl _ h').elim
    · exact (mem_asymm h' (he.2 η ξ hξ h3)).elim
  · obtain ⟨ξ, hξ, rfl⟩ := (hX ι).1 hι; exact ⟨ξ, hξ, rfl⟩

end IsRem

end Larson2012
