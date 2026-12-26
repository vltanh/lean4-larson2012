module

public import Larson2012.Basic.SetTheory.CodeOperations
public import SetModel.UniversallyBaire.SuslinSets

/-!
# Elementary correspondences between two structures

A set `ρ` of pairs is an elementary correspondence between `(M, ∈)` and `(M', ∈)` if finite
sequences of elements of `M` and `M'` that correspond entry by entry satisfy the same formulas
(`Cor`). It is then the graph of an injective partial map, and the notion is symmetric.

* `Cor.insert`: if a formula with parameters defines `x` in `M`, and the same formula with the
  corresponding parameters defines `x'` in `M'`, then the pair `⟨x, x'⟩` can be added.
* `corCl M M' ρ`: the set of all these pairs. It is an elementary correspondence (`Cor.corCl`), and
  every element of `M` that is definable from the domain of `ρ` corresponds to an element of `M'`
  (`Cor.exists_image`).
* `Cor.eq_of_total`: a total elementary correspondence between two transitive sets is the identity.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M M' ρ σ s t q w c d x x' y y' : V}

/-- The set `ρ` of pairs is an elementary correspondence between `(M, ∈)` and `(M', ∈)`. -/
def Cor (M M' ρ : V) : Prop := ρ ⊆ prod M M' ∧ ∀ c, c ∈ Vs (omega : V) → ∀ q, q ∈ FinSeq ρ →
  (fsq q ∈ Sat M c ↔ snq q ∈ Sat M' c)

@[defn] protected theorem DP.cor {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => Cor (f c) (g c) (h c) := by unfold Cor; prove_def

/-- The formula with the code `d` defines the element `x` of `M` from the sequence `s`. -/
def DefBy (M d s x : V) : Prop := x ∈ M ∧ ∀ z, z ∈ M → (snoc s z ∈ Sat M d ↔ z = x)

@[defn] protected theorem DP.defBy {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => DefBy (f c) (g c) (h c) (k c) := by unfold DefBy; prove_def

theorem DefBy.unique (h : DefBy M d s x) (h' : DefBy M d s x') : x = x' :=
  (h'.2 x h.1).1 ((h.2 x h.1).2 rfl)

/-! ### Sequences of pairs -/

theorem fsq_mem_FinSeq (hρ : ρ ⊆ prod M M') (hq : q ∈ FinSeq ρ) : fsq q ∈ FinSeq M :=
  mem_FinSeq_of_isFunc (mem_FinSeq_dom hq).1 (isFunc_fsq (mem_FinSeq_dom (FinSeq_mono hρ _ hq)).2)

theorem snq_mem_FinSeq (hρ : ρ ⊆ prod M M') (hq : q ∈ FinSeq ρ) : snq q ∈ FinSeq M' :=
  mem_FinSeq_of_isFunc (mem_FinSeq_dom hq).1 (isFunc_snq (mem_FinSeq_dom (FinSeq_mono hρ _ hq)).2)

theorem isFn_fsq (q : V) : IsFn (fsq q) (dom q) := isFn_lam _

theorem isFn_snq (q : V) : IsFn (snq q) (dom q) := isFn_lam _

theorem dom_fsq (q : V) : dom (fsq q) = dom q := (isFn_lam _).dom_eq

theorem dom_snq (q : V) : dom (snq q) = dom q := (isFn_lam _).dom_eq

theorem app_fsq_of_mem {i : V} (hi : i ∈ dom q) : app (fsq q) i = pfst (app q i) := app_lam hi

theorem app_snq_of_mem {i : V} (hi : i ∈ dom q) : app (snq q) i = psnd (app q i) := app_lam hi

/-- A finite sequence of elements of `σ` that has all entries of `q`, and all entries of `t` in
`σ`. -/
theorem exists_merge {τ : V} (hq : q ∈ FinSeq σ) (ht : t ∈ FinSeq τ) : ∃ u, u ∈ FinSeq σ ∧
    (∀ i, i ∈ dom q → ∃ j, j ∈ dom u ∧ app u j = app q i) ∧
    ∀ i, i ∈ dom t → app t i ∈ σ → ∃ j, j ∈ dom u ∧ app u j = app t i := by
  refine FinSeq_induction_mem (Q := fun t => ∃ u, u ∈ FinSeq σ ∧
    (∀ i, i ∈ dom q → ∃ j, j ∈ dom u ∧ app u j = app q i) ∧
    ∀ i, i ∈ dom t → app t i ∈ σ → ∃ j, j ∈ dom u ∧ app u j = app t i)
    ⟨q, hq, fun i hi => ⟨i, hi, rfl⟩, fun i hi => ?_⟩ ?_ ht
  · obtain ⟨z, hz⟩ := mem_dom.1 hi
    exact (notMem_empty _ hz).elim
  · rintro t a ht ha ⟨u, hu, h1, h2⟩
    by_cases haσ : a ∈ σ
    · have h3 : ∀ {j}, j ∈ dom u → j ∈ dom (snoc u a) ∧ app (snoc u a) j = app u j := fun hj =>
        ⟨by rw [dom_snoc hu haσ]; exact mem_succ.2 (.inl hj), app_snoc hu haσ hj⟩
      refine ⟨snoc u a, snoc_mem_FinSeq hu haσ, fun i hi => ?_, fun i hi hiσ => ?_⟩
      · obtain ⟨j, hj, h4⟩ := h1 i hi
        exact ⟨j, (h3 hj).1, (h3 hj).2.trans h4⟩
      · rw [dom_snoc ht ha] at hi
        rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc ht ha hi] at hiσ ⊢
          obtain ⟨j, hj, h4⟩ := h2 i hi hiσ
          exact ⟨j, (h3 hj).1, (h3 hj).2.trans h4⟩
        · exact ⟨dom u, by rw [dom_snoc hu haσ]; exact mem_succ.2 (.inr rfl), by
            rw [app_snoc_dom hu haσ, app_snoc_dom ht ha]⟩
    · refine ⟨u, hu, h1, fun i hi hiσ => ?_⟩
      rw [dom_snoc ht ha] at hi
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc ht ha hi] at hiσ ⊢; exact h2 i hi hiσ
      · rw [app_snoc_dom ht ha] at hiσ; exact (haσ hiσ).elim

/-! ### Adding a definable element -/

/-- **Substitution of a definable element.** The formula `c`, with the parameters `t`, among them an
element `x` that `d` defines from `q`, is equivalent to a formula `c'` with the parameters `u`. The
code `c'` is the same for all structures. -/
theorem exists_subst {k l m f g : V} (hc : c ∈ Vs (omega : V)) (hd : d ∈ Vs (omega : V))
    (hk : k ∈ (omega : V)) (hl : l ∈ (omega : V)) (hm : m ∈ (omega : V)) (hf : IsFunc f l m)
    (hg : IsFunc g k (succ m)) : ∃ c', c' ∈ Vs (omega : V) ∧ ∀ M u q t x, u ∈ FinSeq M →
      q ∈ FinSeq M → t ∈ FinSeq M → dom u = m → dom q = l → dom t = k →
      (∀ i, i ∈ l → app u (app f i) = app q i) → (∀ i, i ∈ k → app (snoc u x) (app g i) = app t i) →
      DefBy M d q x → (u ∈ Sat M c' ↔ t ∈ Sat M c) := by
  obtain ⟨d', hd', h1⟩ := exists_rename_snoc hd hl hm hf
  obtain ⟨c₁, hc₁, h2⟩ := exists_rename c hc k (succ m) g hk (succ_mem_omega hm) hg
  refine ⟨cEx (cAnd d' c₁), cEx_mem (cAnd_mem hd' hc₁),
    fun M u q t x hu hq ht hdu hdq hdt h3 h4 h5 => ?_⟩
  have h6 : snoc u x ∈ Sat M c₁ ↔ t ∈ Sat M c := (h2 M t (snoc u x) ht (snoc_mem_FinSeq hu h5.1)
    hdt (by rw [dom_snoc hu h5.1, hdu]) h4).symm
  rw [mem_Sat_cEx hu, ← h6]
  constructor
  · rintro ⟨z, hz, h7⟩
    obtain ⟨h7, h8⟩ := (mem_Sat_cAnd (snoc_mem_FinSeq hu hz)).1 h7
    rwa [(h5.2 z hz).1 ((h1 M q u z hq hu hz hdq hdu h3).2 h7)] at h8
  · exact fun h7 => ⟨x, h5.1, (mem_Sat_cAnd (snoc_mem_FinSeq hu h5.1)).2
      ⟨(h1 M q u x hq hu h5.1 hdq hdu h3).1 ((h5.2 x h5.1).2 rfl), h7⟩⟩

namespace Cor

theorem mono (h : Cor M M' ρ) (hσ : σ ⊆ ρ) : Cor M M' σ :=
  ⟨Subset.trans hσ h.1, fun c hc q hq => h.2 c hc q (FinSeq_mono hσ _ hq)⟩

/-- If a formula with parameters defines `x` in `M`, and the same formula with the corresponding
parameters defines `x'` in `M'`, then the pair `⟨x, x'⟩` can be added to an elementary
correspondence. -/
theorem insert (h : Cor M M' σ) (hd : d ∈ Vs (omega : V)) (hq : q ∈ FinSeq σ)
    (hx : DefBy M d (fsq q) x) (hx' : DefBy M' d (snq q) x') :
    Cor M M' (σ ∪ upair (opair x x') (opair x x')) := by
  have hρ : σ ∪ upair (opair x x') (opair x x') ⊆ prod M M' := fun w hw => by
    rcases mem_union.1 hw with hw | hw
    · exact h.1 w hw
    · rw [mem_upair, or_self] at hw
      exact hw ▸ opair_mem_prod.2 ⟨hx.1, hx'.1⟩
  refine ⟨hρ, fun c hc t ht => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := exists_merge hq ht
  have htd := mem_FinSeq_dom ht
  have hud := mem_FinSeq_dom hu
  obtain ⟨f, hf, hf'⟩ := exists_fn_of_mem_omega (R := fun i j => j ∈ dom u ∧ app u j = app q i)
    (mem_FinSeq_dom hq).1 h1
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_mem_omega (R := fun i j =>
    (j ∈ dom u ∧ app u j = app t i) ∨ (j = dom u ∧ app t i = opair x x')) htd.1 fun i hi => by
      rcases mem_union.1 (htd.2.app_mem hi) with h3 | h3
      · obtain ⟨j, hj⟩ := h2 i hi h3
        exact ⟨j, .inl hj⟩
      · rw [mem_upair, or_self] at h3
        exact ⟨dom u, .inr ⟨rfl, h3⟩⟩
  obtain ⟨c', hc', h3⟩ := exists_subst hc hd htd.1 (mem_FinSeq_dom hq).1 hud.1
    (hf.isFunc fun i hi => (hf' i hi).1) (hg.isFunc fun i hi => mem_succ.2 ((hg' i hi).imp
      (fun h => h.1) fun h => h.1))
  have hu1 := fsq_mem_FinSeq h.1 hu
  have hu2 := snq_mem_FinSeq h.1 hu
  rw [← h3 M (fsq u) (fsq q) (fsq t) x hu1 (fsq_mem_FinSeq h.1 hq) (fsq_mem_FinSeq hρ ht)
      (dom_fsq _) (dom_fsq _) (dom_fsq _) (fun i hi => ?_) (fun i hi => ?_) hx,
    ← h3 M' (snq u) (snq q) (snq t) x' hu2 (snq_mem_FinSeq h.1 hq) (snq_mem_FinSeq hρ ht)
      (dom_snq _) (dom_snq _) (dom_snq _) (fun i hi => ?_) (fun i hi => ?_) hx']
  · exact h.2 c' hc' u hu
  · rw [app_snq_of_mem (hf' i hi).1, (hf' i hi).2, app_snq_of_mem hi]
  · rw [app_snq_of_mem hi]
    rcases hg' i hi with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [app_snoc hu2 hx'.1 (by rwa [dom_snq]), app_snq_of_mem h4, h5]
    · rw [h4, h5, ← dom_snq u, app_snoc_dom hu2 hx'.1, psnd_opair]
  · rw [app_fsq_of_mem (hf' i hi).1, (hf' i hi).2, app_fsq_of_mem hi]
  · rw [app_fsq_of_mem hi]
    rcases hg' i hi with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [app_snoc hu1 hx.1 (by rwa [dom_fsq]), app_fsq_of_mem h4, h5]
    · rw [h4, h5, ← dom_fsq u, app_snoc_dom hu1 hx.1, pfst_opair]

end Cor

/-! ### The definable closure of a correspondence -/

/-- The set of the pairs of an element of `M` and an element of `M'` that the same formula defines
from corresponding parameters. -/
noncomputable def corCl (M M' ρ : V) : V := sep (prod M M') fun w => ∃ d q, d ∈ Vs (omega : V) ∧
  q ∈ FinSeq ρ ∧ DefBy M d (fsq q) (pfst w) ∧ DefBy M' d (snq q) (psnd w)

@[defn] protected theorem DT.corCl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => corCl (f c) (g c) (h c) := by unfold SetModel.corCl; prove_def

theorem opair_mem_corCl : opair x x' ∈ corCl M M' ρ ↔ ∃ d q, d ∈ Vs (omega : V) ∧
    q ∈ FinSeq ρ ∧ DefBy M d (fsq q) x ∧ DefBy M' d (snq q) x' := by
  rw [corCl, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  exact ⟨fun h => h.2, fun ⟨d, q, hd, hq, h1, h2⟩ => ⟨⟨h1.1, h2.1⟩, d, q, hd, hq, h1, h2⟩⟩

theorem corCl_subset (M M' ρ : V) : corCl M M' ρ ⊆ prod M M' := fun w hw => by
  rw [corCl, mem_sep] at hw; exact hw.1

/-- **The definable closure of an elementary correspondence is an elementary correspondence.** -/
theorem Cor.corCl (h : Cor M M' ρ) : Cor M M' (corCl M M' ρ) := by
  refine ⟨corCl_subset _ _ _, fun c hc t ht => ?_⟩
  obtain ⟨σ, -, hσ, ht⟩ := FinSeq_induction_mem
    (Q := fun t => ∃ σ, ρ ⊆ σ ∧ Cor M M' σ ∧ t ∈ FinSeq σ)
    ⟨ρ, Subset.refl _, h, empty_mem_FinSeq _⟩ (fun t w _ hw ⟨σ, h1, h2, h3⟩ => by
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (corCl_subset _ _ _ w hw)
      obtain ⟨d, q, hd, hq, h4, h5⟩ := opair_mem_corCl.1 hw
      refine ⟨_, Subset.trans h1 fun z hz => mem_union.2 (.inl hz),
        h2.insert hd (FinSeq_mono h1 _ hq) h4 h5, snoc_mem_FinSeq (FinSeq_mono (fun z hz =>
          mem_union.2 (.inl hz)) _ h3) (mem_union.2 (.inr (by simp)))⟩) ht
  exact hσ.2 c hc t ht

theorem Cor.fst_mem (h : Cor M M' ρ) (hx : opair x x' ∈ ρ) : x ∈ M :=
  (opair_mem_prod.1 (h.1 _ hx)).1

theorem Cor.snd_mem (h : Cor M M' ρ) (hx : opair x x' ∈ ρ) : x' ∈ M' :=
  (opair_mem_prod.1 (h.1 _ hx)).2

/-- An assignment with one entry. -/
theorem app_snoc_empty (hx : x ∈ M) : app (snoc ∅ x) ∅ = x := by
  have h := app_snoc_dom (empty_mem_FinSeq M) hx
  rwa [show dom (∅ : V) = ∅ from eq_empty_iff.2 fun z hz => by
    obtain ⟨y, hy⟩ := mem_dom.1 hz; exact notMem_empty _ hy] at h

theorem dom_empty_eq : dom (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨y, hy⟩ := mem_dom.1 hz; exact notMem_empty _ hy

/-- The variable with the number `i < dom s` defines its value. -/
theorem defBy_var (hs : s ∈ FinSeq M) {i : V} (hi : i ∈ dom s) :
    DefBy M (cEq (dom s) i) s (app s i) := by
  refine ⟨(mem_FinSeq_dom hs).2.app_mem hi, fun z hz => ?_⟩
  rw [mem_Sat_cEq (snoc_mem_FinSeq hs hz), app_snoc_dom hs hz, app_snoc hs hz hi]

theorem Cor.subset_corCl (h : Cor M M' ρ) : ρ ⊆ SetModel.corCl M M' ρ := fun w hw => by
  obtain ⟨x, x', hx, hx', rfl⟩ := mem_prod.1 (h.1 w hw)
  have hq := snoc_mem_FinSeq (empty_mem_FinSeq ρ) hw
  have hd : dom (snoc ∅ (opair x x')) = succ ∅ := by
    rw [dom_snoc (empty_mem_FinSeq ρ) hw, dom_empty_eq]
  have h0 : (∅ : V) ∈ dom (snoc ∅ (opair x x')) := by rw [hd]; exact mem_succ.2 (.inr rfl)
  have h1 := defBy_var (fsq_mem_FinSeq h.1 hq) (i := ∅) (by rwa [dom_fsq])
  have h2 := defBy_var (snq_mem_FinSeq h.1 hq) (i := ∅) (by rwa [dom_snq])
  rw [app_fsq_of_mem h0, app_snoc_empty hw, pfst_opair, dom_fsq, hd] at h1
  rw [app_snq_of_mem h0, app_snoc_empty hw, psnd_opair, dom_snq, hd] at h2
  have h3 := succ_mem_omega (empty_mem_omega (V := V))
  exact opair_mem_corCl.2 ⟨_, _, cEq_mem (mem_Vs_omega_of_mem_omega h3)
    (mem_Vs_omega_of_mem_omega empty_mem_omega), hq, h1, h2⟩

/-- The existence of an element that `d` defines is expressed by a formula. -/
theorem exists_defBy_code {l : V} (hd : d ∈ Vs (omega : V)) (hl : l ∈ (omega : V)) :
    ∃ d', d' ∈ Vs (omega : V) ∧ ∀ M q, q ∈ FinSeq M → dom q = l →
      (q ∈ Sat M d' ↔ ∃ y, DefBy M d q y) := by
  have hid : IsFunc (lam l fun i => i) l (succ l) := (isFn_lam l).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_succ.2 (.inl hi)
  obtain ⟨e, he, h1⟩ := exists_rename_snoc hd hl (succ_mem_omega hl) hid
  refine ⟨cEx (cAll (cIff e (cEq (succ l) l))), cEx_mem (cAll_mem (cIff_mem he (cEq_mem
    (mem_Vs_omega_of_mem_omega (succ_mem_omega hl)) (mem_Vs_omega_of_mem_omega hl)))),
    fun M q hq hdq => ?_⟩
  rw [mem_Sat_cEx hq]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  have hqy := snoc_mem_FinSeq hq hy
  have hdy : dom (snoc q y) = succ l := by rw [dom_snoc hq hy, hdq]
  rw [mem_Sat_cAll hqy]
  refine forall₂_congr fun z hz => ?_
  rw [mem_Sat_cIff (snoc_mem_FinSeq hqy hz), mem_Sat_cEq (snoc_mem_FinSeq hqy hz), ← h1 M q _ z hq
    hqy hz hdq hdy fun i hi => by rw [app_lam hi, app_snoc hq hy (hdq ▸ hi)], ← hdy,
    app_snoc_dom hqy hz, app_snoc hqy hz (by rw [hdy]; exact mem_succ.2 (.inr rfl)), ← hdq,
    app_snoc_dom hq hy]

/-- Every element of `M` that is definable from the domain of an elementary correspondence has an
image in `M'`. -/
theorem Cor.exists_image (h : Cor M M' ρ) (hd : d ∈ Vs (omega : V)) (hq : q ∈ FinSeq ρ)
    (hx : DefBy M d (fsq q) x) :
    ∃ x', DefBy M' d (snq q) x' ∧ opair x x' ∈ SetModel.corCl M M' ρ := by
  obtain ⟨d', hd', h1⟩ := exists_defBy_code hd (mem_FinSeq_dom hq).1
  have h2 := (h.2 d' hd' q hq).1 ((h1 M _ (fsq_mem_FinSeq h.1 hq) (dom_fsq q)).2 ⟨x, hx⟩)
  obtain ⟨x', hx'⟩ := (h1 M' _ (snq_mem_FinSeq h.1 hq) (dom_snq q)).1 h2
  exact ⟨x', hx', opair_mem_corCl.2 ⟨d, q, hd, hq, hx, hx'⟩⟩

/-! ### Transfer of formulas -/

theorem fsq_snoc_pair (hρ : ρ ⊆ prod M M') (hq : q ∈ FinSeq ρ) (h : opair x x' ∈ ρ) :
    fsq (snoc q (opair x x')) = snoc (fsq q) x := by
  have h1 := opair_mem_prod.1 (hρ _ h)
  have h2 := fsq_mem_FinSeq hρ hq
  have h3 := (mem_FinSeq_dom (snoc_mem_FinSeq h2 h1.1)).2
  rw [dom_snoc h2 h1.1, dom_fsq, ← dom_snoc hq h] at h3
  refine (isFn_lam _).ext h3.isFn fun i hi => ?_
  rw [app_lam hi]
  rw [dom_snoc hq h] at hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc hq h hi, app_snoc h2 h1.1 (by rwa [dom_fsq]), app_fsq_of_mem hi]
  · rw [app_snoc_dom hq h, ← dom_fsq q, app_snoc_dom h2 h1.1, pfst_opair]

theorem snq_snoc_pair (hρ : ρ ⊆ prod M M') (hq : q ∈ FinSeq ρ) (h : opair x x' ∈ ρ) :
    snq (snoc q (opair x x')) = snoc (snq q) x' := by
  have h1 := opair_mem_prod.1 (hρ _ h)
  have h2 := snq_mem_FinSeq hρ hq
  have h3 := (mem_FinSeq_dom (snoc_mem_FinSeq h2 h1.2)).2
  rw [dom_snoc h2 h1.2, dom_snq, ← dom_snoc hq h] at h3
  refine (isFn_lam _).ext h3.isFn fun i hi => ?_
  rw [app_lam hi]
  rw [dom_snoc hq h] at hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc hq h hi, app_snoc h2 h1.2 (by rwa [dom_snq]), app_snq_of_mem hi]
  · rw [app_snoc_dom hq h, ← dom_snq q, app_snoc_dom h2 h1.2, psnd_opair]

theorem fsq_empty : fsq (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
  rw [fsq, lam, mem_repl, dom_empty_eq] at hz
  obtain ⟨y, hy, -⟩ := hz
  exact notMem_empty _ hy

theorem snq_empty : snq (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
  rw [snq, lam, mem_repl, dom_empty_eq] at hz
  obtain ⟨y, hy, -⟩ := hz
  exact notMem_empty _ hy

/-- Corresponding elements satisfy the same formulas of the language of set theory. -/
theorem Cor.rIn_iff (h : Cor M M' ρ) {n : ℕ} (φ : L.BoundedFormula Empty n) {c c' : Fin n → V}
    (hc : ∀ i, opair (c i) (c' i) ∈ ρ) : RIn M φ c ↔ RIn M' φ c' := by
  have key : ∀ {n : ℕ} {c c' : Fin n → V}, (∀ i, opair (c i) (c' i) ∈ ρ) →
      sq (fun i => opair (c i) (c' i)) ∈ FinSeq ρ ∧ fsq (sq fun i => opair (c i) (c' i)) = sq c ∧
        snq (sq fun i => opair (c i) (c' i)) = sq c' := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨empty_mem_FinSeq _, fsq_empty, snq_empty⟩
    | succ n ih =>
      intro c c' hc
      obtain ⟨h1, h2, h3⟩ := ih (c := fun i => c i.castSucc) (c' := fun i => c' i.castSucc)
        fun i => hc i.castSucc
      refine ⟨snoc_mem_FinSeq h1 (hc _), ?_, ?_⟩
      · rw [sq, fsq_snoc_pair h.1 h1 (hc _), h2]; rfl
      · rw [sq, snq_snoc_pair h.1 h1 (hc _), h3]; rfl
  obtain ⟨h1, h2, h3⟩ := key hc
  rw [← sq_mem_Sat φ fun i => h.fst_mem (hc i), ← sq_mem_Sat φ fun i => h.snd_mem (hc i), ← h2,
    ← h3]
  exact h.2 _ (code_mem_Vs φ) _ h1

/-- Corresponding elements of two models of ZF have the same uniformly definable properties. -/
theorem Cor.up_iff (h : Cor M M' ρ) [IsZF (setSub M)] [IsZF (setSub M')] {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P) {c : Fin n → setSub M}
    {c' : Fin n → setSub M'} (hc : ∀ i, opair (c i : V) (c' i) ∈ ρ) :
    P ⟨setSub M⟩ c ↔ P ⟨setSub M'⟩ c' := by
  obtain ⟨φ, hφ⟩ := hP
  rw [hφ, hφ, ← SetModel.rIn_iff, ← SetModel.rIn_iff]
  exact h.rIn_iff φ hc

theorem Cor.eq_iff (h : Cor M M' ρ) (hx : opair x x' ∈ ρ) (hy : opair y y' ∈ ρ) :
    x = y ↔ x' = y' := by
  have h1 := h.rIn_iff (n := 2) (.equal (.var (.inr 0)) (.var (.inr 1))) (c := ![x, y])
    (c' := ![x', y']) fun i => by fin_cases i <;> [exact hx; exact hy]
  exact h1

theorem Cor.mem_iff (h : Cor M M' ρ) (hx : opair x x' ∈ ρ) (hy : opair y y' ∈ ρ) :
    x ∈ y ↔ x' ∈ y' := by
  have h1 := h.rIn_iff (n := 2) ((Term.var (.inr 0)) ∈' (Term.var (.inr 1))) (c := ![x, y])
    (c' := ![x', y']) fun i => by fin_cases i <;> [exact hx; exact hy]
  exact h1

/-- **A total elementary correspondence between two transitive sets is the identity.** -/
theorem Cor.eq_of_total (h : Cor M M' ρ) (hM : IsTrans M) (hM' : IsTrans M')
    (h1 : ∀ x, x ∈ M → ∃ x', opair x x' ∈ ρ) (h2 : ∀ x', x' ∈ M' → ∃ x, opair x x' ∈ ρ) :
    ∀ x x', opair x x' ∈ ρ → x = x' := by
  refine fun x => mem_induction (P := fun x => ∀ x', opair x x' ∈ ρ → x = x') (by prove_def)
    (fun x ih x' hx => ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩) x
  · obtain ⟨y', hy'⟩ := h1 y (hM x (h.fst_mem hx) y hy)
    rw [ih y hy y' hy']
    exact (h.mem_iff hy' hx).1 hy
  · obtain ⟨z, hz⟩ := h2 y (hM' x' (h.snd_mem hx) y hy)
    have h3 := (h.mem_iff hz hx).2 hy
    rwa [← ih z h3 y hz]

theorem Cor.eq_sets_of_total (h : Cor M M' ρ) (hM : IsTrans M) (hM' : IsTrans M')
    (h1 : ∀ x, x ∈ M → ∃ x', opair x x' ∈ ρ) (h2 : ∀ x', x' ∈ M' → ∃ x, opair x x' ∈ ρ) :
    M = M' := by
  have h3 := h.eq_of_total hM hM' h1 h2
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨x', hx'⟩ := h1 x hx
    exact h3 x x' hx' ▸ h.snd_mem hx'
  · obtain ⟨z, hz⟩ := h2 x hx
    exact h3 z x hz ▸ h.fst_mem hz

/-! ### Lifts of sequences -/

/-- A finite sequence of elements of the domain of `ρ` is the first side of a sequence of pairs. -/
theorem exists_fsq_eq (h : ∀ a, a ∈ σ → ∃ b, opair a b ∈ ρ) (hs : s ∈ FinSeq σ) :
    ∃ q, q ∈ FinSeq ρ ∧ fsq q = s := by
  obtain ⟨hd, hs⟩ := mem_FinSeq_dom hs
  obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun i z => opair (app s i) z ∈ ρ) hd
    fun i hi => h _ (hs.app_mem hi)
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s) fun i => opair (app s i) (app g i) := ⟨_, rfl⟩
  have h1 : dom q = dom s := hq ▸ (isFn_lam _).dom_eq
  have h2 : ∀ i, i ∈ dom s → app q i = opair (app s i) (app g i) := fun i hi => hq ▸ app_lam hi
  refine ⟨q, mem_FinSeq_of_isFunc hd ((hq ▸ isFn_lam _ : IsFn q (dom s)).isFunc fun i hi => ?_),
    (h1 ▸ isFn_fsq q).ext hs.isFn fun i hi => ?_⟩
  · rw [h2 i hi]; exact hg i hi
  · rw [app_fsq_of_mem (h1.symm ▸ hi), h2 i hi, pfst_opair]

/-- Corresponding elements are defined by the same formula from corresponding parameters. -/
theorem Cor.defBy_snd (h : Cor M M' ρ) (hd : d ∈ Vs (omega : V)) (hq : q ∈ FinSeq ρ)
    (hx : DefBy M d (fsq q) x) (hxx : opair x x' ∈ ρ) : DefBy M' d (snq q) x' := by
  obtain ⟨z, hz, -⟩ := h.exists_image hd hq hx
  have h1 := (h.2 d hd _ (snoc_mem_FinSeq hq hxx)).1 (by
    rw [fsq_snoc_pair h.1 hq hxx]; exact (hx.2 x hx.1).2 rfl)
  rw [snq_snoc_pair h.1 hq hxx] at h1
  rwa [(hz.2 x' (h.snd_mem hxx)).1 h1]

/-- An elementary correspondence that extends `ρ` agrees with the definable closure of `ρ`. -/
theorem Cor.eq_of_corCl {τ x'' : V} (h : Cor M M' τ) (hρ : ρ ⊆ τ)
    (h1 : opair x x' ∈ SetModel.corCl M M' ρ) (h2 : opair x x'' ∈ τ) : x'' = x' := by
  obtain ⟨d, q, hd, hq, h3, h4⟩ := opair_mem_corCl.1 h1
  exact (h.defBy_snd hd (FinSeq_mono hρ _ hq) h3 h2).unique h4

/-- The definable closure of the converse of `ρ`. -/
theorem corCl_swap (hσ : σ ⊆ prod M' M) (h : ∀ y y', opair y' y ∈ σ → opair y y' ∈ ρ)
    (hx : opair x' x ∈ corCl M' M σ) : opair x x' ∈ corCl M M' ρ := by
  obtain ⟨d, q, hd, hq, h1, h2⟩ := opair_mem_corCl.1 hx
  obtain ⟨hdq, hq⟩ := mem_FinSeq_dom hq
  obtain ⟨r, hr⟩ : ∃ r, r = lam (dom q) fun i => opair (psnd (app q i)) (pfst (app q i)) :=
    ⟨_, rfl⟩
  have h3 : dom r = dom q := hr ▸ (isFn_lam _).dom_eq
  have h4 : ∀ i, i ∈ dom q → app r i = opair (psnd (app q i)) (pfst (app q i)) :=
    fun i hi => hr ▸ app_lam hi
  have h5 : fsq r = snq q := (h3 ▸ isFn_fsq r).ext (isFn_snq q) fun i hi => by
    rw [app_fsq_of_mem (h3.symm ▸ hi), h4 i hi, pfst_opair, app_snq_of_mem hi]
  have h6 : snq r = fsq q := (h3 ▸ isFn_snq r).ext (isFn_fsq q) fun i hi => by
    rw [app_snq_of_mem (h3.symm ▸ hi), h4 i hi, psnd_opair, app_fsq_of_mem hi]
  refine opair_mem_corCl.2 ⟨d, r, hd, mem_FinSeq_of_isFunc hdq
    ((hr ▸ isFn_lam _ : IsFn r (dom q)).isFunc fun i hi => ?_), h5 ▸ h2, h6 ▸ h1⟩
  obtain ⟨a, b, -, -, h7⟩ := mem_prod.1 (hσ _ (hq.app_mem hi))
  rw [h4 i hi, h7, pfst_opair, psnd_opair]
  exact h _ _ (h7 ▸ hq.app_mem hi)

end SetModel
