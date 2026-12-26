module

public import Larson2012.Sharps.RemarkableIndiscernibles

/-!
# The indiscernibles of the models `Γ(B, α)` are remarkable (Section 7)

If the order type of the set `I` of indiscernibles of a model `Γ(B, α)` is a limit of limit
ordinals, then `I` is a set of remarkable indiscernibles in the sense of `IsRem`: an ordinal
below `e(m)` that is definable from an increasing sequence `e` is defined by the same formula from
every sequence that agrees with `e` below `m` (`IsEM.isRem`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A B β I N e e' c p m x x' ζ : V}

/-- The pairs of the values of two sequences of length `N`. -/
noncomputable def seqPairs (N e e' : V) : V := repl N fun k => opair (app e k) (app e' k)

theorem mem_seqPairs {w : V} : w ∈ seqPairs N e e' ↔ ∃ k, k ∈ N ∧ w = opair (app e k) (app e' k) := by
  rw [seqPairs, mem_repl (by prove_def)]

theorem opair_mem_seqPairs {k : V} (hk : k ∈ N) : opair (app e k) (app e' k) ∈ seqPairs N e e' :=
  mem_seqPairs.2 ⟨k, hk, rfl⟩

theorem seqPairs_subset {S S' : V} (he : IsIncr e N S) (he' : IsIncr e' N S') :
    seqPairs N e e' ⊆ prod S S' := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := mem_seqPairs.1 hw
  exact opair_mem_prod.2 ⟨he.1.app_mem hk, he'.1.app_mem hk⟩

/-- An increasing sequence of ordinals preserves and reflects the order. -/
theorem IsIncr.mem_iff {S i j : V} (hN : IsOrd N) (he : IsIncr e N S) (hi : i ∈ N) (hj : j ∈ N) :
    app e i ∈ app e j ↔ i ∈ j := by
  refine ⟨fun h => ?_, he.2 i j hj⟩
  rcases (hN.mem hi).trichotomy (hN.mem hj) with h1 | rfl | h1
  · exact h1
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (he.2 j i hi h1)).elim

theorem presMem_seqPairs {S S' : V} (hN : IsOrd N) (he : IsIncr e N S) (he' : IsIncr e' N S') :
    PresMem (seqPairs N e e') :=
  fun a a' b b' ha hb => by
    obtain ⟨i, hi, h1⟩ := mem_seqPairs.1 ha
    obtain ⟨j, hj, h2⟩ := mem_seqPairs.1 hb
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    rw [he.mem_iff hN hi hj, he'.mem_iff hN hi hj]

/-- Two elements that are defined by the same formula from the assignments for `e` and `e'`
correspond, if the values of `e` and `e'` do. -/
theorem opair_mem_corCl_of_interp {M M' ρ : V} (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hN : N ∈ (omega : V)) (hAρ : idR A ⊆ ρ) (hρ : ∀ k, k ∈ N → opair (app e k) (app e' k) ∈ ρ)
    (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ N)) (hx : DefBy M c (interp e p) x)
    (hx' : DefBy M' c (interp e' p) x') : opair x x' ∈ corCl M M' ρ := by
  obtain ⟨q, hq, h1, h2⟩ := exists_interp_eq hA hAρ hN hρ hp
  exact opair_mem_corCl.2 ⟨c, q, hc, hq, h1 ▸ hx, h2 ▸ hx'⟩

/-- A finite sequence of pairs of equal elements of `A` and of pairs of the values of `e` and `e'`
consists of the assignments that one sequence of constants gives under `e` and `e'`. -/
theorem exists_interp_of_seqPairs {q : V} (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hN : N ∈ (omega : V)) (hq : q ∈ FinSeq (idR A ∪ seqPairs N e e')) :
    ∃ p, p ∈ FinSeq (A ∪ N) ∧ interp e p = fsq q ∧ interp e' p = snq q := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom hq
  obtain ⟨p, hp, h1⟩ := exists_fn_of_mem_omega (R := fun i t =>
    (t ∈ A ∧ app q i = opair t t) ∨ (t ∈ N ∧ app q i = opair (app e t) (app e' t))) hd
      fun i hi => by
        rcases mem_union.1 (hq.app_mem hi) with h1 | h1
        · obtain ⟨a, b, -, -, h2⟩ := mem_prod.1 (idR_subset _ h1)
          obtain ⟨ha, rfl⟩ := opair_mem_idR.1 (h2 ▸ h1)
          exact ⟨_, .inl ⟨ha, h2⟩⟩
        · obtain ⟨k, hk, h2⟩ := mem_seqPairs.1 h1
          exact ⟨k, .inr ⟨hk, h2⟩⟩
  have hp' : p ∈ FinSeq (A ∪ N) := mem_FinSeq_of_isFunc hd (hp.isFunc fun i hi =>
    mem_union.2 ((h1 i hi).imp (fun h => h.1) fun h => h.1))
  have h2 : ∀ f : V, IsFn (interp f p) (dom q) := fun f => hp.dom_eq ▸ isFn_interp f p
  refine ⟨p, hp', (h2 e).ext (isFn_fsq q) fun i hi => ?_, (h2 e').ext (isFn_snq q) fun i hi => ?_⟩
  all_goals
    have hi' : i ∈ dom p := hp.dom_eq.symm ▸ hi
    first
      | rw [app_fsq_of_mem hi]
        rcases h1 i hi with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [app_interp_real hi' (hA _ h2), h3, pfst_opair]
        · rw [app_interp_omega hi' (mem_omega_subset hN _ h2), h3, pfst_opair]
      | rw [app_snq_of_mem hi]
        rcases h1 i hi with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [app_interp_real hi' (hA _ h2), h3, psnd_opair]
        · rw [app_interp_omega hi' (mem_omega_subset hN _ h2), h3, psnd_opair]

/-- Every element that is defined from the values of `e` corresponds to an element that is defined
from the values of `e'`. -/
theorem _root_.SetModel.Cor.exists_image_of_interp {M M' ρ : V} (hC : Cor M M' ρ)
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V)) (hAρ : idR A ⊆ ρ)
    (hρ : ∀ k, k ∈ N → opair (app e k) (app e' k) ∈ ρ) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) (hx : DefBy M c (interp e p) x) :
    ∃ x', DefBy M' c (interp e' p) x' ∧ opair x x' ∈ corCl M M' ρ := by
  obtain ⟨q, hq, h1, h2⟩ := exists_interp_eq hA hAρ hN hρ hp
  obtain ⟨x', h3, h4⟩ := hC.exists_image hc hq (h1.symm ▸ hx)
  exact ⟨x', h2 ▸ h3, h4⟩

namespace IsEM

variable (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V))

include h hA in
/-- An element below the limit indiscernible `e(m)` that is defined from the values of `e` is
defined by the same formula from the values of a sequence `e'` that agrees with `e` below `m`, if
`e(m) ≤ e'(m)`. -/
theorem eq_of_limit (hN : N ∈ (omega : V)) (hm : m ∈ N) (he : IsIncr e N I) (he' : IsIncr e' N I)
    (hee : ∀ i, i ∈ m → app e i = app e' i) (hl : IsLim (ot (I ∩ app e m)))
    (hle : app e m ⊆ app e' m) (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ N))
    (hx : DefBy (Lv A β) c (interp e p) x) (hx' : DefBy (Lv A β) c (interp e' p) x')
    (hxm : x ∈ app e m) : x = x' := by
  have hNO := isOrd_of_mem_omega hN
  have hIO := h.isOrd_mem
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = seqPairs N e e' ∪ idR (I ∩ app e m) := ⟨_, rfl⟩
  have hmO := hIO _ (he.1.app_mem hm)
  -- the indices of the values below `e(m)`
  have h1 : ∀ k, k ∈ N → (k ∈ m ∧ app e' k = app e k ∧ app e k ∈ app e m) ∨
      (app e m ⊆ app e k ∧ app e m ⊆ app e' k) := fun k hk => by
    rcases (hNO.mem hk).mem_or_subset (hNO.mem hm) with h2 | h2
    · exact .inl ⟨h2, (hee k h2).symm, he.2 _ _ hm h2⟩
    · rcases ((hNO.mem hm).subset_iff (hNO.mem hk)).1 h2 with h3 | rfl
      · exact .inr ⟨(hIO _ (he.1.app_mem hk)).1 _ (he.2 _ _ hk h3),
          Subset.trans hle ((hIO _ (he'.1.app_mem hk)).1 _ (he'.2 _ _ hk h3))⟩
      · exact .inr ⟨Subset.refl _, hle⟩
  have h2 : ∀ k z, k ∈ N → z ∈ app e m → ((z ∈ app e k ↔ z ∈ app e' k) ∧
      (app e k ∈ z ↔ app e' k ∈ z)) := fun k z hk hz => by
    rcases h1 k hk with ⟨-, h3, -⟩ | ⟨h3, h4⟩
    · rw [h3]; exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_true (h3 z hz) (h4 z hz), iff_of_false (fun h5 => mem_asymm h5 (h3 z hz))
        fun h5 => mem_asymm h5 (h4 z hz)⟩
  have hm' : PresMem σ := fun a a' b b' ha hb => by
    rw [hσ, mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact presMem_seqPairs hNO he he' a a' b b' ha hb
    · obtain ⟨k, hk, h3⟩ := mem_seqPairs.1 ha
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      obtain ⟨hb, rfl⟩ := opair_mem_idR.1 hb
      exact (h2 k _ hk (mem_inter.1 hb).2).2
    · obtain ⟨k, hk, h3⟩ := mem_seqPairs.1 hb
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      obtain ⟨ha, rfl⟩ := opair_mem_idR.1 ha
      exact (h2 k _ hk (mem_inter.1 ha).2).1
    · exact presMem_idR _ a a' b b' ha hb
  have hC := (h.cor h hA (σ := σ) (fun w hw => by
    rw [hσ, mem_union] at hw
    rcases hw with hw | hw
    · exact seqPairs_subset he he' w hw
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      exact opair_mem_prod.2 ⟨(mem_inter.1 ha).1, (mem_inter.1 hb).1⟩) hm').corCl
  obtain ⟨d, s, hd, hs, h3⟩ := h.exists_defBy_below hA (he.1.app_mem hm) hl hxm
  obtain ⟨q, hq, h4, h5⟩ := exists_diag hs
  have hq' : q ∈ FinSeq (idR A ∪ σ) := FinSeq_mono (fun w hw => by
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨-, rfl⟩ := opair_mem_idR.1 hw
    exact mem_union.2 ((mem_union.1 ha).imp (fun h => opair_mem_idR.2 ⟨h, rfl⟩) fun h =>
      hσ ▸ mem_union.2 (.inr (opair_mem_idR.2 ⟨h, rfl⟩)))) _ hq
  exact (hC.eq_iff (opair_mem_corCl.2 ⟨d, q, hd, hq', h4 ▸ h3, h5 ▸ h3⟩)
    (opair_mem_corCl_of_interp hA hN (fun w hw => mem_union.2 (.inl hw)) (fun k hk =>
      mem_union.2 (.inr (hσ ▸ mem_union.2 (.inl (opair_mem_seqPairs hk))))) hc hp hx hx')).1 rfl

variable (hl : IsLim (ot I)) (hL : ∀ ξ, ξ ∈ I → ∃ ι, ι ∈ I ∧ ξ ∈ ι ∧ IsLim (ot (I ∩ ι)))

include h hL in
/-- A sequence that agrees with `e` below `m`, and whose other values are above a given
indiscernible and have limit indices. -/
theorem exists_far (hN : N ∈ (omega : V)) (hmN : m ∈ N) (he : IsIncr e N I) (hζ : ζ ∈ I)
    (heζ : ∀ k, k ∈ N → app e k ∈ ζ) : ∃ e', IsIncr e' N I ∧ (∀ k, k ∈ m → app e' k = app e k) ∧
      ∀ k, k ∈ N → k ∉ m → ζ ∈ app e' k ∧ IsLim (ot (I ∩ app e' k)) := by
  have hNO := isOrd_of_mem_omega hN
  obtain ⟨J, hJ⟩ : ∃ J, ∀ ι, ι ∈ J ↔ ι ∈ I ∧ ζ ∈ ι ∧ IsLim (ot (I ∩ ι)) :=
    ⟨sep I fun ι => ζ ∈ ι ∧ IsLim (ot (I ∩ ι)), fun ι => mem_sep (by prove_def)⟩
  have hJO : ∀ a, a ∈ J → IsOrd a := fun a ha => h.isOrd_mem a ((hJ a).1 ha).1
  obtain ⟨f, hf, -⟩ := IsIncr.exists_extend (e := lam ∅ id) (m := ∅) hJO (isLim_ot hJO (by
      obtain ⟨ι, h1, h2, h3⟩ := hL ζ hζ; exact ⟨ι, (hJ ι).2 ⟨h1, h2, h3⟩⟩) fun a ha => by
      obtain ⟨h1, h2, -⟩ := (hJ a).1 ha
      obtain ⟨ι, h3, h4, h5⟩ := hL a h1
      exact ⟨ι, (hJ ι).2 ⟨h3, (h.isOrd_mem ι h3).1 _ h4 _ h2, h5⟩, h4⟩) empty_mem_omega
    ⟨(isFn_lam _).isFunc fun i hi => (notMem_empty _ hi).elim, fun i j hj =>
      (notMem_empty _ hj).elim⟩ hN fun z hz => (notMem_empty _ hz).elim
  obtain ⟨E, hE⟩ : ∃ E, E = lam N fun k => cases (k ∈ m) (app e k) (app f k) := ⟨_, rfl⟩
  have h1 : ∀ k, k ∈ m → app E k = app e k := fun k hk => by
    rw [hE, app_lam (hNO.1 _ hmN _ hk), cases_pos hk]
  have h2 : ∀ k, k ∈ N → k ∉ m → app E k = app f k := fun k hk hkm => by
    rw [hE, app_lam hk, cases_neg hkm]
  have h3 : ∀ k, k ∈ N → k ∉ m → app E k ∈ I ∧ ζ ∈ app E k ∧ IsLim (ot (I ∩ app E k)) :=
    fun k hk hkm => h2 k hk hkm ▸ (hJ _).1 (hf.1.app_mem hk)
  refine ⟨E, ⟨(hE ▸ isFn_lam _ : IsFn E N).isFunc fun k hk => ?_, fun i j hj hij => ?_⟩, h1,
    fun k hk hkm => (h3 k hk hkm).2⟩
  · by_cases hkm : k ∈ m
    · rw [h1 k hkm]; exact he.1.app_mem hk
    · exact (h3 k hk hkm).1
  · have hi := hNO.1 _ hj _ hij
    by_cases hjm : j ∈ m
    · rw [h1 j hjm, h1 i ((hNO.mem hmN).1 _ hjm _ hij)]; exact he.2 _ _ hj hij
    · by_cases him : i ∈ m
      · rw [h1 i him]
        exact (h.isOrd_mem _ (h3 j hj hjm).1).1 _ (h3 j hj hjm).2.1 _ (heζ i hi)
      · rw [h2 i hi him, h2 j hj hjm]; exact hf.2 _ _ hj hij

include h hA hl hL in
/-- An element below `e(m)` that is defined from the values of `e` is defined by the same formula
from the values of a sequence with far values. -/
theorem eq_of_far {ε : V} (hN : N ∈ (omega : V)) (hm : m ∈ N) (he : IsIncr e N I)
    (hε : IsIncr ε N I) (h1 : ∀ k, k ∈ m → app ε k = app e k) (h2 : ∀ k, k ∈ N → k ∉ m →
      (∀ l, l ∈ N → app e l ∈ app ε k) ∧ IsLim (ot (I ∩ app ε k)))
    (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ N)) (hx : DefBy (Lv A β) c (interp e p) x)
    {y : V} (hy : DefBy (Lv A β) c (interp ε p) y) (hxm : x ∈ app e m) : x = y := by
  have hNO := isOrd_of_mem_omega hN
  have hIO := h.isOrd_mem
  -- a sequence that is far from `ε`
  obtain ⟨ζ, hζ, hεζ⟩ := hε.exists_above hIO hl hN
  obtain ⟨F, hF, h3, h4⟩ := h.exists_far hL hN hm hε hζ hεζ
  have h5 : ∀ {k : V}, k ∈ N → k ∉ m → ∀ l, l ∈ N → app ε l ∈ app F k := fun hk hkm l hl =>
    (hIO _ (hF.1.app_mem hk)).1 _ (h4 _ hk hkm).1 _ (hεζ l hl)
  -- the correspondence of `e` and `ε`, and of `ε` and `F`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = seqPairs N e ε ∪ seqPairs N ε F := ⟨_, rfl⟩
  have hcross : ∀ i j, i ∈ N → j ∈ N → ((app e i ∈ app ε j ↔ app ε i ∈ app F j) ∧
      (app ε j ∈ app e i ↔ app F j ∈ app ε i)) := fun i j hi hj => by
    by_cases hjm : j ∈ m
    · rw [h3 j hjm, h1 j hjm, he.mem_iff hNO hi hj, ← h1 j hjm, hε.mem_iff hNO hi hj, h1 j hjm,
        he.mem_iff hNO hj hi, ← h1 j hjm, hε.mem_iff hNO hj hi]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h6 := (h2 j hj hjm).1 i hi
      have h7 := h5 hj hjm i hi
      exact ⟨iff_of_true h6 h7, iff_of_false (mem_asymm h6) (mem_asymm h7)⟩
  have hm' : PresMem σ := fun a a' b b' ha hb => by
    rw [hσ, mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact presMem_seqPairs hNO he hε a a' b b' ha hb
    · obtain ⟨i, hi, h6⟩ := mem_seqPairs.1 ha
      obtain ⟨j, hj, h7⟩ := mem_seqPairs.1 hb
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h7
      exact (hcross i j hi hj).1
    · obtain ⟨i, hi, h6⟩ := mem_seqPairs.1 ha
      obtain ⟨j, hj, h7⟩ := mem_seqPairs.1 hb
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h7
      exact (hcross j i hj hi).2
    · exact presMem_seqPairs hNO hε hF a a' b b' ha hb
  have hC := h.cor h hA (σ := σ) (fun w hw => by
    rw [hσ, mem_union] at hw
    exact hw.elim (seqPairs_subset he hε w) (seqPairs_subset hε hF w)) hm'
  have hAσ : idR A ⊆ idR A ∪ σ := fun w hw => mem_union.2 (.inl hw)
  have h6 : ∀ k, k ∈ N → opair (app e k) (app ε k) ∈ idR A ∪ σ := fun k hk =>
    mem_union.2 (.inr (hσ ▸ mem_union.2 (.inl (opair_mem_seqPairs hk))))
  have h7 : ∀ k, k ∈ N → opair (app ε k) (app F k) ∈ idR A ∪ σ := fun k hk =>
    mem_union.2 (.inr (hσ ▸ mem_union.2 (.inr (opair_mem_seqPairs hk))))
  -- the element that is defined from the values of `F`
  obtain ⟨y', hy', hyy⟩ := hC.exists_image_of_interp hA hN hAσ h7 hc hp hy
  have hxy := opair_mem_corCl_of_interp hA hN hAσ h6 hc hp hx hy
  have h8 := h2 m hm (mem_irrefl m)
  have hym : y ∈ app ε m := (hC.corCl.mem_iff hxy (hC.subset_corCl _ (h6 m hm))).1 hxm
  obtain rfl := h.eq_of_limit hA hN hm hε hF (fun i hi => (h3 i hi).symm) h8.2
    ((hIO _ (hF.1.app_mem hm)).1 _ (h5 hm (mem_irrefl m) m hm)) hc hp hy hy' hym
  exact (hC.corCl.eq_iff hxy hyy).2 rfl

include h hA hl hL in
/-- **The indiscernibles of a model `Γ(B, α)` are remarkable**, if there are limit indices above all
indices. -/
theorem isRem : IsRem A β I where
  subset := h.subset
  unbounded := h.unbounded hl
  indisc N e e' c p hN he he' hc hp :=
    (h.theory N e c p hN he hc hp).symm.trans (h.theory N e' c p hN he' hc hp)
  remarkable N m e e' c p x x' hN hm he he' hee hc hp hx hx' hxm := by
    have hNO := isOrd_of_mem_omega hN
    have hIO := h.isOrd_mem
    obtain ⟨ζ, hζ, h1⟩ := he.exists_above hIO hl hN
    obtain ⟨ζ', hζ', h2⟩ := he'.exists_above hIO hl hN
    obtain ⟨ξ, hξ, h3, h4⟩ : ∃ ξ, ξ ∈ I ∧ ζ ⊆ ξ ∧ ζ' ⊆ ξ := by
      rcases (hIO ζ hζ).mem_or_subset (hIO ζ' hζ') with h3 | h3
      exacts [⟨ζ', hζ', (hIO ζ' hζ').1 _ h3, Subset.refl _⟩, ⟨ζ, hζ, Subset.refl _, h3⟩]
    obtain ⟨E, hE, h5, h6⟩ := h.exists_far hL hN hm he hξ fun k hk => h3 _ (h1 k hk)
    have hC := h.cor h hA (σ := seqPairs N e E) (seqPairs_subset he hE) (presMem_seqPairs hNO he hE)
    have hAσ : ∀ {σ : V}, idR A ⊆ idR A ∪ σ := fun w hw => mem_union.2 (.inl hw)
    have hσ : ∀ {f f' : V}, ∀ k, k ∈ N → opair (app f k) (app f' k) ∈ idR A ∪ seqPairs N f f' :=
      fun k hk => mem_union.2 (.inr (opair_mem_seqPairs hk))
    obtain ⟨y, hy, -⟩ := hC.exists_image_of_interp hA hN hAσ hσ hc hp hx
    have hC' := h.cor h hA (σ := seqPairs N e e') (seqPairs_subset he he')
      (presMem_seqPairs hNO he he')
    have hxm' : x' ∈ app e' m := (hC'.corCl.mem_iff (opair_mem_corCl_of_interp hA hN hAσ hσ hc hp
      hx hx') (hC'.subset_corCl _ (hσ m hm))).1 hxm
    have h7 : ∀ {f : V}, (∀ l, l ∈ N → app f l ∈ ξ) → ∀ k, k ∈ N → k ∉ m →
        (∀ l, l ∈ N → app f l ∈ app E k) ∧ IsLim (ot (I ∩ app E k)) := fun hf k hk hkm =>
      ⟨fun l hl => (hIO _ (hE.1.app_mem hk)).1 _ (h6 k hk hkm).1 _ (hf l hl), (h6 k hk hkm).2⟩
    exact (h.eq_of_far hA hl hL hN hm he hE h5 (h7 fun l hl => h3 _ (h1 l hl)) hc hp hx hy
      hxm).trans (h.eq_of_far hA hl hL hN hm he' hE (fun k hk => (h5 k hk).trans (hee k hk))
        (h7 fun l hl => h4 _ (h2 l hl)) hc hp hx' hy hxm').symm

include h hA hl hL in
/-- The theory of the indiscernibles of a model `Γ(B, α)` is `B`. -/
theorem emTh_eq (hB : B ⊆ sentences A) : emTh A β I = B := by
  have hR := h.isRem hA hl hL
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  all_goals
    have hzs : z ∈ sentences A := by first | exact emTh_subset A β I z hz | exact hB z hz
    obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hzs
    obtain ⟨N, hN, hp⟩ := exists_mem_FinSeq_union hp
    obtain ⟨e, he, -⟩ := IsIncr.exists_extend (e := lam ∅ id) (m := ∅) h.isOrd_mem hl
      empty_mem_omega ⟨(isFn_lam _).isFunc fun i hi => (notMem_empty _ hi).elim, fun i j hj =>
        (notMem_empty _ hj).elim⟩ hN fun z hz => (notMem_empty _ hz).elim
  · exact (h.theory N e c p hN he hc hp).2 ((hR.mem_emTh_iff hA hN he hc hp).1 hz)
  · exact (hR.mem_emTh_iff hA hN he hc hp).2 ((h.theory N e c p hN he hc hp).1 hz)

end IsEM

/-- If the order type of the set of indiscernibles is an uncountable cardinal, then there are limit
indices above all indices. -/
theorem IsEM.exists_limit_index {V : Type u} [L.Structure V] [IsZFC V] {A B β I κ : V}
    (h : IsEM A B β I) (hκ : IsCard κ) (hω : omega ∈ κ) (hI : ot I = κ) :
    IsLim (ot I) ∧ ∀ ξ, ξ ∈ I → ∃ ι, ι ∈ I ∧ ξ ∈ ι ∧ IsLim (ot (I ∩ ι)) := by
  have hκO : ∀ a, a ∈ κ → IsOrd a := fun a ha => hκ.1.mem ha
  obtain ⟨φ, hφ⟩ := h.exists_isFrame hκO (by rw [hI, ot_of_isOrd hκ.1])
  refine ⟨hI ▸ ?_, fun ξ hξ => ?_⟩
  · refine ⟨hκ.1, ⟨_, hω⟩, fun ξ hξ => ?_⟩
    obtain ⟨l, hl, h1, h2⟩ := exists_isLim_above hκ hω hξ
    exact hκ.1.1 _ h2 _ (hl.2.2 _ h1)
  · obtain ⟨ν, hν, rfl⟩ := hφ.2.2.2 ξ hξ
    obtain ⟨l, hl, h1, h2⟩ := exists_isLim_above hκ hω hν
    refine ⟨_, hφ.app_mem h2, (hφ.2.2.1 _ _ hν h2).1 h1, ?_⟩
    have h3 : κ ∩ l = l := ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun hz => ⟨hκ.1.1 _ h2 _ hz, hz⟩⟩
    rwa [hφ.ot_inter_eq hκO h2, h3, ot_of_isOrd hl.1]

end Larson2012
