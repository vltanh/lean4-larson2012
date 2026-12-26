module

public import Larson2012.Sharps.GroundSymmetric
public import Larson2012.Sharps.JonssonIndiscernibles
public import Larson2012.Sharps.LimitModel
public import Larson2012.Sharps.NamedSubmodels

/-!
# The condition of Section 7 and a completely Jónsson cardinal in a small extension

Let `λ` be the supremum of an increasing sequence `⟨δ_i : i < ω⟩` of Woodin cardinals, and let
`α > λ` be a completely Jónsson cardinal. The condition `a` of Section 7 is the set of the countable
`X ≺ V_{λ+1}` that are generic for the towers `ℚ_{<δ_i}`. In an extension by a partial order in
`V_{δ_0}`, the set of the `X ⊆ V_α` with `X ∩ V_{λ+1} ∈ a` and `|X ∩ α| = α` is stationary
(`isStatIn_jonssonSet_chk`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The supremum of an increasing sequence of Woodin cardinals is a strong limit. -/
theorem Vs_supSeq_leC {d : V} (hd : IsWoodinSeq d) : Vs (supSeq d) ≼ᶜ supSeq d := by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  rw [show Vs (supSeq d) = bigU omega fun n => Vs (app d n) from ext fun x => by
    rw [mem_bigU (by prove_def)]
    constructor
    · intro hx
      obtain ⟨n, hn, h2⟩ := hd.mem_supSeq.1 ((mem_Vs hL.1).1 hx)
      exact ⟨n, hn, (mem_Vs (isOrd_woodinSeq hd hn)).2 h2⟩
    · rintro ⟨n, hn, hx⟩
      exact Vs_mono (isOrd_woodinSeq hd hn) hL.1 (woodinSeq_subset_supSeq hd hn) x hx]
  exact bigU_leC_ord hL.1 (omega_subset_of_isLim hL) (leC_of_subset (omega_subset_of_isLim hL))
    (by prove_def) fun n hn => (isBethFixed_of_isInacc (isInacc_woodinSeq hd hn)).2.2.trans
      (leC_of_subset (woodinSeq_subset_supSeq hd hn))

/-- **The extension of a submodel with a countable trace.** Let `⟨δ_n : n < ω⟩` be an increasing
sequence of Woodin cardinals with supremum `λ`, let `μ < θ` be regular cardinals above `λ`, and let
`X ≺ V_θ` have a countable trace on `V_μ`. If `X` contains the necessary parameters, then it has an
extension `Z ≺ V_θ` whose trace on `V_{λ+1}` is countable and generic for all towers `ℚ_{<δ_n}`.

The trace `X ∩ V_μ` is a countable elementary submodel of `V_μ`. It has a countable extension
`Y ≺ V_μ` that is generic for the towers, by the construction for Exercise 5.3
(`exists_selfGeneric_seq`). As in Lemma 3.5, let `Z` be the set of the values `f(a)` of the
functions `f ∈ X` on `V_λ` at the elements `a` of `Y ∩ V_λ`. If `f(a) ∈ V_{λ+1}`, then `f` can be
replaced by a function from `V_λ` to `V_{λ+1}` in `X`. This function is an element of `V_μ`, so that
it belongs to `Y`, and so does `f(a)`. Hence `Z` and `Y` have the same trace on `V_λ`, and
`Z ∩ V_{λ+1} ⊆ Y`, so that `Z` captures an element of each predense set in it. -/
theorem exists_ctblGenSeq_ext {d J X θ μ : V} (hd : IsWoodinSeq d) (hμ : SmallCard μ)
    (hdμ : supSeq d ∈ μ) (hθ : SmallCard θ) (hμθ : μ ∈ θ)
    (hJ : ∀ n, n ∈ (omega : V) → IsReflection (some omega) (app d n) (app J n)) (hJμ : J ∈ Vs μ)
    (hX : IsElemSub X (Vs θ)) (hdX : d ∈ X) (hJX : J ∈ X) (hμX : μ ∈ X)
    (hXμ : X ∩ Vs μ ≼ᶜ omega) :
    ∃ Z, IsElemSub Z (Vs θ) ∧ X ⊆ Z ∧ Z ∩ Vs (succ (supSeq d)) ∈ ctblGenSeq d := by
  obtain ⟨hL, hdL⟩ := hd.isLim_supSeq
  have hθL : IsLim θ := hθ.1.1
  have hμL : IsLim μ := hμ.1.1
  let κ := supSeq d
  have hκX : κ ∈ X := hX.app_mem_of_defF hθL (F := fun d => sUnion (ran d)) (by prove_in) hdX
  have hκθ : κ ∈ θ := hθL.1.trans hdμ hμθ
  have hκ1 : succ κ ∈ μ := hμL.2.2 _ hdμ
  have hsub := Vs_subset_succ hL.1
  have hsubμ : Vs (succ κ) ⊆ Vs μ := Vs_mono hL.1.succ hμL.1 (hμL.1.1 _ hκ1)
  have hωκ : omega ∈ κ := hd.omega_mem_supSeq
  have hdμ' : d ∈ Vs μ := isTrans_mem_Vs hμL (hd.1.isFunc fun n hn => hdL n hn).1
    (prod_mem_Vs hμL (ord_mem_Vs hμL hμ.2.1) (ord_mem_Vs hμL hdμ))
  -- the extension of the trace on `V_μ`
  have hVμ : Vs μ ∈ X := hX.app_mem_of_defF hθL (F := fun z => Vs z) (by prove_in) hμX
  obtain ⟨Y, hY, hYω, hXY, hYD⟩ := exists_selfGeneric_seq hd hμ hdμ hJ
    (hX.inter hθL hθ.2.1 hVμ (nonempty_iff.2 ⟨d, hdμ'⟩)) hXμ (mem_inter.2 ⟨hdX, hdμ'⟩)
      (mem_inter.2 ⟨hJX, hJμ⟩)
  have hκY : κ ∈ Y := hXY κ (mem_inter.2 ⟨hκX, ord_mem_Vs hμL hdμ⟩)
  let W := Y ∩ Vs (succ κ)
  have hW : IsElemSub W (Vs (succ κ)) := hY.inter hμL hμ.2.1
    (hY.app_mem_of_defF hμL (F := fun z => Vs (succ z)) (by prove_in) hκY)
    (nonempty_iff.2 ⟨omega, hsub _ (ord_mem_Vs hL hωκ)⟩)
  let Z := valuesAt κ X W
  have hZ : IsElemSub Z (Vs θ) := isElemSub_valuesAt hθL hL hωκ hX hκX (fun P hP hP' a ha hx =>
    hX.exists_witnesses hθ ⟨κ, hκθ, Vs_supSeq_leC hd⟩ hκX hP hP' ha hx) hW
  have hXZ : X ⊆ Z := subset_valuesAt hθL hL hX hκX hW
  -- the trace of `Z` on `V_{λ+1}` is contained in `Y`
  have hZY : ∀ z, z ∈ Z → z ∈ Vs (succ κ) → z ∈ Y := fun z hz hzκ => by
    obtain ⟨f, hf, hfn, a, ha, haκ, rfl⟩ := mem_valuesAt.1 hz
    obtain ⟨g₀, h1, h2⟩ := exists_fn (R := fun a y => y ∈ Vs (succ κ) ∧
      (app f a ∈ Vs (succ κ) → y = app f a)) (Vs κ) fun a _ => by
        by_cases h : app f a ∈ Vs (succ κ)
        · exact ⟨_, h, fun _ => rfl⟩
        · exact ⟨∅, hsub _ (ord_mem_Vs hL (empty_mem_lim hL)), fun h' => (h h').elim⟩
    have h3 : g₀ ∈ Vs μ := isTrans_mem_Vs hμL (h1.isFunc fun a ha => (h2 a ha).1).1
      (prod_mem_Vs hμL (Vs_mem_Vs hμL hdμ) (Vs_mem_Vs hμL hκ1))
    obtain ⟨g, hg, hgμ, h4⟩ := hX.exists_mem (P := fun g => g ∈ Vs μ ∧ ∀ a, a ∈ Vs κ →
      app f a ∈ Vs (succ κ) → app g a = app f a) (by prove_in)
      ⟨g₀, Vs_mono hμL.1 hθL.1 (hθL.1.1 _ hμθ) _ h3, h3, fun a ha => (h2 a ha).2⟩
    rw [← h4 a haκ hzκ]
    have hgY := hXY g (mem_inter.2 ⟨hg, hgμ⟩)
    exact hY.app_mem_of_defF hμL (F := fun a => app g a) (by prove_in) (mem_inter.1 ha).1
  -- the traces of `Y` and `Z` on `V_λ` are equal
  have hYZ : ∀ z, z ∈ Y → z ∈ Vs κ → z ∈ Z := fun z hz hzκ => by
    have hV : Vs κ ∈ X := hX.app_mem_of_defF hθL (F := fun z => Vs z) (by prove_in) hκX
    obtain ⟨e, he, h2, h3⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
      app f a = a) (by prove_in) ⟨lam (Vs κ) fun a => a, lam_mem_Vs hθL (hX.1 _ hV) (hX.1 _ hV)
        (by prove_def) fun a h => h, isFn_lam _, fun a ha => app_lam ha⟩
    exact mem_valuesAt.2 ⟨e, he, h2, z, mem_inter.2 ⟨hz, hsub z hzκ⟩, hzκ, (h3 z hzκ).symm⟩
  have hYZκ : Z ∩ Vs κ = Y ∩ Vs κ := ext fun z => by
    rw [mem_inter, mem_inter]
    exact ⟨fun h => ⟨hZY z h.1 (hsub z h.2), h.2⟩, fun h => ⟨hYZ z h.1 h.2, h.2⟩⟩
  refine ⟨Z, hZ, hXZ, mem_inter.2 ⟨inter_mem_selfGenSeq hd hθ hZ (hXZ d hdX)
    fun n D hn hD hDp => ?_, mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, ?_, ?_⟩⟩⟩
  · have hDV : D ⊆ Vs κ := fun e he => Vs_mono (isOrd_woodinSeq hd hn) hL.1
      (woodinSeq_subset_supSeq hd hn) e (mem_tow.1 (hDp.1 e he)).1
    obtain ⟨e, he, heD, h2⟩ := hYD n D hn (hZY D hD (mem_Vs_succ_of_subset hL.1 hDV)) hDp
    refine ⟨e, hYZ e he (hDV e heD), heD, ?_⟩
    rwa [inter_sUnion_eq_of_inter_Vs hL.1 hYZκ (hDV e heD)]
  · exact (leC_of_subset fun z hz => hZY z (mem_inter.1 hz).1 (mem_inter.1 hz).2).trans hYω
  · exact leC_of_subset fun z hz => mem_inter.2 ⟨hZ.omega_subset_of_mem hθ z hz,
      hsub z (ord_mem_Vs hL (hL.1.trans hz hωκ))⟩

/-- **The condition of Section 7 in a small extension.** Let `⟨δ_i : i < ω⟩` be an increasing
sequence of Woodin cardinals with supremum `λ`, let `α > λ` be a completely Jónsson cardinal, and
let `V[G]` be an extension by a partial order in `V_{δ_0}`. Let `a` be the condition of
`sec7_condition` in `V[G]`: the set of the countable `X ≺ V_{λ+1}` that are generic for all towers
`ℚ_{<δ_i}`. Then in `V[G]` the set of the `X ⊆ V_α` with `X ∩ V_{λ+1} ∈ a` and `|X ∩ α| = α` is
stationary.

In `V` this is the definition of a completely Jónsson cardinal, applied to the condition `a`. The
conclusion of Section 7 about small extensions needs it in `V[G]`, where the paper has no argument
for it, and it is not clear whether `α` is completely Jónsson in `V[G]`. The proof uses that `α` is
completely Jónsson in `V`, for the condition of the countable subsets of the set of the names for
the elements of `V_μ`, where `μ` is the successor cardinal of `λ` in `V[G]`. This gives sets `Y ∈ V`
such that the values of the names in `Y` form an elementary submodel `X` of a level of `V[G]` with a
countable trace on `V_μ` and with `|X ∩ α| = α` (`exists_isElemSub_ext`). By
`exists_ctblGenSeq_ext`, the set `X` has an extension whose trace on `V_{λ+1}` is in `a`. -/
theorem isStatIn_jonssonSet_chk [Countable V] {d α : V} (hd : IsWoodinSeq d)
    (hα : supSeq d ∈ α) (h : IsComplJonsson α) {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs (app d ∅))
    (hR : ℚ.R ∈ Vs (app d ∅)) (G : Generic ℚ) :
    IsStatIn (power (Vs (G.chkEmb α))) (Vs (G.chkEmb α))
      (jonssonSet (G.chkEmb α) (ctblGenSeq (G.chkEmb d))) := by
  let i := G.chkEmb
  have hαL : IsLim α := h.1.1.1
  have hαO := hαL.1
  have hPα : ℚ.P ∈ Vs α := Vs_mono (isOrd_woodinSeq hd empty_mem_omega) hαO
    (Subset.trans (woodinSeq_subset_supSeq hd empty_mem_omega) (hαO.1 _ hα)) _ hP
  have hd' : IsWoodinSeq (i d) := hd.chk G hP hR
  have hα' : supSeq (i d) ∈ i α := chkEmb_supSeq G d ▸ i.mem_iff.2 hα
  have hαi : IsInacc (i α) := G.isInacc_chk h.1 hPα
  have hαL' : IsLim (i α) := hαi.1.1
  obtain ⟨hL, -⟩ := hd'.isLim_supSeq
  -- the cardinal `μ`, which is the successor of `λ` in the extension
  have hμ : SmallCard (csucc (supSeq (i d))) :=
    smallCard_csucc (leC_of_subset (omega_subset_of_isLim hL))
  have hdμ : supSeq (i d) ∈ csucc (supSeq (i d)) := mem_csucc_self hL.1
  have hμα : csucc (supSeq (i d)) ∈ i α := csucc_mem_of_isInacc hαi hα'
  obtain ⟨μ, hμα₀, hμe⟩ := i.mem_map.1 hμα
  rw [hμe] at hμ hdμ
  obtain ⟨J, hJμ, hJ⟩ := exists_reflectionSeq hd' hμ hdμ
  have hsub : Vs (succ (supSeq (i d))) ⊆ Vs (i α) := Vs_mono hL.1.succ hαL'.1
    (hαL'.1.1 _ (hαL'.2.2 _ hα'))
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨_, ord_mem_Vs hαL' hα'⟩,
    fun X hX => ((mem_sep).1 hX).1, fun F hF => ?_⟩
  -- a level `V_θ` of the extension that contains the parameters
  let p := opair F (opair (i d) (opair J (i μ)))
  obtain ⟨θ', hθ, hpθ⟩ := exists_smallCard_mem (hαL'.1.union (isOrd_rk p))
  obtain ⟨θ, rfl⟩ := G.exists_eq_chk_of_isOrd hθ.1.1.1
  have hθL : IsLim (i θ) := hθ.1.1
  have hαθ : i α ∈ i θ := hαL'.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : p ∈ Vs (i θ) := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  -- the submodels of `V` with a countable set of names for the elements of `V_μ`
  have hT : nmL ℚ.P μ ∪ omega ∈ Vs α := union_mem_Vs hαL (nmL_mem h.1.1 hPα hμα₀)
    (ord_mem_Vs hαL h.1.2.1)
  obtain ⟨X, hX, hpX, hXμ, hXα⟩ := exists_isElemSub_ext G (α := α) (μ := μ)
    (i.isLim_iff.1 hθL) ((i.isLim_iff.1 hθL).1.1 _ (i.mem_iff.1 hαθ)) (hαO.mem hμα₀) hpθ
    fun q => by
      let c := pkEq (nmL ℚ.P μ ∪ omega) omega
      have hs := suits_some_of_isInacc h.1 isCard_omega (Subset.refl _) h.1.2.1
      have hfit : Fits (some omega) (nmL ℚ.P μ ∪ omega) :=
        ⟨nonempty_iff.2 ⟨∅, mem_union.2 (.inr empty_mem_omega)⟩, fun κ hκ =>
          Option.some.inj hκ ▸ leC_of_subset fun z hz => mem_union.2 (.inr hz)⟩
      have hc : c ∈ tow none α := tow_some_subset_none α _ (hs.subs_mem hfit hT)
      obtain ⟨h1, h2⟩ := (h.2 c hc).stat
      obtain ⟨l, hl, hωl, hq⟩ := exists_isLim_omega_mem_Vs (opair (Vs α) q)
      have hαl : Vs α ∈ Vs l := isTrans_Vs hl.1 _ (isTrans_Vs hl.1 _ hq _
        (mem_upair.2 (.inl rfl))) _ (mem_upair.2 (.inl rfl))
      obtain ⟨Y, hY, hqY, h3⟩ := h1.exists_isElemSub_trace (h2 ▸ isTrans_Vs hl.1 _ hαl) hq
      rw [h2] at h3
      obtain ⟨-, h4, h5⟩ := (mem_sep (by prove_def)).1 h3
      have h6 : sUnion c = nmL ℚ.P μ ∪ omega := hs.sUnion_subs hfit
      rw [inter_sUnion_of_mem_Vs hαO (mem_tow_none.1 hc).1, h6] at h4
      rw [inter_Vs_inter hαO] at h5
      exact ⟨l, Y, hl, hωl, hY, (hY.of_opair_mem hl hqY).2, (leC_of_subset fun z hz =>
        mem_inter.2 ⟨(mem_inter.1 hz).1, mem_union.2 (.inl (mem_inter.1 hz).2)⟩).trans
          (mem_pkEq.1 h4).2.1, h5⟩
  obtain ⟨hFX, h2⟩ := hX.of_opair_mem hθL hpX
  obtain ⟨hdX, h3⟩ := hX.of_opair_mem hθL h2
  obtain ⟨hJX, hμX⟩ := hX.of_opair_mem hθL h3
  obtain ⟨Z, hZ, hXZ, hZd⟩ := exists_ctblGenSeq_ext hd' hμ hdμ hθ
    (hθL.1.trans (hμe ▸ hμα) hαθ) hJ hJμ hX hdX hJX hμX hXμ
  have h4 : sUnion (ctblGenSeq (i d)) = Vs (succ (supSeq (i d))) :=
    stat_sUnion (exercise5_3_countable hd').to_power
  have h5 : Z ∩ Vs (i α) ∩ Vs (succ (supSeq (i d))) = Z ∩ Vs (succ (supSeq (i d))) :=
    ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  refine ⟨Z ∩ Vs (i α), (mem_sep).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, ?_, ?_⟩,
    mem_power.2 fun z hz => (mem_inter.1 hz).2, hZ.closedSeq_inter hθL hθ.2.1 hF (hXZ F hFX)⟩
  · rwa [h4, h5]
  · rw [inter_Vs_inter hαL'.1]
    exact hXα.trans (leC_of_subset fun z hz =>
      mem_inter.2 ⟨hXZ z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)

end Larson2012
