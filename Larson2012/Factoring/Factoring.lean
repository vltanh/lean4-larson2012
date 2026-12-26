module

public import Larson2012.ForcingApplications.Examples
public import Larson2012.Factoring.GeneratedSubmodels

/-!
# Factoring the stationary tower (Section 5)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α β δ κ : V}

/-- The set of the `X ⊆ V_{δ+1}` that are **generic** for the tower `tow o δ`: `X ≺ V_{δ+1}`, and
for every predense set `D ∈ X` of conditions there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`. -/
noncomputable def selfGen (o : Option V) (δ : V) : V :=
  sep (power (Vs (succ δ))) fun X => IsElemSub X (Vs (succ δ)) ∧
    ∀ D, D ∈ X → Predense (tow o δ) D → ∃ d, d ∈ X ∧ d ∈ D ∧ X ∩ sUnion d ∈ d

theorem mem_selfGen {X : V} : X ∈ selfGen o δ ↔ (X ⊆ Vs (succ δ) ∧ IsElemSub X (Vs (succ δ))) ∧
    ∀ D, D ∈ X → Predense (tow o δ) D → Captures X D := by
  rw [selfGen, mem_sep, mem_power, and_assoc]; rfl

theorem suits_none_of_isInacc (hδ : IsInacc δ) : Suits none δ :=
  ⟨hδ.1.1, hδ.2.1, fun _ h => by cases h⟩

theorem suits_some_of_isInacc (hδ : IsInacc δ) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκδ : κ ∈ δ) :
    Suits (some κ) δ := by
  refine ⟨hδ.1.1, hδ.2.1, fun κ' h => ?_⟩
  obtain rfl := Option.some.inj h
  exact ⟨hκ, hω, fun h1 => hδ.1.isCard.2 κ hκδ
    ((leC_of_subset fun z hz => ord_mem_Vs hδ.1.1 hz).trans h1)⟩

/-- A subset `D` of the tower below `δ` is an element of `V_{δ+1}`, and its elements are in
`V_{δ+1}`. -/
theorem captures_inter_Vs_succ {Y D : V} (hδ : IsOrd δ) (hD : D ⊆ tow o δ) (h : Captures Y D) :
    Captures (Y ∩ Vs (succ δ)) D :=
  h.inter_Vs hδ.succ fun d hd => Vs_subset_succ hδ d (mem_tow.1 (hD d hd)).1

/-- **Lemma 5.1** (`lem:5.1-stat`). Suppose that `δ` is a Woodin cardinal. Let `a` be the set of the
`X ≺ V_{δ+1}` such that for every predense `D ⊆ ℚ_{<δ}` in `X` there is `d ∈ X ∩ D` with
`X ∩ ⋃ d ∈ d`. Then `a` is stationary, and it is compatible with every element of `ℚ_{<δ}`. The
countable elements of `a` suffice for this.

The construction of the sets `X_i` and the ordinals `ξ_i` is `exists_selfGeneric`, and each step is
Lemma 3.5. The set `X_0` contains a function `J`, whose value at a predense set `D` and an ordinal
`ξ < δ` is a cardinal `λ > ξ` such that `D ∩ V_λ` is semi-proper, with a function that witnesses
this. So the ordinal `ξ_{i+1}` can be found in `X_i`. The cardinals `λ` come from the version of
Theorem 3.10 for the tower `ℚ_{<δ}` (Exercise 3.13), where the paper refers to Theorem 3.10. -/
theorem lemma5_1_stat (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    ∀ b, b ∈ tow (some omega) δ → IsStatIn (pkEq (Vs (succ δ)) omega) (Vs (succ δ))
      (sep (selfGen (some omega) δ) fun X => X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b) := by
  have hδL : IsLim δ := hδ.1.1.1
  have hsub : selfGen (some omega) δ ⊆ power (Vs (succ δ)) := fun X hX => ((mem_sep).1 hX).1
  have hω : ∀ z, z ∈ (omega : V) → z ∈ Vs (succ δ) := fun z hz => Vs_subset_succ hδL.1 z
    (ord_mem_Vs hδL (hδL.1.trans hz hδ.1.2.1))
  suffices h : ∀ b, b ∈ tow (some omega) δ → IsStatIn (pkEq (Vs (succ δ)) omega) (Vs (succ δ))
      (sep (selfGen (some omega) δ) fun X => X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b) by
    have h1 : Suits (some omega) δ :=
      suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
    refine ⟨(h _ (h1.subs_mem ⟨nonempty_iff.2 ⟨∅, empty_mem_omega⟩, fun κ hκ => ?_⟩
      (ord_mem_Vs hδL hδ.1.2.1))).to_power.mono (fun X hX => ((mem_sep).1 hX).1) hsub, h⟩
    obtain rfl := Option.some.inj hκ
    exact .refl _
  intro b hb
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨∅, hω _ empty_mem_omega⟩, fun X hX =>
    hsub X ((mem_sep).1 hX).1, fun F hF => ?_⟩
  -- the countable elementary submodel `X_0`
  obtain ⟨J, hJ, -⟩ := exists_isReflection hδ (o := some omega) fun χ h => by
    obtain rfl := Option.some.inj h; exact ⟨isCard_omega, Subset.refl _, hδ.1.2.1⟩
  let p := opair (opair F J) (opair b δ)
  obtain ⟨θ, hθ, hpθ⟩ := exists_smallCard_mem (hδL.1.union (isOrd_rk p))
  have hθL : IsLim θ := hθ.1.1
  have hδθ : δ ∈ θ := hδL.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : p ∈ Vs θ := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  obtain ⟨hbδ, hbs, hbω⟩ := mem_tow.1 hb
  obtain ⟨X, hX, hpX, hXb, hXω⟩ := hbs.exists_isElemSub (Subset.trans (sUnion_subset_Vs hδL.1 hbδ)
    (Vs_mono hδL.1 hθL.1 (hθL.1.1 _ hδθ))) hpθ isOrd_omega (Subset.refl _) fun A hA =>
      (mem_pkEq.1 (hbω A hA)).2.1
  obtain ⟨h1, h2⟩ := hX.of_opair_mem hθL hpX
  obtain ⟨hFX, hJX⟩ := hX.of_opair_mem hθL h1
  obtain ⟨hbX, hδX⟩ := hX.of_opair_mem hθL h2
  -- the ordinal `ξ_0` with `b ∈ V_{ξ_0}`, and the set `X_ω`
  have hξ : succ (rk b) ∈ X := hX.app_mem_of_defF hθL (F := fun z => succ (rk z)) (by prove_in) hbX
  obtain ⟨Y, hY, hYω, hXY, hYξ, hYD⟩ := exists_selfGeneric hθ hδL hδθ hJ hX hXω hJX hξ
    (hδL.2.2 _ ((mem_Vs hδL.1).1 hbδ))
  have hYb : Y ∩ sUnion b ∈ b := by
    rwa [inter_sUnion_eq_of_inter_Vs (isOrd_rk b).succ hYξ (mem_Vs_succ_rk b)]
  have hωY := hY.omega_subset_of_mem hθ
  have hYZ : Vs (succ δ) ∈ Y :=
    hY.app_mem_of_defF hθL (F := fun z => Vs (succ z)) (by prove_in) (hXY δ hδX)
  have hYs : Y ∩ Vs (succ δ) ⊆ Vs (succ δ) := fun z hz => (mem_inter.1 hz).2
  have hYc : Y ∩ Vs (succ δ) ≼ᶜ omega := (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYω
  refine ⟨Y ∩ Vs (succ δ), (mem_sep).2 ⟨mem_selfGen.2 ⟨⟨hYs, hY.inter hθL hθ.2.1 hYZ
    (nonempty_iff.2 ⟨∅, hω _ empty_mem_omega⟩)⟩, fun D hD hDp => ?_⟩, hYc, ?_⟩, mem_pkEq.2
      ⟨hYs, hYc, leC_of_subset fun z hz => mem_inter.2 ⟨hωY z hz, hω z hz⟩⟩,
    hY.closedSeq_inter hθL hθ.2.1 hF (hXY F hFX)⟩
  · exact captures_inter_Vs_succ hδL.1 hDp.1 (hYD D (mem_inter.1 hD).1 hDp)
  · rwa [inter_sUnion_eq_of_inter_Vs (X := Y) hδL.1.succ (ext fun z => by simp [mem_inter])
      (Vs_subset_succ hδL.1 b hbδ)]

/-- **Lemma 5.1** (`lem:5.1`). Suppose moreover that `α > δ` is a limit ordinal and `G ⊆ ℙ_{<α}` is
a generic filter. Then `a ∈ G` if and only if `G ∩ ℚ_{<δ}` is a `V`-generic filter for `ℚ_{<δ}`. -/
theorem lemma5_1 (hδ : IsWoodin δ) (hα : δ ∈ α) {h : Suits none α} (G : Generic (towF none α h)) :
    selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
      {d | d ∈ G ∧ d ∈ tow (some omega) δ} := by
  have h1 : Suits (some omega) δ := suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
  have h2 := (lemma5_1_stat hδ).1
  have h3 := stat_sUnion h2
  have hZ : Vs (succ δ) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
  obtain ⟨h4, h5⟩ := elemSet_mem G (onLevel_subs (meetsSize_full G) hZ
    ⟨h2.1, fun _ h => by cases h⟩)
  refine mem_gen_iff_isGen G h1 (fun d hd => ?_) ?_ h4 h3 h5 fun X => ?_
  · obtain ⟨h6, h7, -⟩ := mem_tow.1 hd
    exact mem_tow_none.2 ⟨Vs_mono h1.lim.1 h.lim.1 (h.lim.1.1 _ hα) _ h6, h7⟩
  · exact mem_tow_none.2 ⟨isTrans_mem_Vs h.lim h2.2.1 (power_mem_Vs h.lim hZ), by
      rw [Stat, h3]; exact h2⟩
  · rw [mem_selfGen, mem_sep, subs, mem_power]

/-- A condition of `ℚ^κ_{<δ}` belongs to `ℚ^κ_{<α}`, for `δ < α`. -/
theorem tow_subset_tow (hα : IsOrd α) (hδ : δ ∈ α) : tow o δ ⊆ tow o α := fun d hd => by
  obtain ⟨h1, h2⟩ := mem_tow.1 hd
  exact mem_tow.2 ⟨Vs_mono (hα.mem hδ) hα (hα.1 _ hδ) _ h1, h2⟩

/-- A set of elements of `[Z]^κ` that is stationary in `[Z]^κ` is a condition of `ℚ^κ_{<α}`, for
`Z ∈ V_α`. -/
theorem mem_tow_of_isStatIn (hα : IsLim α) {Z a : V} (hZ : Z ∈ Vs α) (ha : a ⊆ pkEq Z κ)
    (hs : IsStatIn (pkEq Z κ) Z a) : a ∈ tow (some κ) α ∧ sUnion a = Z := by
  have h1 := stat_sUnion hs.to_power
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs hα hs.2.1 (power_mem_Vs hα hZ), ?_, h1.symm ▸ ha⟩, h1⟩
  rw [Stat, h1]; exact hs.to_power

/-- **Remark 5.2** (`rem:5.2`). In Lemma 5.1, `ℙ_{<α}` can be replaced by the partial order
`ℚ_{<α}`, with the countable elements of `a`. The proof is that of Lemma 5.1, whose first part gives
the stationarity of the set of these elements in `[V_{δ+1}]^ω`. -/
theorem remark5_2 (hδ : IsWoodin δ) (hα : δ ∈ α) {h : Suits (some omega) α}
    (G : Generic (towF (some omega) α h)) :
    selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) omega ∈ G ↔
      IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ} := by
  have h1 : Suits (some omega) δ := suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
  have hZ : Vs (succ δ) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
  have h2 : Fits (some omega) (omega : V) := ⟨nonempty_iff.2 ⟨∅, empty_mem_omega⟩, fun κ hκ => by
    obtain rfl := Option.some.inj hκ; exact .refl _⟩
  have h3 := (lemma5_1_stat hδ).2 _ (h1.subs_mem h2 (ord_mem_Vs h1.lim hδ.1.2.1))
  have h4 : IsStatIn (pkEq (Vs (succ δ)) omega) (Vs (succ δ))
      (selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) omega) := by
    obtain ⟨h4, -, h5⟩ := isStatIn_iff.1 h3
    refine isStatIn_iff.2 ⟨h4, fun X hX => mem_power.2 (mem_pkEq.1 (mem_inter.1 hX).2).1,
      fun f hf => ?_⟩
    obtain ⟨A, hA, h6, h7⟩ := h5 f hf
    exact ⟨A, mem_inter.2 ⟨((mem_sep).1 hA).1, h6⟩, h6, h7⟩
  obtain ⟨h5, h6⟩ := mem_tow_of_isStatIn h.lim hZ (fun X hX => (mem_inter.1 hX).2) h4
  obtain ⟨h7, h8⟩ := elemSet_mem G (onLevel_subs (meetsSize_countable G) hZ (h2.mono
    fun z hz => Vs_mono h1.lim.1 h1.lim.1.succ (fun z hz => mem_succ.2 (.inl hz)) _
      (ord_mem_Vs h1.lim (h1.lim.1.1 _ hδ.1.2.1 z hz))))
  refine mem_gen_iff_isGen G h1 (tow_subset_tow h.lim.1 hα) h5 h7 h6 h8 fun X => ?_
  rw [mem_inter, mem_selfGen, mem_sep, subs, mem_pkEq]
  tauto

/-- For an infinite cardinal `κ < δ`, the set `[κ]^κ` is a condition of `ℚ^κ_{<δ}`, with the union
`κ`. -/
theorem pkEq_self_mem_tow (hδ : IsInacc δ) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκδ : κ ∈ δ) :
    pkEq κ κ ∈ tow (some κ) δ ∧ sUnion (pkEq κ κ) = κ := by
  have h1 : Suits (some κ) δ := suits_some_of_isInacc hδ hκ hω hκδ
  have h2 : Fits (some κ) κ := ⟨nonempty_iff.2 ⟨∅, hω _ empty_mem_omega⟩, fun κ' hκ => by
    obtain rfl := Option.some.inj hκ; exact .refl _⟩
  exact ⟨h1.subs_mem h2 (ord_mem_Vs h1.lim hκδ), h1.sUnion_subs h2⟩

/-- **Remark 5.2** (`rem:5.2-size`), the second claim of Lemma 5.1 for `ℚ^κ_{<δ}`, where
`κ < δ` is an infinite cardinal: the set of the self-generic submodels `X` of `V_{δ+1}` of size `κ`
is compatible with every element `d` of `ℚ^κ_{<δ}`, that is, the set of those with `X ∩ ⋃ d ∈ d` is
stationary in `[V_{δ+1}]^κ`. The proof is the construction of Lemma 5.1 for submodels that are
generated by a countable set (`exists_selfGeneric_of_isGenState`). It starts from an elementary
submodel `W` of size `κ` with `W ∩ ⋃ d ∈ d`, and keeps the trace of `W` on `V_l`, for a measurable
cardinal `l < δ` with `d ∈ V_l`. This trace contains `W ∩ ⋃ d`, so that it has size `κ`. -/
theorem remark5_2_size_compatible (hδ : IsWoodin δ) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκδ : κ ∈ δ)
    {d : V} (hd : d ∈ tow (some κ) δ) :
    IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ))
      (sep (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ) fun X => X ∩ sUnion d ∈ d) := by
  have hδL : IsLim δ := hδ.1.1.1
  have h0 : Vs (succ δ) ≠ ∅ := nonempty_iff.2 ⟨κ, Vs_subset_succ hδL.1 κ (ord_mem_Vs hδL hκδ)⟩
  refine isStatIn_iff.2 ⟨h0, fun X hX =>
    mem_power.2 (mem_pkEq.1 (mem_inter.1 ((mem_sep).1 hX).1).2).1, fun F hF => ?_⟩
  obtain ⟨hdδ, hds, hdp⟩ := mem_tow_some.1 hd
  obtain ⟨l, hl, hαl, hlm, -⟩ := exists_isMeasurable_semiProper (o := none) (D := ∅) hδ
    (fun γ h => by cases h) (hδL.1.union_mem hκδ ((mem_Vs hδL.1).1 hdδ))
  have hlO := hδL.1.mem hl
  have hκl : κ ∈ l := hκ.1.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) hαl
  have hdl : d ∈ Vs l := (mem_Vs hlO).2 ((isOrd_rk d).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inr hz)) hαl)
  let p := opair F (opair δ l)
  obtain ⟨θ, hθ, hpθ⟩ := exists_smallCard_mem (hδL.1.union (isOrd_rk p))
  have hθL : IsLim θ := hθ.1.1
  have hδθ : δ ∈ θ := hδL.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : p ∈ Vs θ := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  have hδn : ∀ n, n ∈ (omega : V) → app (lam omega fun _ => δ) n = δ := fun n hn => app_lam hn
  -- the countable set `E`
  obtain ⟨E, hE, hEω, hpE, hEr⟩ := exists_reflects (o := some κ) (d := lam omega fun _ => δ) hθ
    (fun n hn => by rw [hδn n hn]; exact ⟨hδ, hδθ⟩) (fun χ h => by
      obtain rfl := Option.some.inj h
      exact ⟨hκ, hω, fun n hn => by rwa [hδn n hn]⟩) hpθ
  have hEr := hEr ∅ empty_mem_omega
  rw [hδn ∅ empty_mem_omega] at hEr
  obtain ⟨hFE, h1⟩ := hE.of_opair_mem hθL hpE
  obtain ⟨hδE, hlE⟩ := hE.of_opair_mem hθL h1
  -- the submodel `W`, and the submodel that is generated by `E` with the same trace on `V_l`
  have hlθ := hθL.1.trans hl hδθ
  obtain ⟨W, hW, hEW, hWd, hWκ⟩ := hds.exists_isElemSub (Subset.trans (sUnion_subset_Vs hlO hdl)
    (Vs_mono hlO hθL.1 (hθL.1.1 _ hlθ))) (hθ.mem_Vs ⟨omega, hθ.2.1, hEω⟩ hE.1) hκ.1 hω
      fun A hA => (hdp A hA).1
  have hEW := hW.subset_of_mem_countable hθ hEW hEω
  have hWt : κ ≼ᶜ W ∩ Vs l := (hdp _ hWd).2.trans (leC_of_subset fun z hz =>
    mem_inter.2 ⟨(mem_inter.1 hz).1, sUnion_subset_Vs hlO hdl z (mem_inter.1 hz).2⟩)
  obtain ⟨X, hX, hXW⟩ := exists_isGenState_size hθ hlm.isInacc hlθ hE hlE hκl hW hEW hWκ hWt
  obtain ⟨Y, hY, hXY, hYX, -, hYκ, -, hYD⟩ := exists_selfGeneric_of_isGenState hθ hδ.1 hδθ
    (fun χ h => by obtain rfl := Option.some.inj h; exact ⟨hω, hκ.1⟩) hE hEω hEr hX hl
  have hYd : Y ∩ sUnion d ∈ d := by
    rwa [inter_sUnion_eq_of_inter_Vs hlO (hYX.trans hXW) hdl]
  have hEY := Subset.trans hX.2.1 hXY
  have hYs : Y ∩ Vs (succ δ) ⊆ Vs (succ δ) := fun z hz => (mem_inter.1 hz).2
  have h2 : κ ≼ᶜ Y ∩ Vs (succ δ) := hWt.trans (leC_of_subset fun z hz => by
    rw [← hXW] at hz
    exact mem_inter.2 ⟨hXY z (mem_inter.1 hz).1, Vs_mono hlO hδL.1.succ (Subset.trans
      (hδL.1.1 _ hl) fun z hz => mem_succ.2 (.inl hz)) z (mem_inter.1 hz).2⟩)
  have h3 : Y ∩ Vs (succ δ) ∈ pkEq (Vs (succ δ)) κ := mem_pkEq.2 ⟨hYs, (leC_of_subset fun z hz =>
    (mem_inter.1 hz).1).trans (hYκ κ rfl), h2⟩
  refine ⟨Y ∩ Vs (succ δ), (mem_sep).2 ⟨mem_inter.2 ⟨mem_selfGen.2 ⟨⟨hYs, hY.inter hθL hθ.2.1
    (hY.app_mem_of_defF hθL (F := fun z => Vs (succ z)) (by prove_in) (hEY δ hδE)) h0⟩,
      fun D hD hDp => captures_inter_Vs_succ hδL.1 hDp.1 (hYD D (mem_inter.1 hD).1 hDp)⟩,
    h3⟩, ?_⟩, h3, hY.closedSeq_inter hθL hθ.2.1 hF (hEY F hFE)⟩
  rwa [inter_sUnion_eq_of_inter_Vs (X := Y) hδL.1.succ (ext fun z => by simp [mem_inter])
    (Vs_subset_succ hδL.1 d hdδ)]

/-- The set of the self-generic submodels of `V_{δ+1}` of size `κ` is stationary in `[V_{δ+1}]^κ`,
for an infinite cardinal `κ < δ`. -/
theorem isStatIn_selfGen_size (hδ : IsWoodin δ) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκδ : κ ∈ δ) :
    IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ))
      (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ) := by
  obtain ⟨h2, -, h3⟩ := isStatIn_iff.1
    (remark5_2_size_compatible hδ hκ hω hκδ (pkEq_self_mem_tow hδ.1 hκ hω hκδ).1)
  refine isStatIn_iff.2 ⟨h2, fun X hX => mem_power.2 (mem_pkEq.1 (mem_inter.1 hX).2).1,
    fun F hF => ?_⟩
  obtain ⟨X, hX, h4, h5⟩ := h3 F hF
  exact ⟨X, ((mem_sep).1 hX).1, h4, h5⟩

/-- **Remark 5.2** (`rem:5.2-size`). For an infinite cardinal `κ < δ`, `ℙ_{<α}` can be replaced by
`ℚ^κ_{<α}` if `ℚ_{<δ}` is replaced by `ℚ^κ_{<δ}`: the set `a` of the self-generic submodels of
`V_{δ+1}` of size `κ` is stationary, and it belongs to `G` if and only if `G ∩ ℚ^κ_{<δ}` is
`V`-generic.

The paper replaces only `ℙ_{<α}`. For an uncountable `κ` the two claims of the lemma cannot both
hold then (`remark5_2_size_false`): the elements of the conditions in `G` have size `κ`, so that
`G ∩ ℚ_{<δ}` is empty. The hypothesis `κ < δ` is the condition of Definition 1.6 for `ℚ^κ_{<δ}`,
which is defined for `κ < |V_δ|`, and `|V_δ| = δ`.

The stationarity is `isStatIn_selfGen_size`, and `remark5_2_size_compatible` is the compatibility
with the elements of `ℚ^κ_{<δ}`. The equivalence has the proof of the second part of Lemma 5.1,
which uses that `[V_{δ+1}]^κ ∈ G`. This follows from each side: `[V_{δ+1}]^κ` contains `a`, and it
contains the lift to `V_{δ+1}` of each element of `G ∩ ℚ^κ_{<δ}`. -/
theorem remark5_2_size (hδ : IsWoodin δ) (hα : δ ∈ α) (hκδ : κ ∈ δ) {h : Suits (some κ) α}
    (G : Generic (towF (some κ) α h)) :
    IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ)) (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ) ∧
    (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ ∈ G ↔
      IsGen (tow (some κ) δ) (towerRel (tow (some κ) δ)) {d | d ∈ G ∧ d ∈ tow (some κ) δ}) := by
  obtain ⟨hκ, hω, -⟩ := h.size κ rfl
  have h1 : Suits (some κ) δ := suits_some_of_isInacc hδ.1 hκ hω hκδ
  have hδO := h1.lim.1
  have hZ : Vs (succ δ) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
  have h2 := isStatIn_selfGen_size hδ hκ hω hκδ
  refine ⟨h2, ?_⟩
  obtain ⟨h3, h4⟩ := mem_tow_of_isStatIn h.lim hZ (fun X hX => (mem_inter.1 hX).2) h2
  have key : subs (some κ) (Vs (succ δ)) ∈ G →
      (selfGen (some κ) δ ∩ pkEq (Vs (succ δ)) κ ∈ G ↔ IsGen (tow (some κ) δ)
        (towerRel (tow (some κ) δ)) {d | d ∈ G ∧ d ∈ tow (some κ) δ}) := fun h5 => by
    obtain ⟨h6, h7⟩ := elemSet_mem G ⟨h5, gen_sUnion_subs h5⟩
    refine mem_gen_iff_isGen G h1 (tow_subset_tow h.lim.1 hα) h3 h6 h4 h7 fun X => ?_
    rw [mem_inter, mem_selfGen, mem_sep, subs, mem_pkEq]
    tauto
  refine ⟨fun h5 => (key (h4 ▸ gen_subs h5)).1 h5, fun h5 => (key ?_).2 h5⟩
  obtain ⟨d, -, hd, hdδ⟩ := h5.meets (tow (some κ) δ) fun p hp =>
    ⟨p, hp, le_towerRel.2 ⟨hp, hp, .refl p⟩⟩
  obtain ⟨h6, h7, -⟩ := gen_lift hd hZ (Subset.trans (sUnion_subset_Vs hδO (mem_tow.1 hdδ).1)
    (Vs_subset_succ hδO))
  exact h7 ▸ gen_subs h6

/-- The conditions of `ℚ_{<δ}` whose union contains a given set `S ∈ V_δ` form a predense set. -/
theorem predense_subset_sUnion {S : V} (h : Suits o δ) (hS : S ∈ Vs δ) :
    Predense (tow o δ) (sep (tow o δ) fun d => S ⊆ sUnion d) := by
  refine ⟨fun d hd => ((mem_sep).1 hd).1, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.lift hp (union_mem_Vs h.lim (sUnion_mem_Vs_of_mem_tow h.lim hp) hS)
    fun z hz => mem_union.2 (.inl hz)
  exact ⟨_, (mem_sep).2 ⟨h1, h2.symm ▸ fun z hz => mem_union.2 (.inr hz)⟩, _, h1, h3, .refl _⟩

/-- **Remark 5.2** (`rem:5.2-size-false`) is false for `ℚ^κ_{<α}` with an uncountable cardinal
`κ < δ`, if `ℚ_{<δ}` is not replaced by `ℚ^κ_{<δ}`. Let `a` be the set of the `X ≺ V_{δ+1}` of size
`κ` that are generic for `ℚ_{<δ}`, as in Lemma 5.1.

* No generic filter `G` on `ℚ^κ_{<α}` contains an element of `ℚ_{<δ}`, because the elements of the
  conditions in `G` have size `κ`.
* So the two claims of Lemma 5.1 contradict each other: if `a` is stationary, then some `G` contains
  `a`, and `G ∩ ℚ_{<δ} = ∅` is not generic.
* The set of the `X ∈ a` with an uncountable trace `X ∩ κ` is not stationary in `[V_{δ+1}]^κ`. The
  set `D` of the `d ∈ ℚ_{<δ}` with `κ ⊆ ⋃ d` is predense in `ℚ_{<δ}`. If `D ∈ X` and `X ∩ ⋃ d ∈ d`
  for some `d ∈ D`, then `X ∩ κ` is countable, as a subset of `X ∩ ⋃ d`.

The last claim uses the condition on the trace. Some sets `X` of size `κ` that are closed under a
given function on the finite sequences of elements of `V_{δ+1}` have a countable trace on `κ`: an
example is an end-extension of a countable elementary submodel at a measurable cardinal between `κ`
and `δ` (`IsExtendable.exists_endExt_size`). -/
theorem remark5_2_size_false [Countable V] (hδ : IsWoodin δ) (hα : δ ∈ α) (hκδ : κ ∈ δ)
    (hκ : omega ∈ κ) {h : Suits (some κ) α} :
    (∀ (G : Generic (towF (some κ) α h)) (d : V), d ∈ G → d ∉ tow (some omega) δ) ∧
    ¬ (IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ))
        (selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) κ) ∧
      ∀ G : Generic (towF (some κ) α h), selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) κ ∈ G ↔
        IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
          {d | d ∈ G ∧ d ∈ tow (some omega) δ}) ∧
    ¬ IsStatIn (pkEq (Vs (succ δ)) κ) (Vs (succ δ))
      (sep (selfGen (some omega) δ ∩ pkEq (Vs (succ δ)) κ) fun X => ¬ X ∩ κ ≼ᶜ omega) := by
  obtain ⟨hκc, -, -⟩ := h.size κ rfl
  have h1 : Suits (some omega) δ :=
    suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
  have hδO := h1.lim.1
  have h2 : ∀ (G : Generic (towF (some κ) α h)) (d : V), d ∈ G → d ∉ tow (some omega) δ :=
    fun G d hd hd' => by
      obtain ⟨X, hX⟩ := gen_ne_empty hd
      exact hκc.2 omega hκ (((mem_tow_some.1 (gen_mem_tow hd)).2.2 X hX).2.trans
        ((mem_tow_some.1 hd').2.2 X hX).1)
  refine ⟨h2, fun ⟨h3, h4⟩ => ?_, fun h3 => ?_⟩
  · have hZ : Vs (succ δ) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
    obtain ⟨h5, -⟩ := mem_tow_of_isStatIn h.lim hZ (fun X hX => (mem_inter.1 hX).2) h3
    obtain ⟨G, hG⟩ := exists_generic (towF (some κ) α h) h5
    obtain ⟨d, -, hd, hd'⟩ := ((h4 G).1 hG).meets (tow (some omega) δ) fun p hp =>
      ⟨p, hp, le_towerRel.2 ⟨hp, hp, .refl p⟩⟩
    exact h2 G d hd hd'
  · have hD := predense_subset_sUnion h1 (ord_mem_Vs h1.lim hκδ)
    obtain ⟨f, hf, h4⟩ := exists_closedSeq_const (X := Vs (succ δ)) (by
      rw [Vs_succ hδO, mem_power]
      exact fun d hd => (mem_tow.1 (hD.1 d hd)).1 :
      sep (tow (some omega) δ) (fun d => κ ⊆ sUnion d) ∈ _)
    obtain ⟨X, hX, -, h5⟩ := (isStatIn_iff.1 h3).2.2 f hf
    obtain ⟨hX, h6⟩ := (mem_sep).1 hX
    obtain ⟨d, -, hd, h7⟩ := (mem_selfGen.1 (mem_inter.1 hX).1).2 _ (h4 X h5) hD
    obtain ⟨h8, h9⟩ := (mem_sep).1 hd
    exact h6 ((leC_of_subset fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1,
      h9 z (mem_inter.1 hz).2⟩).trans ((mem_tow_some.1 h8).2.2 _ h7).1)

/-- `d` enumerates an increasing `ω`-sequence of Woodin cardinals. -/
def IsWoodinSeq (d : V) : Prop := IsFn d omega ∧ (∀ i, i ∈ (omega : V) → IsWoodin (app d i)) ∧
  ∀ i, i ∈ (omega : V) → app d i ∈ app d (succ i)

/-- The supremum of the values of the sequence `d` on `ω`. -/
noncomputable def supSeq (d : V) : V := sUnion (ran d)

/-- The set of the `X ≺ V_{λ+1}` with `⟨δ_i : i < ω⟩ ∈ X` that are generic for the towers with the
parameter `o` below all `δ_i`. -/
noncomputable def selfGenSeq (o : Option V) (d : V) : V :=
  sep (power (Vs (succ (supSeq d)))) fun X => IsElemSub X (Vs (succ (supSeq d))) ∧ d ∈ X ∧
    ∀ i, i ∈ (omega : V) → ∀ D, D ∈ X → Predense (tow o (app d i)) D →
      ∃ e, e ∈ X ∧ e ∈ D ∧ X ∩ sUnion e ∈ e

/-- The supremum `λ` of an increasing `ω`-sequence of Woodin cardinals is a limit ordinal above
them. -/
theorem IsWoodinSeq.isLim_supSeq {d : V} (hd : IsWoodinSeq d) : IsLim (supSeq d) ∧
    ∀ i, i ∈ (omega : V) → app d i ∈ supSeq d := by
  obtain ⟨h1, h2, h3⟩ := hd
  have h0 : ∀ {y}, y ∈ ran d ↔ ∃ i, i ∈ (omega : V) ∧ app d i = y := fun {y} =>
    mem_ran.trans ⟨fun ⟨i, hi⟩ => have h := (opair_mem_prod.1 (h1.1 _ hi)).1
      ⟨i, h, ((h1.opair_mem_iff h).1 hi).symm⟩, fun ⟨i, hi, h⟩ => ⟨i, h ▸ h1.opair_app_mem hi⟩⟩
  have h4 : ∀ {z}, z ∈ supSeq d ↔ ∃ i, i ∈ (omega : V) ∧ z ∈ app d i := fun {z} => by
    rw [supSeq, mem_sUnion]
    simp only [h0]
    exact ⟨fun ⟨_, ⟨i, hi, h⟩, hz⟩ => ⟨i, hi, h ▸ hz⟩, fun ⟨i, hi, hz⟩ => ⟨_, ⟨i, hi, rfl⟩, hz⟩⟩
  have h5 : ∀ i, i ∈ (omega : V) → app d i ∈ supSeq d := fun i hi =>
    h4.2 ⟨_, succ_mem_omega hi, h3 i hi⟩
  refine ⟨⟨isOrd_sUnion fun y hy => ?_, ⟨_, h5 ∅ empty_mem_omega⟩, fun z hz => ?_⟩, h5⟩
  · obtain ⟨i, hi, rfl⟩ := h0.1 hy
    exact (h2 i hi).1.1.1.1
  · obtain ⟨i, hi, hz⟩ := h4.1 hz
    exact h4.2 ⟨i, hi, (h2 i hi).1.1.1.2.2 z hz⟩

/-- The conditions with elements of size at least `β` are predense in `ℙ_{<δ}`, for `β < δ`: below a
condition `b` there is the set of the `X ⊆ V_l` with `X ∩ ⋃ b ∈ b` and `|X ∩ l| = l`, for a
completely Jónsson cardinal `l > β`. -/
theorem predense_large (hδ : IsWoodin δ) (hβ : β ∈ δ) :
    Predense (tow none δ) (sep (tow none δ) fun a => ∀ X, X ∈ a → β ≼ᶜ X) := by
  have hL : IsLim δ := hδ.1.1.1
  refine ⟨fun a ha => ((mem_sep).1 ha).1, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := mem_tow_none.1 hb
  obtain ⟨l, hl, hαl, hm, -⟩ := exists_isMeasurable_semiProper (o := none) (D := ∅) hδ
    (fun γ h => by cases h) (hL.1.union_mem hβ ((mem_Vs hL.1).1 h1))
  have hlO := hL.1.mem hl
  have hβl : β ∈ l := (hL.1.mem hβ).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inl hz)) hαl
  have hbl : b ∈ tow none l := mem_tow_none.2 ⟨(mem_Vs hlO).2 ((isOrd_rk b).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inr hz)) hαl), h2⟩
  have h3 := (theorem2_4 hm).1.2 b hbl
  have h4 := stat_sUnion h3
  have h5 : jonssonSet l b ∈ tow none δ := mem_tow_none.2 ⟨isTrans_mem_Vs hL h3.2.1
    (power_mem_Vs hL (Vs_mem_Vs hL hl)), by rw [Stat, h4]; exact h3⟩
  have h6 : ∀ {X}, X ∈ jonssonSet l b → X ∩ sUnion b ∈ b ∧ l ≼ᶜ X ∩ l := fun h =>
    ((mem_sep).1 h).2
  refine ⟨_, (mem_sep).2 ⟨h5, fun X hX => ?_⟩, _, h5, ⟨?_, fun X hX => (h6 hX).1⟩, .refl _⟩
  · exact (leC_of_subset (hlO.1 β hβl)).trans ((h6 hX).2.trans
      (leC_of_subset fun z hz => (mem_inter.1 hz).1))
  · rw [h4]
    exact isTrans_Vs hlO _ (sUnion_mem_Vs (hm.isInacc.1.1) (mem_tow_none.1 hbl).1)

/-- Let `Y` be an elementary submodel of `V_θ` that contains the sequence `d = ⟨δ_i : i < ω⟩` with
supremum `λ` and captures the predense sets of the towers below all `δ_i` in it. Then
`Y ∩ V_{λ+1}` belongs to `selfGenSeq o d`. -/
theorem inter_mem_selfGenSeq {d θ Y : V} (hd : IsWoodinSeq d) (hθ : SmallCard θ)
    (hY : IsElemSub Y (Vs θ)) (hdY : d ∈ Y)
    (hYD : ∀ n D, n ∈ (omega : V) → D ∈ Y → Predense (tow o (app d n)) D → Captures Y D) :
    Y ∩ Vs (succ (supSeq d)) ∈ selfGenSeq o d := by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  have hθL : IsLim θ := hθ.1.1
  have hdV : d ∈ Vs (succ (supSeq d)) := mem_Vs_succ_of_subset hL.1 fun z hz => by
    obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 (hd.1.1 z hz)
    rw [(hd.1.opair_mem_iff hi).1 hz]
    exact opair_mem_Vs hL (ord_mem_Vs hL (hL.1.trans hi (hL.1.trans
      (hd.2.1 ∅ empty_mem_omega).1.2.1 (h1 ∅ empty_mem_omega)))) (ord_mem_Vs hL (h1 i hi))
  have hVY : Vs (succ (supSeq d)) ∈ Y :=
    hY.app_mem_of_defF hθL (F := fun d => Vs (succ (sUnion (ran d)))) (by prove_in) hdY
  refine (mem_sep).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, hY.inter hθL hθ.2.1 hVY
    (nonempty_iff.2 ⟨d, hdV⟩), mem_inter.2 ⟨hdY, hdV⟩, fun i hi D hD hDp => ?_⟩
  exact (hYD i D hi (mem_inter.1 hD).1 hDp).inter_Vs hL.1.succ fun e he =>
    Vs_subset_succ hL.1 e (Vs_mono (hL.1.mem (h1 i hi)) hL.1 (hL.1.1 _ (h1 i hi)) e
      (mem_tow.1 (hDp.1 e he)).1)

/-- For an increasing sequence `⟨δ_n : n < ω⟩` of Woodin cardinals with supremum `λ` there is a
sequence of functions as in `IsReflection` for the towers `ℚ_{<δ_n}`. It belongs to `V_μ`, for a
given regular cardinal `μ > λ`. -/
theorem exists_reflectionSeq {d μ : V} (hd : IsWoodinSeq d) (hμ : SmallCard μ)
    (hdμ : supSeq d ∈ μ) : ∃ J, J ∈ Vs μ ∧
      ∀ n, n ∈ (omega : V) → IsReflection (some omega) (app d n) (app J n) := by
  have hμL : IsLim μ := hμ.1.1
  obtain ⟨J, hJf, hJ⟩ := exists_fn
    (R := fun n J => J ∈ Vs μ ∧ IsReflection (some omega) (app d n) J) omega fun n hn => by
      obtain ⟨J, h1, h2⟩ := exists_isReflection (o := some omega) (hd.2.1 n hn) fun χ h => by
        obtain rfl := Option.some.inj h
        exact ⟨isCard_omega, Subset.refl _, (hd.2.1 n hn).1.2.1⟩
      exact ⟨J, h2 μ hμL (hμL.1.trans (hd.isLim_supSeq.2 n hn) hdμ), h1⟩
  have h1 : ∀ z, z ∈ J → ∃ n, n ∈ (omega : V) ∧ z = opair n (app J n) := fun z hz => by
    obtain ⟨n, y, hn, -, rfl⟩ := mem_prod.1 ((hJf.isFunc fun n hn => (hJ n hn).1).1 z hz)
    exact ⟨n, hn, by rw [(hJf.opair_mem_iff hn).1 hz]⟩
  refine ⟨J, hμ.mem_Vs (hμ.of_countable ((leC_of_subset fun z hz => (mem_repl (by prove_def)).2
    (h1 z hz)).trans (repl_leC omega (F := fun n => opair n (app J n)) (by prove_def))))
    fun z hz => ?_, fun n hn => (hJ n hn).2⟩
  obtain ⟨n, hn, rfl⟩ := h1 z hz
  exact opair_mem_Vs hμL (ord_mem_Vs hμL (hμL.1.trans hn hμ.2.1)) (hJ n hn).1

/-- **The construction for Exercise 5.3.** Let `⟨δ_n : n < ω⟩` be an increasing sequence of Woodin
cardinals with supremum `λ < θ`, and let `X` be a countable elementary submodel of `V_θ` that
contains this sequence and a sequence of functions as in `IsReflection`. Then `X` has a countable
extension `Y ≺ V_θ` that captures an element of each predense set `D ∈ Y` of each of the towers
`ℚ_{<δ_n}`. The proof applies the construction of Lemma 5.1 to the towers one after the other, where
the extension for `δ_n` with `n > 0` does not change the trace on `V_{δ_{n-1}+1}`. -/
theorem exists_selfGeneric_seq {d J θ X : V} (hd : IsWoodinSeq d) (hθ : SmallCard θ)
    (hdθ : supSeq d ∈ θ)
    (hJ : ∀ n, n ∈ (omega : V) → IsReflection (some omega) (app d n) (app J n))
    (hX : IsElemSub X (Vs θ)) (hXω : X ≼ᶜ omega) (hdX : d ∈ X) (hJX : J ∈ X) :
    ∃ Y, IsElemSub Y (Vs θ) ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧ ∀ n D, n ∈ (omega : V) → D ∈ Y →
      Predense (tow (some omega) (app d n)) D → Captures Y D := by
  have h1 := hd.isLim_supSeq.2
  have hθL : IsLim θ := hθ.1.1
  let S : V := sep (prod (power (Vs θ)) (Vs θ)) fun x => IsElemSub (pfst x) (Vs θ) ∧
    pfst x ≼ᶜ omega ∧ d ∈ pfst x ∧ J ∈ pfst x ∧ psnd x ∈ pfst x ∧ IsOrd (psnd x)
  have hS : ∀ {X η}, opair X η ∈ S ↔
      IsElemSub X (Vs θ) ∧ X ≼ᶜ omega ∧ d ∈ X ∧ J ∈ X ∧ η ∈ X ∧ IsOrd η := fun {X η} => by
    simp only [S]
    rw [mem_sep, opair_mem_prod, mem_power, pfst_opair, psnd_opair]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.1 _ h.2.2.2.2.1⟩, h⟩⟩
  have hS' : ∀ x, x ∈ S → ∃ X η, x = opair X η := fun x hx => by
    obtain ⟨X, η, -, -, h⟩ := mem_prod.1 ((mem_sep).1 hx).1; exact ⟨X, η, h⟩
  obtain ⟨f, Y, hf, hYf, hY, hXY, -, hYD⟩ := exists_tower_chain (o := some omega) (θ := θ) (d := d)
    (S := S) (s₀ := opair X ∅) (Q := fun _ y => pfst y ≼ᶜ omega) (by prove_def)
    (fun n hn => ⟨(hd.2.1 n hn).1.1.1, hd.2.2 n hn⟩) (hS.2 ⟨hX, hXω, hdX, hJX,
      hX.omega_subset_of_mem hθ _ empty_mem_omega, isOrd_empty⟩) (by
      rw [psnd_opair]; exact empty_mem_lim (hd.2.1 ∅ empty_mem_omega).1.1.1) (fun x hx => by
      obtain ⟨X, η, rfl⟩ := hS' x hx
      rw [pfst_opair, psnd_opair]; exact ⟨(hS.1 hx).1, (hS.1 hx).2.2.2.2.2⟩) fun n x hn hx hxn => by
      obtain ⟨X, η, rfl⟩ := hS' x hx
      rw [psnd_opair] at hxn
      obtain ⟨hX, hXω, hdX, hJX, hηX, -⟩ := hS.1 hx
      have hnX := hX.omega_subset_of_mem hθ n hn
      have hδ := (hd.2.1 n hn).1.1.1
      obtain ⟨Y, h2, h3, h4, h5, h6⟩ := exists_selfGeneric hθ hδ (hθL.1.trans (h1 n hn) hdθ)
        (hJ n hn) hX hXω (hX.app_mem_of_defF hθL (F := fun n => app J n)
          (.app hθL hX (.const hθL hX hJX) (.id hθL hX)) hnX) hηX hxn
      have hδY : succ (app d n) ∈ Y := h2.app_mem_of_defF hθL (F := fun n => succ (app d n))
        (.succ hθL h2 (.app hθL h2 (.const hθL h2 (h4 d hdX)) (.id hθL h2))) (h4 n hnX)
      refine ⟨opair Y (succ (app d n)), hS.2 ⟨h2, h3, h4 d hdX, h4 J hJX, hδY, hδ.1.succ⟩, ?_⟩
      simp only [pfst_opair, psnd_opair]
      exact ⟨trivial, h4, h5, h3, h6⟩
  rw [pfst_opair] at hXY
  refine ⟨Y, hY, ?_, hXY, hYD⟩
  rw [hYf]
  refine bigU_leC_ord isOrd_omega (Subset.refl _) (.refl _) (by prove_def) fun i hi => ?_
  have h3 := hf.app_mem hi
  obtain ⟨X, η, h⟩ := hS' _ h3
  rw [h] at h3 ⊢
  rw [pfst_opair]; exact (hS.1 h3).2.1

/-- **Corrected form of Exercise 5.3** (`ex:5.3-countable`) for countable sets: for an increasing
sequence `⟨δ_i : i < ω⟩` of Woodin cardinals with supremum `λ`, the set of the countable
`X ≺ V_{λ+1}` with `⟨δ_i : i < ω⟩ ∈ X` such that, for all `i < ω` and every predense `D ⊆ ℚ_{<δ_i}`
in `X`, there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`, is stationary. The proof applies the construction
of Lemma 5.1 to the towers one after the other (`exists_selfGeneric_seq`). -/
theorem exercise5_3_countable {d : V} (hd : IsWoodinSeq d) :
    IsStatIn (pkEq (Vs (succ (supSeq d))) omega) (Vs (succ (supSeq d)))
      (selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega) := by
  have hL := hd.isLim_supSeq.1
  have h0 : ∀ z, z ∈ (omega : V) → z ∈ Vs (succ (supSeq d)) := fun z hz =>
    Vs_subset_succ hL.1 z (ord_mem_Vs hL (omega_subset_of_isLim hL z hz))
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨∅, h0 _ empty_mem_omega⟩, fun X hX =>
    mem_power.2 (mem_pkEq.1 (mem_inter.1 hX).2).1, fun F hF => ?_⟩
  -- a countable elementary submodel of `V_θ` that contains the parameters
  obtain ⟨θ, hθ, hpθ⟩ := exists_smallCard_mem (hL.1.union (isOrd_rk (opair F d)))
  have hθL : IsLim θ := hθ.1.1
  have hdθ : supSeq d ∈ θ := hL.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : opair F d ∈ Vs θ := (mem_Vs hθL.1).2
    ((isOrd_rk _).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  obtain ⟨J, hJθ, hJ⟩ := exists_reflectionSeq hd hθ hdθ
  let p := opair (opair F d) J
  have hpθ : p ∈ Vs θ := opair_mem_Vs hθL hpθ hJθ
  obtain ⟨X, hX, hpX, -, hXω⟩ := (IsElemSub.refl (nonempty_iff.2 ⟨p, hpθ⟩)).exists_leC
    (S := upair p p) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hpθ) isOrd_omega
    (Subset.refl _) (singleton_leC (Subset.refl _))
  obtain ⟨h1, hJX⟩ := hX.of_opair_mem hθL (hpX p (by simp))
  obtain ⟨hFX, hdX⟩ := hX.of_opair_mem hθL h1
  obtain ⟨Y, hY, hYω, hXY, hYD⟩ := exists_selfGeneric_seq hd hθ hdθ hJ hX hXω hdX hJX
  have h3 : Y ∩ Vs (succ (supSeq d)) ∈ pkEq (Vs (succ (supSeq d))) omega := mem_pkEq.2
    ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYω,
      leC_of_subset fun z hz => mem_inter.2 ⟨hY.omega_subset_of_mem hθ z hz, h0 z hz⟩⟩
  exact ⟨_, mem_inter.2 ⟨inter_mem_selfGenSeq hd hθ hY (hXY d hdX) hYD, h3⟩, h3,
    hY.closedSeq_inter hθL hθ.2.1 hF (hXY F hFX)⟩

/-- **Corrected form of Exercise 5.3** (`ex:5.3`) for the full towers `ℙ_{<δ_i}`: the set of the
`X ≺ V_{λ+1}` with `|X ∩ V_{δ_i}| < δ_i` for all `i < ω` that contain the sequence and are generic
for the towers `ℙ_{<δ_i}` is stationary. The paper prints "of cardinality less than `δ_0`", for
which the statement is false (`exercise5_3_false`). The proof takes the towers one after the other,
as for `exercise5_3_countable`, with the construction for submodels that are generated by a
countable set (`exists_selfGeneric_of_isGenState`). It uses Theorem 3.10 for the families
`⟨f(a) : a ∈ V_ξ⟩` of predense sets, with `ξ < δ_i`. -/
theorem exercise5_3 {d : V} (hd : IsWoodinSeq d) :
    IsStatIn (power (Vs (succ (supSeq d)))) (Vs (succ (supSeq d))) (sep (selfGenSeq none d) fun X =>
      ∀ i, i ∈ (omega : V) → SizeLt (X ∩ Vs (app d i)) (app d i)) := by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  have hωδ : (omega : V) ∈ app d ∅ := (hd.2.1 ∅ empty_mem_omega).1.2.1
  have h0 : (∅ : V) ∈ Vs (succ (supSeq d)) :=
    Vs_subset_succ hL.1 _ (ord_mem_Vs hL (empty_mem_lim hL))
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨∅, h0⟩, fun X hX =>
    ((mem_sep).1 ((mem_sep).1 hX).1).1, fun F hF => ?_⟩
  -- the countable elementary submodel `E` of `V_θ`
  let p := opair F d
  obtain ⟨θ, hθ, hpθ⟩ := exists_smallCard_mem (hL.1.union (isOrd_rk p))
  have hθL : IsLim θ := hθ.1.1
  have hdθ : supSeq d ∈ θ := hL.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : p ∈ Vs θ := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  have hδθ : ∀ n, n ∈ (omega : V) → app d n ∈ θ := fun n hn => hθL.1.trans (h1 n hn) hdθ
  obtain ⟨E, hE, hEω, hpE, hEr⟩ := exists_reflects (o := none) hθ
    (fun n hn => ⟨hd.2.1 n hn, hδθ n hn⟩) (fun χ h => by cases h) hpθ
  obtain ⟨hFE, hdE⟩ := hE.of_opair_mem hθL hpE
  have hδE : ∀ n, n ∈ (omega : V) → succ (app d n) ∈ E := fun n hn =>
    hE.app_mem_of_defF hθL (F := fun n => succ (app d n))
      (.succ hθL hE (.app hθL hE (.const hθL hE hdE) (.id hθL hE)))
        (hE.omega_subset_of_mem hθ n hn)
  -- the towers one after the other
  let S : V := sep (prod (power (Vs θ)) (Vs θ)) fun x => IsGenState none θ E (pfst x) (psnd x) ∧
    IsOrd (psnd x)
  have hS : ∀ {X η}, opair X η ∈ S ↔ IsGenState none θ E X η ∧ IsOrd η := fun {X η} => by
    simp only [S]
    rw [mem_sep, opair_mem_prod, mem_power, pfst_opair, psnd_opair]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1.1, hE.1 _ h.1.2.2.1⟩, h⟩⟩
  have hS' : ∀ x, x ∈ S → ∃ X η, x = opair X η := fun x hx => by
    obtain ⟨X, η, -, -, h⟩ := mem_prod.1 ((mem_sep).1 hx).1; exact ⟨X, η, h⟩
  obtain ⟨f, Y, -, -, hY, hEY, hYs, hYD⟩ := exists_tower_chain (o := none) (θ := θ) (d := d)
    (S := S) (s₀ := opair E omega) (Q := fun n y => SizeLt (pfst y) (app d n)) (by prove_def)
    (fun n hn => ⟨(hd.2.1 n hn).1.1.1, hd.2.2 n hn⟩) (hS.2 ⟨isGenState_none_self hθ hE hEω
      (hE.omega_mem hθL hθ.2.1) isLim_omega, isOrd_omega⟩) (by rwa [psnd_opair]) (fun x hx => by
      obtain ⟨X, η, rfl⟩ := hS' x hx
      rw [pfst_opair, psnd_opair]; exact ⟨(hS.1 hx).1.1, (hS.1 hx).2⟩) fun n x hn hx hxn => by
      obtain ⟨X, η, rfl⟩ := hS' x hx
      rw [psnd_opair] at hxn
      obtain ⟨hX, -⟩ := hS.1 hx
      have hδ := (hd.2.1 n hn).1
      obtain ⟨Y, h2, h3, h4, h5, -, h6, h7⟩ := exists_selfGeneric_of_isGenState hθ hδ
        (hδθ n hn) (fun χ h => by cases h) hE hEω (hEr n hn) hX hxn
      obtain ⟨β, hβ, h8⟩ := id h5
      have hδO := hδ.1.1.1
      have hsub : app d n ⊆ succ (app d n) := fun z hz => mem_succ.2 (.inl hz)
      refine ⟨opair Y (succ (app d n)), hS.2 ⟨⟨h2, Subset.trans hX.2.1 h3, hδE n hn,
        h8.trans (leC_of_subset (Subset.trans (hδO.1 _ hβ) hsub)), fun y hy => ?_,
          fun _ h => by cases h⟩, hδO.succ⟩, ?_⟩
      · obtain ⟨g, b, hg, hb, hbδ, h9⟩ := h6 y hy
        exact ⟨g, b, hg, hb, Vs_subset_succ hδO b hbδ, h9⟩
      · simp only [pfst_opair, psnd_opair]
        exact ⟨trivial, h3, h4, h5, h7⟩
  rw [pfst_opair] at hEY
  refine ⟨Y ∩ Vs (succ (supSeq d)), (mem_sep).2 ⟨inter_mem_selfGenSeq hd hθ hY (hEY d hdE) hYD,
    fun i hi => ?_⟩, mem_power.2 fun z hz => (mem_inter.1 hz).2,
      hY.closedSeq_inter hθL hθ.2.1 hF (hEY F hFE)⟩
  obtain ⟨h2, h3⟩ := hYs i hi
  refine .mono (leC_of_subset fun z hz => ?_) h2
  obtain ⟨hz, hzi⟩ := mem_inter.1 hz
  have h4 := mem_inter.2 ⟨(mem_inter.1 hz).1, Vs_subset_succ (hd.2.1 i hi).1.1.1.1 z hzi⟩
  rw [h3] at h4
  exact (mem_inter.1 h4).1

/-- **Exercise 5.3** (`ex:5.3-false`) as printed is false: no `X` of size less than `δ_0` that
contains `δ_0` is generic for `ℙ_{<δ_1}`. The set of the conditions in `ℙ_{<δ_1}` whose elements
have size at least `δ_0` is predense, because `δ_1` is a limit of completely Jónsson cardinals. -/
theorem exercise5_3_false {d : V} (hd : IsWoodinSeq d) :
    ¬ IsStatIn (power (Vs (succ (supSeq d)))) (Vs (succ (supSeq d)))
      (sep (selfGenSeq none d) fun X => SizeLt X (app d ∅)) := fun hs => by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
  have hD := predense_large (hd.2.1 _ (succ_mem_omega h0)) (hd.2.2 ∅ h0)
  obtain ⟨f, hf, h2⟩ := exists_closedSeq_const (X := Vs (succ (supSeq d))) (by
    rw [Vs_succ hL.1, mem_power]
    exact fun a ha => Vs_mono (hL.1.mem (h1 _ (succ_mem_omega h0))) hL.1
      (hL.1.1 _ (h1 _ (succ_mem_omega h0))) a (mem_tow.1 (hD.1 a ha)).1 :
    (sep (tow none (app d (succ ∅))) fun a => ∀ X, X ∈ a → app d ∅ ≼ᶜ X) ∈ _)
  obtain ⟨X, hX, -, h3⟩ := (isStatIn_iff.1 hs).2.2 f hf
  obtain ⟨hX, γ, hγ, h4⟩ := (mem_sep).1 hX
  obtain ⟨e, -, he, h5⟩ := ((mem_sep).1 hX).2.2.2 _ (succ_mem_omega h0) _ (h2 X h3) hD
  have h6 := ((mem_sep).1 he).2 _ h5
  exact (hd.2.1 ∅ h0).1.1.isCard.2 γ hγ
    (h6.trans ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h4))

section Factor

variable {h : Suits o β} {h' : Suits o α} {G : Generic (towF o β h)} {G' : Generic (towF o α h')}

/-- A formula holds of functions with domains in `G' ⊆ G` in `Ult(V, G)` if and only if it holds of
them in `Ult(V, G')`: a set of `G'` that decides the formula belongs to `G`. -/
theorem los_factor_iff (hG : ∀ a, a ∈ G' → a ∈ G) {k : ℕ} (φ : L.BoundedFormula Empty k)
    {f a : Fin k → V} (ha : ∀ i, a i ∈ G') (hf : ∀ i, IsFn (f i) (a i)) :
    φ.Realize Empty.elim (fun i => cl G (f i)) ↔ φ.Realize Empty.elim fun i => cl G' (f i) := by
  have h1 : ∀ ψ : L.BoundedFormula Empty k, ψ.Realize Empty.elim (fun i => cl G' (f i)) →
      ψ.Realize Empty.elim fun i => cl G (f i) := fun ψ hψ => by
    obtain ⟨c, hc, h2⟩ := (los_cl_iff ψ ha hf).1 hψ
    exact (los_cl_iff ψ (fun i => hG _ (ha i)) hf).2 ⟨c, hG c hc, h2⟩
  refine ⟨fun h2 => ?_, h1 φ⟩
  by_contra h3
  exact BoundedFormula.realize_not.1 (h1 φ.not (BoundedFormula.realize_not.2 h3)) h2

/-- The embedding `k : Ult(V, G') → Ult(V, G)` with `k([f]_{G'}) = [f]_G`, for generic
filters `G' ⊆ G` of the towers below `α` and `β`. -/
noncomputable def factorMap (hG : ∀ a, a ∈ G' → a ∈ G) : (uf G').Ult ↪ₑ[L] (uf G).Ult :=
  elemOf (Quotient.lift (fun f : (uf G').Fnc => cl G f.val) fun f g ⟨c, hc, h1, h2, h3⟩ =>
    (cl_eq_iff (hG _ f.dm_mem) (hG _ g.dm_mem) f.isFn g.isFn).2 ⟨c, hG c hc, h1, h2, h3⟩)
    fun _ φ u => by
      choose f hf using fun i => (uf G').cls_surjective (u i)
      obtain rfl : (fun i => (uf G').cls (f i)) = u := funext hf
      refine (los_factor_iff hG φ (fun i => (f i).dm_mem) fun i => (f i).isFn).trans ?_
      rw [show (fun i => cl G' (f i).val) = fun i => (uf G').cls (f i) from
        funext fun i => cl_eq_cls (f i).dm_mem (f i).isFn]

theorem factorMap_cl (hG : ∀ a, a ∈ G' → a ∈ G) {f a : V} (ha : a ∈ G') (hf : IsFn f a) :
    factorMap hG (cl G' f) = cl G f := by
  rw [cl_eq_cls ha hf]; rfl

end Factor

/-- **Remark 5.4** (`rem:5.4`). Suppose that `α < β` are limit ordinals greater than `ω`, and that
`G ⊆ ℙ_{<β}` is a generic filter such that `G' = G ∩ ℙ_{<α}` is `V`-generic for `ℙ_{<α}`. Then the
embedding `k : Ult(V, G') → Ult(V, G)` with `k([f]_{G'}) = [f]_G` is elementary, commutes with the
generic embeddings, and has critical point at least `α`. The same holds for the towers `ℚ^κ_{<β}`.
The paper prints `G ⊆ ℙ_{<α}` for `G ⊆ ℙ_{<β}`. The map is elementary by Łoś's theorem, and it fixes
the elements of `V_α` because the functions of Remark 1.12 represent them in both ultrapowers. -/
theorem remark5_4 {h : Suits o β} {h' : Suits o α} (G : Generic (towF o β h))
    (G' : Generic (towF o α h')) (hG : ∀ a, a ∈ G' ↔ a ∈ G ∧ a ∈ tow o α) :
    ∃ k : (uf G').Ult ↪ₑ[L] (uf G).Ult, (∀ f a, a ∈ G' → IsFn f a → k (cl G' f) = cl G f) ∧
      (∀ x, k ((uf G').j x) = (uf G).j x) ∧ ∀ x, x ∈ Vs α → k (wf G' x) = wf G x := by
  have h1 : ∀ a, a ∈ G' → a ∈ G := fun a ha => ((hG a).1 ha).1
  obtain ⟨a, ha⟩ := G'.exists_mem
  refine ⟨factorMap h1, fun f a ha hf => factorMap_cl h1 ha hf, fun x => ?_, fun x hx => ?_⟩
  · rw [← cl_const ha, factorMap_cl h1 ha (isFn_lam _), cl_const (h1 a ha)]
  · obtain ⟨b, hb, -, h2⟩ := gen_exists_ge ha (Vs_mem_Vs h'.lim
      (h'.lim.2.2 _ ((mem_Vs h'.lim.1).1 hx)))
    have h3 : Vs (succ (rk x)) ⊆ sUnion b := h2 ▸ fun z hz => mem_union.2 (.inr hz)
    have h4 : IsTrans (Vs (succ (rk x))) := isTrans_Vs (isOrd_rk x).succ
    rw [remark1_12_wf G' h4 (mem_Vs_succ_rk x) hb h3, factorMap_cl h1 hb (isFn_lam _),
      remark1_12_wf G h4 (mem_Vs_succ_rk x) (h1 b hb) h3]

end Larson2012
