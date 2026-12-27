module

public import Larson2012.CompletelyJonsson.Basic
public import Larson2012.StationaryTower.CriticalPointLemmas

/-!
# Conditions of the size-`κ` tower with small traces

Below a completely Jónsson cardinal `l > κ`, for an uncountable cardinal `κ`, the subsets of `l` of
size `κ` whose trace on `κ` is countably infinite form a condition of `ℚ^κ_{<α}`. It is
incompatible with `[κ]^κ`, so that Remark 1.7 fails for the generic filters that contain it
(`remark1_7_false_of_isComplJonsson`). Such cardinals `l` exist, for example, if there is a
measurable cardinal between `κ` and `α` (`isComplJonsson_of_isMeasurable`).

If `l > κ⁺`, the subsets of `l` of size `κ` whose trace on `κ⁺` is countably infinite form a
condition as well. It forces that the generic embedding has a critical point `λ ≤ κ⁺`, although no
set of the form `{X ∈ [κ⁺]^κ | X ∩ λ ∈ λ}` belongs to the generic filter. So the second part of
Lemma 1.16 and Exercise 1.19 fail for uncountable `κ` (`lemma1_16_size_false_of_isComplJonsson`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ α l : V}

/-- The sets `A ⊆ l` of size `κ` whose trace on `κ` is countably infinite. -/
noncomputable def smallTraceSet (κ l : V) : V :=
  sep (power l) fun A => A ∩ κ ∈ pkEq κ omega ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A

theorem mem_smallTraceSet {A : V} : A ∈ smallTraceSet κ l ↔
    A ⊆ l ∧ A ∩ κ ∈ pkEq κ omega ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A := by
  rw [smallTraceSet, mem_sep (by prove_def), mem_power]

/-- The argument is that of Remark 2.2: the lift of the condition `[κ]^ω` to the subsets of `V_l`
of size `κ` is stationary. -/
theorem exists_mem_smallTraceSet (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : κ ∈ l) {f : V} (hf : IsFunc f (FinSeq l) l) :
    ∃ A, A ∈ smallTraceSet κ l ∧ ClosedSeq f A := by
  have hlL := hl.1.1.1
  have hlO := hlL.1
  have hωκ : omega ⊆ κ := hκ.1.1 _ hω
  have hs : Suits (some omega) l := ⟨hlL, hl.1.2.1, fun ν hν => by
    obtain rfl := Option.some.inj hν
    exact ⟨isCard_omega, Subset.refl _, fun h1 => hl.1.1.isCard.2 _ hl.1.2.1
      ((leC_of_subset (ord_subset_Vs_self hlO)).trans h1)⟩⟩
  have hfit : Fits (some omega) κ := ⟨nonempty_iff.2 ⟨_, hω⟩, fun ν hν => by
    obtain rfl := Option.some.inj hν
    exact leC_of_subset hωκ⟩
  obtain ⟨h2, h3, -⟩ := mem_tow_some.1 (hs.subs_mem hfit (ord_mem_Vs hlL hκl))
  have hU : sUnion (pkEq κ omega) = κ := hs.sUnion_subs hfit
  have hst := remark2_2_eq hl (a := pkEq κ omega) (mem_tow_none.2 ⟨h2, h3⟩) hκ hωκ
    (by rw [hU]; exact .refl κ) (hlO.1 _ hκl)
  have hlV := ord_subset_Vs_self hlO
  obtain ⟨F, hF, h4⟩ := exists_fn (R := fun s y => y ∈ l ∧ (s ∈ FinSeq l → y = app f s))
    (FinSeq (Vs l)) fun s _ => by
      by_cases h : s ∈ FinSeq l
      · exact ⟨app f s, hf.app_mem h, fun _ => rfl⟩
      · exact ⟨κ, hκl, fun h' => (h h').elim⟩
  obtain ⟨X, hX, -, h5⟩ := (isStatIn_iff.1 hst).2.2 F (hF.isFunc fun s hs => hlV _ (h4 s hs).1)
  obtain ⟨h6, h7, h8, h9⟩ := (mem_sep (by prove_def)).1 hX
  rw [hU] at h7
  have h10 : X ∩ l ∩ κ = X ∩ κ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hlO.1 _ hκl _ h.2⟩, h.2⟩⟩
  refine ⟨X ∩ l, mem_smallTraceSet.2 ⟨fun z hz => (mem_inter.1 hz).2, h10 ▸ h7, h8, h9⟩,
    fun s hs => ?_⟩
  have h11 : s ∈ FinSeq l := FinSeq_mono (fun z hz => (mem_inter.1 hz).2) s hs
  have h12 : s ∈ FinSeq X := FinSeq_mono (fun z hz => (mem_inter.1 hz).1) s hs
  obtain ⟨h13, h14⟩ := h4 s (FinSeq_mono hlV s h11)
  exact mem_inter.2 ⟨h14 h11 ▸ h5 s h12, h14 h11 ▸ h13⟩

theorem sUnion_smallTraceSet (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : κ ∈ l) : sUnion (smallTraceSet κ l) = l := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact (mem_smallTraceSet.1 hA).1 z hz
  · obtain ⟨A, hA, h1⟩ := exists_mem_smallTraceSet hl hκ hω hκl (f := lam (FinSeq l) fun _ => z)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz)
    have h2 := app_empty_mem h1
    rw [app_lam (empty_mem_FinSeq l)] at h2
    exact mem_sUnion.2 ⟨A, hA, h2⟩

/-- Below a completely Jónsson cardinal `l` with `κ < l < α`, the sets of size `κ` with countable
trace on `κ` form a condition of the size-`κ` tower. -/
theorem smallTraceSet_mem_tow (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ) (hκl : κ ∈ l)
    (hα : IsLim α) (hlα : l ∈ α) : smallTraceSet κ l ∈ tow (some κ) α := by
  have hU := sUnion_smallTraceSet hl hκ hω hκl
  refine mem_tow_some.2 ⟨isTrans_mem_Vs hα (fun A hA => mem_power.2 (mem_smallTraceSet.1 hA).1)
    (power_mem_Vs hα (ord_mem_Vs hα hlα)), stat_iff.2 ?_, fun A hA => (mem_smallTraceSet.1 hA).2.2⟩
  rw [hU]
  exact ⟨nonempty_iff.2 ⟨κ, hκl⟩, fun f hf => exists_mem_smallTraceSet hl hκ hω hκl hf⟩

/-- This condition is incompatible with `[κ]^κ`. -/
theorem smallTraceSet_incompatible (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : κ ∈ l) (h : Suits (some κ) α) :
    ¬ ∃ d, d ∈ tow (some κ) α ∧ Pr d (smallTraceSet κ l) ∧ Pr d (pkEq κ κ) := by
  rintro ⟨d, hd, h1, h2⟩
  obtain ⟨D, hD⟩ := (mem_tow_some.1 hd).2.1.ne_empty
  have hκκ : sUnion (pkEq κ κ) = κ := h.sUnion_subs (o := some κ)
    ⟨nonempty_iff.2 ⟨_, hω⟩, fun ν hν => by obtain rfl := Option.some.inj hν; exact .refl _⟩
  have h3 := h1.2 D hD
  have h4 := h2.2 D hD
  rw [sUnion_smallTraceSet hl hκ hω hκl] at h3
  rw [hκκ] at h4
  have h5 := (mem_smallTraceSet.1 h3).2.1
  have h6 : D ∩ l ∩ κ = D ∩ κ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hl.1.1.1.1.1 _ hκl _ h.2⟩, h.2⟩⟩
  rw [h6] at h5
  exact hκ.2 _ hω ((mem_pkEq.1 h4).2.2.trans (mem_pkEq.1 h5).2.1)

/-- Remark 1.7 fails for the size-`κ` tower, for every uncountable cardinal `κ` with a completely
Jónsson cardinal between `κ` and `α`: the subsets of `l` of size `κ` with a countably infinite trace
on `κ` form a condition, and `[κ]^κ` belongs to no generic filter that contains it. -/
theorem remark1_7_false_of_isComplJonsson (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : κ ∈ l) (hlα : l ∈ α) {h : Suits (some κ) α} :
    smallTraceSet κ l ∈ tow (some κ) α ∧
      ∀ G : Generic (towF (some κ) α h), smallTraceSet κ l ∈ G → pkEq κ κ ∉ G :=
  ⟨smallTraceSet_mem_tow hl hκ hω hκl h.lim hlα, fun G hG hP => by
    obtain ⟨d, hd, h1, h2⟩ := gen_dir hG hP
    exact smallTraceSet_incompatible hl hκ hω hκl h ⟨d, gen_mem_tow hd, h1, h2⟩⟩

/-! ### Lemma 1.16 and Exercise 1.19 -/

/-- The sets `A ⊆ l` of size `κ` whose trace on `κ⁺` is countably infinite. -/
noncomputable def smallTraceSetSucc (κ l : V) : V :=
  sep (power l) fun A => A ∩ csucc κ ∈ pkEq (csucc κ) omega ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A

theorem mem_smallTraceSetSucc {A : V} : A ∈ smallTraceSetSucc κ l ↔
    A ⊆ l ∧ A ∩ csucc κ ∈ pkEq (csucc κ) omega ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A := by
  rw [smallTraceSetSucc, mem_sep (by prove_def), mem_power]

/-- Every closed set of size `κ⁺` with a countable trace on `κ⁺` has a closed subset of size `κ`
with the same trace. -/
theorem exists_mem_smallTraceSetSucc (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : csucc κ ∈ l) {f : V} (hf : IsFunc f (FinSeq l) l) :
    ∃ A, A ∈ smallTraceSetSucc κ l ∧ ClosedSeq f A := by
  have hωκ : omega ⊆ κ := hκ.1.1 _ hω
  have hκs : κ ∈ csucc κ := mem_csucc_self hκ.1
  obtain ⟨A, hA, hAf⟩ := exists_mem_smallTraceSet hl (isCard_csucc κ)
    ((isOrd_csucc κ).trans hω hκs) hκl hf
  obtain ⟨h1, h2, -, i, hi⟩ := mem_smallTraceSet.1 hA
  have h3 := mem_pkEq.1 h2
  have hκκ : κ ⊆ csucc κ := subset_csucc hκ.1
  have hR : repl κ (app i) ⊆ A := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact hi.1.app_mem (hκκ x hx)
  have hR1 : κ ≼ᶜ repl κ (app i) :=
    leC_of (F := app i) (fun x hx => (mem_repl (by prove_def)).2 ⟨x, hx, rfl⟩)
      (fun x y hx hy h => hi.2 x y (hκκ x hx) (hκκ y hy) h) (by prove_def)
  obtain ⟨B, h4, h5, h6, h7⟩ := exists_closedSeq_sub hf h1 hAf
    (A := repl κ (app i) ∪ (A ∩ csucc κ)) (fun z hz => (mem_union.1 hz).elim (hR z)
      fun h => (mem_inter.1 h).1) hκ.1 hωκ
    (union_leC_ord hκ.1 hωκ (repl_leC κ (by prove_def)) (h3.2.1.trans (leC_of_subset hωκ)))
  have h8 : B ∩ csucc κ = A ∩ csucc κ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h5 z h.1, h.2⟩, fun h => ⟨h4 z (mem_union.2 (.inr (mem_inter.2 h))), h.2⟩⟩
  exact ⟨B, mem_smallTraceSetSucc.2 ⟨Subset.trans h5 h1, h8 ▸ h2, h7,
    hR1.trans (leC_of_subset fun z hz => h4 z (mem_union.2 (.inl hz)))⟩, h6⟩

theorem sUnion_smallTraceSetSucc (hl : IsComplJonsson l) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hκl : csucc κ ∈ l) : sUnion (smallTraceSetSucc κ l) = l := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact (mem_smallTraceSetSucc.1 hA).1 z hz
  · obtain ⟨A, hA, h1⟩ := exists_mem_smallTraceSetSucc hl hκ hω hκl (f := lam (FinSeq l) fun _ => z)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz)
    have h2 := app_empty_mem h1
    rw [app_lam (empty_mem_FinSeq l)] at h2
    exact mem_sUnion.2 ⟨A, hA, h2⟩

/-- The second part of Lemma 1.16 and Exercise 1.19 fail for generic filters `G ⊆ ℚ^κ_{<α}` that do
not contain `[κ⁺]^κ`. Let `κ` be an uncountable cardinal, and let `l` be a completely Jónsson
cardinal with `κ⁺ < l < α`. The subsets of `l` of size `κ` with a countably infinite trace on `κ⁺`
form a condition. If `G` contains it, then the generic embedding has a critical point `λ ≤ κ⁺`,
because `j[κ⁺]` is countable in the ultrapower. But for no `λ` does the set of the `X ∈ [κ⁺]^κ` with
`X ∩ λ ∈ λ` belong to `G`, as a stationary subset of `[κ⁺]^κ`. -/
theorem lemma1_16_size_false_of_isComplJonsson (hl : IsComplJonsson l) (hκ : IsCard κ)
    (hω : omega ∈ κ) (hκl : csucc κ ∈ l) (hlα : l ∈ α) {h : Suits (some κ) α} :
    smallTraceSetSucc κ l ∈ tow (some κ) α ∧
      ∀ G : Generic (towF (some κ) α h), smallTraceSetSucc κ l ∈ G →
        (∃ m, m ⊆ csucc κ ∧ IsCritOf (uf G).j m) ∧
        ∀ m, ¬ OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ m ∈ m) := by
  have hU := sUnion_smallTraceSetSucc hl hκ hω hκl
  have hlO : IsOrd l := hl.1.1.1.1
  have hκα : csucc κ ∈ α := h.lim.1.trans hκl hlα
  have hκκ : csucc κ ⊆ l := hlO.1 _ hκl
  refine ⟨mem_tow_some.2 ⟨isTrans_mem_Vs h.lim (fun A hA => mem_power.2
    (mem_smallTraceSetSucc.1 hA).1) (power_mem_Vs h.lim (ord_mem_Vs h.lim hlα)), stat_iff.2 ?_,
    fun A hA => (mem_smallTraceSetSucc.1 hA).2.2⟩, fun G hG => ⟨?_, fun m hm => ?_⟩⟩
  · rw [hU]
    exact ⟨nonempty_iff.2 ⟨_, hκl⟩, fun f hf => exists_mem_smallTraceSetSucc hl hκ hω hκl hf⟩
  · refine Crit.exists_isCritOf _ (isOrd_csucc κ) (lemma1_11_1_im G (ord_mem_Vs h.lim hκα))
      fun hF => ?_
    have h1 := (lemma1_11_3 G (gen_mem_tow hG)).1 hG
    rw [hU] at h1
    have h2 := (up_j_iff (P := fun _ c => ∀ A, A ∈ c 0 → A ∩ c 1 ≼ᶜ omega) (by prove_up) (uf G)
      ![smallTraceSetSucc κ l, csucc κ]).2
        (fun A hA => (mem_pkEq.1 (mem_smallTraceSetSucc.1 hA).2.1).2.1) _ h1
    have h3 := (up_j_iff (P := fun _ c => ¬ c 0 ≼ᶜ omega) (by prove_up) (uf G) ![csucc κ]).2
      fun h => (isCard_csucc κ).2 _ ((isOrd_csucc κ).trans hω (mem_csucc_self hκ.1)) h
    refine h3 ((leC_of_subset fun z hz => mem_inter.2 ⟨?_, hz⟩).trans h2)
    obtain ⟨x, hx, rfl⟩ := hF z hz
    exact (lemma1_11_1_im G (ord_mem_Vs h.lim hlα) _).2 ⟨x, hκκ x hx, rfl⟩
  · obtain ⟨d, hd, h1, h2⟩ := gen_dir hG hm.1
    obtain ⟨D, hD⟩ := (mem_tow_some.1 (gen_mem_tow hd)).2.1.ne_empty
    have h3 := h1.2 D hD
    have h4 := h2.2 D hD
    rw [hU] at h3
    rw [hm.2] at h4
    have h5 := (mem_smallTraceSetSucc.1 h3).2.1
    have h6 : D ∩ l ∩ csucc κ = D ∩ csucc κ := ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hκκ z h.2⟩, h.2⟩⟩
    rw [h6] at h5
    exact hκ.2 _ hω ((mem_pkEq.1 ((mem_sep (by prove_def)).1 h4).1).2.2.trans (mem_pkEq.1 h5).2.1)

end Larson2012
