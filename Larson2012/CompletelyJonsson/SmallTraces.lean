module

public import Larson2012.CompletelyJonsson.Basic
public import Larson2012.StationaryTower.GenericUltrapower

/-!
# Conditions of the size-`κ` tower with small traces

Below a completely Jónsson cardinal `l > κ`, for an uncountable cardinal `κ`, the subsets of `l` of
size `κ` whose trace on `κ` is countably infinite form a condition of `ℚ^κ_{<α}`. It is
incompatible with `[κ]^κ`, so that Remark 1.7 fails for the generic filters that contain it
(`remark1_7_false_of_isComplJonsson`). Such cardinals `l` exist, for example, if there is a
measurable cardinal between `κ` and `α` (`isComplJonsson_of_isMeasurable`).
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

end Larson2012
