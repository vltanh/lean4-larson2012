module

public import Larson2012.StationaryTower.CriticalPointLemmas
public import SetModel.SetTheory.Constructible

/-!
# The critical point (Section 1, 1.15 to 1.23)

The critical point of the generic embedding `j : V → Ult(V, G)` is defined by `IsCritOf`, which does
not assume that `Ult(V, G)` is wellfounded. For an ordinal `l < α`, the critical point is `l` if and
only if `j(β) = β` for all `β < l` and `l < j(l)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ l : V} {h : Suits o α}

/-- **Remark 1.15** (`rem:1.15-forces`). The condition of Chang's Conjecture forces `j(ω₁) = ω₂`, in
`ℙ_{<α}` and in `ℚ^{ω₁}_{<α}`. -/
theorem remark1_15_forces {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) (hα : ω₂ ∈ α)
    (ho : o = none ∨ o = some ω₁) (G : Generic (towF o α h)) (hG : changSet ω₁ ω₂ ∈ G) :
    (uf G).j ω₁ = wf G ω₂ := by
  have hω : omega ⊆ ω₁ := h1.1.1 _ ((h1.2 _).2 ⟨isOrd_omega, .refl _⟩)
  have hU : sUnion (changSet ω₁ ω₂) = ω₂ := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨X, hX, hz⟩ := mem_sUnion.1 hz
      rw [changSet, mem_sep, mem_power] at hX
      exact hX.1 z hz
    · obtain ⟨X, h3, h4, h5⟩ := Crit.exists_ot_eq h1.1 hω (h2 ▸ hz)
      refine mem_sUnion.2 ⟨X, ?_, h5⟩
      rw [changSet, mem_sep, mem_power, h2]
      exact ⟨h3, h4⟩
  have hO : IsOrd ω₂ := h2 ▸ Crit.isOrd_csucc ω₁
  have h3 := (lemma1_11_3 G (G.mem_P hG)).1 hG
  rw [hU] at h3
  rw [← Crit.ot_of_mem_j_changSet _ h3]
  exact (lemma1_11_2_collapse G (ord_mem_Vs h.lim hα) hO.1).1

/-- **Lemma 1.16** (`lem:1.16`), first part: for a cardinal `λ < α` of uncountable cofinality and a
generic filter `G ⊆ ℙ_{<α}`, `λ ∈ G` if and only if `λ` is the critical point of the generic
embedding. -/
theorem lemma1_16_full {h : Suits none α} (G : Generic (towF none α h)) (hl : IsCard l)
    (hc : omega ∈ cof l) (hlα : l ∈ α) : l ∈ G ↔ IsCritOf (uf G).j l := by
  obtain ⟨hU, hst⟩ := exercise1_14_stat hl hc
  have hV : l ∈ Vs α := ord_mem_Vs h.lim hlα
  rw [lemma1_11_3 G (mem_tow_none.2 ⟨hV, hst⟩), hU]
  exact Crit.isCritOf_iff_image_mem _ hl.1 (lemma1_11_1_im G hV)

/-- **Lemma 1.16** (`lem:1.16`), second part: for a cardinal `λ ≤ κ⁺ < α` and a generic filter
`G ⊆ ℚ^κ_{<α}`, the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G`, as a stationary subset of
`[κ⁺]^κ`, if and only if `λ` is the critical point of the generic embedding. For an uncountable `κ` the hypothesis `[κ⁺]^κ ∈ G` is
needed. It follows from `MeetsSize G`, and it holds for all `G` if `κ = ω`. -/
theorem lemma1_16_size_infinite {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hl : IsCard l) (hω : omega ⊆ l) (hlκ : l ⊆ csucc κ)
    (hα : csucc κ ∈ α) :
    sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l) ∈ G ↔ IsCritOf (uf G).j l := by
  obtain ⟨hκ, hκω, -⟩ := h.size κ rfl
  have hU := Crit.sUnion_pkEq_csucc h
  have hV : csucc κ ∈ Vs α := ord_mem_Vs h.lim hα
  have hm : ∀ X, X ∈ sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l) ↔
      X ∈ pkEq (csucc κ) κ ∧ X ∩ l ∈ l := fun X => mem_sep (by prove_def)
  -- the union of the condition is `κ⁺`
  have h1 : sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l) ∈ G →
      sUnion (sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l)) = csucc κ := fun h1 => by
    refine Subset.antisymm (fun z hz => ?_) fun β hβ => ?_
    · obtain ⟨X, hX, hz⟩ := mem_sUnion.1 hz
      exact (mem_pkEq.1 ((hm X).1 hX).1).1 z hz
    · obtain ⟨X, hX⟩ := nonempty_iff.1 fun h0 => (uf G).empty_notMem (h0 ▸ h1)
      obtain ⟨hX, hXl⟩ := (hm X).1 hX
      obtain ⟨h2, h3, h4⟩ := mem_pkEq.1 hX
      obtain ⟨hβO, hβκ⟩ := Crit.mem_csucc.1 hβ
      have h0 : ∅ ∈ κ := hκω _ empty_mem_omega
      have key : ∀ S, S ⊆ csucc κ → S ≼ᶜ κ → β ∈ S → (X ∪ S) ∩ l ∈ l →
          β ∈ sUnion (sep (pkEq (csucc κ) κ) (fun X => X ∩ l ∈ l)) := fun S hS hSκ hβS hSl =>
        mem_sUnion.2 ⟨X ∪ S, (hm _).2 ⟨mem_pkEq.2 ⟨fun z hz => (mem_union.1 hz).elim (h2 z) (hS z),
          union_leC_ord hκ.1 hκω h3 hSκ, h4.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))⟩,
          hSl⟩, mem_union.2 (.inr hβS)⟩
      by_cases hβl : β ∈ l
      · have h5 := (Crit.isLim_of_isCard hl hω).2.2 β hβl
        refine key (succ β) (fun z hz => hlκ z (hl.1.1 _ h5 z hz))
          (union_leC_ord hκ.1 hκω hβκ (Crit.singleton_leC β h0)) (by simp) ?_
        have h6 : (X ∪ succ β) ∩ l = (X ∩ l) ∪ succ β := ext fun z => by
          rw [mem_inter, mem_union, mem_union, mem_inter]
          exact ⟨fun h => h.1.imp_left fun h' => ⟨h', h.2⟩, fun h =>
            ⟨h.imp_left And.left, h.elim And.right fun h' => hl.1.1 _ h5 z h'⟩⟩
        rw [h6]
        exact hl.1.union_mem hXl h5
      · refine key (upair β β) (fun z hz => ?_) (Crit.singleton_leC β h0) (by simp) ?_
        · rw [mem_upair, or_self] at hz; exact hz ▸ hβ
        · have h6 : (X ∪ upair β β) ∩ l = X ∩ l := ext fun z => by
            simp only [mem_inter, mem_union, mem_upair, or_self]
            exact ⟨fun ⟨h, h'⟩ => ⟨h.resolve_right fun e => hβl (e ▸ h'), h'⟩,
              fun ⟨h, h'⟩ => ⟨.inl h, h'⟩⟩
          rw [h6]; exact hXl
  -- `j[κ⁺] ∩ j(λ) = j[λ]`
  rw [← Crit.isCritOf_iff_image_mem _ hl.1 (Crit.mem_im_inter G hV hlκ)]
  have h3 := Crit.sep_mem_iff G hG (P := fun _ c => c 0 ∩ c 1 ∈ c 1) (by prove_up) l
  rw [hU] at h3
  exact ⟨fun h => h3.1 ⟨h, h1 h⟩, fun h => (h3.2 h).1⟩

theorem lemma1_16_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hl : IsCard l) (hlκ : l ⊆ csucc κ) (hα : csucc κ ∈ α) :
    OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ l ∈ l) ↔ IsCritOf (uf G).j l := by
  sorry

/-- **Lemma 1.17** (`lem:1.17`). If `κ` is a `ℶ`-fixed point and `G ⊆ ℙ_{<κ}` is a generic filter,
then some uncountable regular cardinal `λ < κ` belongs to `G`. -/
theorem lemma1_17 (hκ : IsBethFixed κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∃ l, l ∈ κ ∧ IsReg l ∧ omega ∈ l ∧ l ∈ G := by
  sorry

/-! ### Exercises on the critical point -/

/-- **Exercise 1.18** (`ex:1.18`). The generic elementary embedding induced by `ℙ_{<α}` always has a
critical point. -/
theorem exercise1_18 {h : Suits none α} (G : Generic (towF none α h)) :
    ∃ l, IsCritOf (uf G).j l := by
  sorry

/-- **Exercise 1.19** (`ex:1.19`). For a generic filter `G ⊆ ℚ^κ_{<α}`, with `κ⁺ < α`, there is an
ordinal `λ ≤ κ⁺` such that the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G`, as a stationary
subset of `[κ⁺]^κ`. For an uncountable `κ` the hypothesis `[κ⁺]^κ ∈ G` is needed, as in Lemma 1.16: it follows from the
conclusion. -/
theorem exercise1_19 {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hα : csucc κ ∈ α) :
    ∃ l, IsOrd l ∧ l ⊆ csucc κ ∧
      OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ l ∈ l) := by
  sorry

/-- **Exercise 1.20** (`ex:1.20`). Forcing with `ℚ^κ_{<α}` below the condition `κ⁺ ∖ κ` adds
surjections from `κ` onto each `V_β`, for `0 < β < α`. -/
theorem exercise1_20 {h : Suits (some κ) α} (hα : csucc κ ∈ α) :
    csucc κ \ κ ∈ tow (some κ) α ∧ ∀ G : Generic (towF (some κ) α h), csucc κ \ κ ∈ G →
      ∀ β, β ∈ α → β ≠ ∅ → ∃ f : G.Ext, IsFunc f (G.chkEmb κ) (G.chkEmb (Vs β)) ∧
        ∀ y, y ∈ Vs β → ∃ ξ, ξ ∈ κ ∧ app f (G.chkEmb ξ) = G.chkEmb y := by
  sorry

/-- **Exercise 1.21** (`ex:1.21`). If `V = L` and `α > ω₁`, then some function `f : ω₁ → ω₁`
satisfies `[f]_G > β` for all `β < α`, for every generic filter `G ⊆ ℚ_{<α}`. Also
`j(ω₁) > [f]_G`. The domain of `f` in the countable tower is the condition `ω₁ ∖ ω`. -/
theorem exercise1_21 (hL : ∀ x : V, InL ∅ x) {ω₁ : V} (h1 : IsOmega1 ω₁) (hα : ω₁ ∈ α)
    {h : Suits (some omega) α} : ∃ f, IsFunc f (ω₁ \ omega) ω₁ ∧
      ∀ G : Generic (towF (some omega) α h), ω₁ \ omega ∈ G ∧ cl G f ∈ (uf G).j ω₁ ∧
        ∀ β, β ∈ α → wf G β ∈ cl G f := by
  sorry

/-- **Remark 1.22** (`rem:1.22`). Assume `V = L`. If the critical point of the generic embedding
induced by `ℙ_{<α}` or `ℚ^κ_{<α}` is a successor cardinal `γ⁺ < α`, then `Ult(V, G)` satisfies
`V = L` and contains a subset of `γ` that is not in `V`, and `j(γ⁺)` is ill-founded. -/
theorem remark1_22 (hL : ∀ x : V, InL ∅ x) (G : Generic (towF o α h)) {γ : V} (hγ : IsCard γ)
    (hγω : omega ⊆ γ) (hα : csucc γ ∈ α) (hc : IsCritOf (uf G).j (csucc γ)) :
    (∀ x : (uf G).Ult, InL ∅ x) ∧ (∃ u : (uf G).Ult, u ⊆ wf G γ ∧ ∀ x, x ∈ Vs α → u ≠ wf G x) ∧
      IllFounded G ((uf G).j (csucc γ)) := by
  sorry

/-- **Extra Credit 1.23** (`q:1.23`). The answer to the question is yes: if the limit ordinal
`α > ω` is not a `ℶ`-fixed point, then some condition of `ℙ_{<α}` forces that the critical point of
the generic embedding is at least `α`. The condition is `{V_β}` for some `β < α` with
`|V_β| ≥ |α|`. -/
theorem extraCredit1_23 (h : Suits none α) (hα : ¬ IsBethFixed α) :
    ∃ β, β ∈ α ∧ upair (Vs β) (Vs β) ∈ tow none α ∧
      ∀ G : Generic (towF none α h), upair (Vs β) (Vs β) ∈ G →
        (∀ γ, γ ∈ α → (uf G).j γ = wf G γ) ∧ ∀ l, IsCritOf (uf G).j l → α ⊆ l := by
  sorry

end Larson2012
