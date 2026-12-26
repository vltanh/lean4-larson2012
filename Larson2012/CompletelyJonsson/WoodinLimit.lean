module

public import Larson2012.CompletelyJonsson.Basic
public import SetModel.SetTheory.ModerateMeasures

/-!
# Completely Jónsson cardinals below a Woodin cardinal

A Woodin cardinal is a limit of measurable cardinals (`IsWoodin.exists_isMeasurable`): the critical
point `κ` of an elementary embedding `j` carries the ultrafilter of the sets `Z ⊆ κ` with
`κ ∈ j(Z)`. By Theorem 2.4 a Woodin cardinal is a limit of completely Jónsson cardinals
(`IsWoodin.isLimJonsson`). The proof of Corollary 3.11 uses this.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

/-- A filter on the uncountable cardinal `κ` with cofinal members, such that each function from `κ`
to an element of `κ` is constant on a member, is a `κ`-complete nonprincipal ultrafilter. -/
theorem isMeasOn_of_isModMeas [IsZF V] {κ D : V} (h : IsModMeas κ D) (hκ : IsCard κ)
    (hω : omega ∈ κ) : IsMeasOn D κ := by
  have hκO := hκ.1
  have hl : IsLim κ := h.isLim hκO
  have hdisj : ∀ Z Y, Z ∈ D → Y ∈ D → (∀ s, s ∈ Z → s ∈ Y → False) → False :=
    fun Z Y hZ hY h1 => by
      obtain ⟨T, hT, h2, h3⟩ := h.inter Z hZ Y hY
      obtain ⟨s, hs⟩ := h.nonempty_of_mem hT
      exact h1 s (h2 s hs) (h3 s hs)
  have hcompl : ∀ γ f, γ ∈ κ → IsFunc f γ D → sep κ (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ D := by
    intro γ f hγ hf
    have hγO := hκO.mem hγ
    -- the least index of a set that does not contain `s`
    let F : V → V := fun s => lst fun ξ => ξ = γ ∨ s ∉ app f ξ
    have hF : ∀ s, IsOrd (F s) ∧ (F s = γ ∨ s ∉ app f (F s)) ∧
        ∀ ξ, ξ ∈ F s → ¬ (ξ = γ ∨ s ∉ app f ξ) := fun s =>
      lst_spec (P := fun ξ => ξ = γ ∨ s ∉ app f ξ) hγO (.inl rfl)
    have hFγ : ∀ s, F s ∈ succ γ := fun s => by
      refine ((hF s).1.mem_succ_iff hγO).2 (lst_subset (P := fun ξ => ξ = γ ∨ s ∉ app f ξ) hγO
        (.inl rfl))
    obtain ⟨Z, hZ, i, hi, h1⟩ := h.const (succ γ) (hl.2.2 _ hγ) (lam κ F)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hFγ s)
    have hZκ := h.sub Z hZ
    have h2 : ∀ s, s ∈ Z → F s = i := fun s hs => by rw [← h1 s hs, app_lam (hZκ s hs)]
    rcases mem_succ.1 hi with hi | rfl
    · refine (hdisj Z _ hZ (hf.app_mem hi) fun s hs hs' => ?_).elim
      have h3 := (hF s).2.1
      rw [h2 s hs] at h3
      exact h3.elim (fun h4 => mem_irrefl _ (h4 ▸ hi)) fun h4 => h4 hs'
    · refine h.up Z hZ _ (fun s hs => (mem_sep).2 ⟨hZκ s hs, fun ξ hξ => ?_⟩)
        fun s hs => ((mem_sep).1 hs).1
      have h3 := (hF s).2.2 ξ (h2 s hs ▸ hξ)
      push Not at h3
      exact h3.2
  refine ⟨hκ, hω, ⟨h.sub, fun h0 => ?_, fun A B hA => h.up A hA B, fun A hA => ?_, hcompl⟩,
    fun ξ hξ h0 => ?_⟩
  · exact let ⟨s, hs⟩ := h.nonempty_of_mem h0; notMem_empty s hs
  · classical
    have h2 : succ (succ ∅) ∈ κ :=
      hκO.trans (succ_mem_omega (succ_mem_omega empty_mem_omega)) hω
    obtain ⟨Z, hZ, i, -, h1⟩ := h.const _ h2 (lam κ fun s => if s ∈ A then ∅ else succ ∅)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; split_ifs <;> simp)
    have h3 : ∀ s, s ∈ Z → (if s ∈ A then ∅ else succ ∅) = i := fun s hs => by
      rw [← h1 s hs, app_lam (h.sub Z hZ s hs)]
    by_cases h4 : i = ∅
    · refine .inl (h.up Z hZ A (fun s hs => ?_) hA)
      by_contra h5
      have h6 := h3 s hs
      rw [ite_eq_right h5, h4] at h6
      exact succ_ne_empty _ h6
    · refine .inr (h.up Z hZ _ (fun s hs => mem_sdiff.2 ⟨h.sub Z hZ s hs, fun h5 => h4 ?_⟩)
        fun s hs => (mem_sdiff.1 hs).1)
      rw [← h3 s hs, ite_eq_left h5]
  · obtain ⟨s, hs, h1⟩ := h.cofinal _ h0 ξ hξ
    rw [mem_upair, or_self] at hs
    exact mem_irrefl _ (hs ▸ h1)

/-- **In the proof of Corollary 3.11**: below a Woodin cardinal the measurable cardinals are
cofinal. -/
theorem _root_.SetModel.IsWoodin.exists_isMeasurable [IsZFC V] {δ α : V} (hδ : IsWoodin δ)
    (hα : α ∈ δ) : ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ IsMeasurable κ := by
  obtain ⟨κ, hκ, h1, h2⟩ := hδ.hasStrongEmb.2 ∅ α hα
  obtain ⟨μ, N, j, h⟩ := h2 α hα
  exact ⟨κ, hκ, h1, isMeasurable_iff.2 ⟨_, isMeasOn_of_isModMeas h.isModMeas h.isInacc.1.isCard
    h.omega_mem⟩⟩

/-- **In the proof of Corollary 3.11**: a Woodin cardinal is a limit of completely Jónsson
cardinals. -/
theorem _root_.SetModel.IsWoodin.isLimJonsson [IsZFC V] {δ : V} (hδ : IsWoodin δ) :
    IsLimJonsson δ :=
  ⟨hδ.1.1.1, fun _ hβ =>
    let ⟨κ, hκ, h1, h2⟩ := hδ.exists_isMeasurable hβ
    ⟨κ, hκ, h1, (theorem2_4 h2).1⟩⟩

end Larson2012
