module

public import Larson2012.Sharps.Absoluteness

/-!
# Determinacy in `L(ℝ)` and in the derived model (Section 7, first paragraph, and Section 8, last
paragraph)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

omit [Countable V] in
/-- The first uncountable cardinal is below every inaccessible cardinal. -/
theorem omega1_mem_of_isInacc {ω₁ δ : V} (h1 : IsOmega1 ω₁) (hδ : IsInacc δ) : ω₁ ∈ δ := by
  obtain ⟨α, hα, h2⟩ := hδ.2.2 omega hδ.2.1
  by_contra h
  have h3 : δ ⊆ ω₁ := (h1.1.not_mem_iff hδ.1.1.1).1 h
  exact not_power_leC (omega : V) (h2.trans ((h1.2 α).1 (h3 _ hα)).2)

omit [Countable V] in
/-- Sets of reals of `L(ℝ)` that are determined in `V` are determined in `L(ℝ)`, because strategies
are coded by reals. -/
theorem ad_inL_Rl (h : ∀ A, InL (Rl V) A → A ⊆ Rl V → IsDet omega evs A) :
    AD (classSub (InL (Rl V))) := fun A hA => by
  have hR : ∀ x, x ∈ Rl V → ∃ y, InL.emb (Rl V) y = x := fun x hx => ⟨⟨x, (inL_self _).mem hx⟩, rfl⟩
  refine ((InL.emb (Rl V)).isDet_iff hR).1 (h _ A.property ?_)
  have h1 := (InL.emb (Rl V)).subset_iff.2 hA
  rwa [(InL.emb (Rl V)).map_Rl_eq hR] at h1

/-- **Section 7, first paragraph** (`sec7:ad`, Woodin). The existence of infinitely many Woodin
cardinals below a measurable cardinal implies that the Axiom of Determinacy holds in `L(ℝ)`. The
sets of reals of `L(ℝ)` are homogeneously Suslin (`sec8_sets`), hence determined by Theorem 8.8. -/
theorem sec7_ad {d κ : V} (hd : IsWoodinSeq d) (hκ : supSeq d ∈ κ) (h : IsMeasurable κ) :
    AD (classSub (InL (Rl V))) := by
  obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
  have h2 : ω₁ ∈ supSeq d := by
    have h3 := hd.2.2 _ empty_mem_omega
    have h4 : app d (succ ∅) ∈ ran d := 
      mem_ran.2 ⟨_, hd.1.opair_app_mem (succ_mem_omega empty_mem_omega)⟩
    have h5 := omega1_mem_of_isInacc h1 (hd.2.1 _ (succ_mem_omega empty_mem_omega)).1
    exact mem_sUnion.2 ⟨_, h4, h5⟩
  exact ad_inL_Rl fun A hA hAR =>
    theorem8_8 h1 ((sec8_sets hd hκ (.inr h) hA hAR).2 ω₁ h2 h1.isCard)

/-- **Section 8, last paragraph** (`sec8:derived`). If `λ` is a limit of Woodin cardinals, then the
`Col(ω, <λ)`-extension contains an inner model that satisfies determinacy: the model `L(ℝ*)`, for
the set `ℝ*` of the symmetric reals. -/
theorem sec8_derived {l : V} (hl : IsOrd l) (h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) (H : Generic (levyCol l)) :
    ∃ R : H.Ext, IsSymReals H R ∧ AD (classSub (InL R)) := by
  sorry

end Larson2012
