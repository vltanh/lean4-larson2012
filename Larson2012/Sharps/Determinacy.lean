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

/-- **Section 7, first paragraph** (`sec7:ad`, Woodin). The existence of infinitely many Woodin
cardinals below a measurable cardinal implies that the Axiom of Determinacy holds in `L(ℝ)`. -/
theorem sec7_ad {d κ : V} (hd : IsWoodinSeq d) (hκ : supSeq d ∈ κ) (h : IsMeasurable κ) :
    AD (classSub (InL (Rl V))) := by
  sorry

/-- **Section 8, last paragraph** (`sec8:derived`). If `λ` is a limit of Woodin cardinals, then the
`Col(ω, <λ)`-extension contains an inner model that satisfies determinacy: the model `L(ℝ*)`, for
the set `ℝ*` of the symmetric reals. -/
theorem sec8_derived {l : V} (hl : IsOrd l) (h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) (H : Generic (levyCol l)) :
    ∃ R : H.Ext, IsSymReals H R ∧ AD (classSub (InL R)) := by
  sorry

end Larson2012
