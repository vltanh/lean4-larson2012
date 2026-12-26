module

public import Larson2012.Wellfoundedness.CapturingEmbeddings

/-!
# Closure of the generic ultrapower (Section 3, 3.8 to 3.15)

`ClosedUnderSeq G γ` says that `Ult(V, G)` is closed under sequences of length `γ` in `V[G]`. For
the size-`χ` tower with an uncountable `χ`, the results are about the generic filters `G` with
`MeetsSize G`, which contain `[χ]^χ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ δ χ : V}

/-- **Lemma 3.8** (`lem:3.8`). Suppose that `κ` is strongly inaccessible, `γ < κ` is a cardinal, and
for every family `D_ξ` (`ξ < γ`) of predense subsets of `ℙ_{<κ}` there is a `ℶ`-fixed point `λ < κ`
such that each `D_ξ ∩ V_λ` is semi-proper. Then `Ult(V, G)` is closed under sequences of length `γ`,
for every generic filter `G ⊆ ℙ_{<κ}`. The paper leaves `λ < κ` implicit; its proof needs it,
because the set `c` that it defines from `λ` has to be a condition of `ℙ_{<κ}`. -/
theorem lemma3_8 (hκ : IsInacc κ) {γ : V} (hγ : IsCard γ) (hγκ : γ ∈ κ)
    (hD : ∀ D, (∀ ξ, ξ ∈ γ → Predense (tow none κ) (app D ξ)) →
      ∃ l, l ∈ κ ∧ IsBethFixed l ∧ ∀ ξ, ξ ∈ γ → IsSemiProper l (app D ξ ∩ Vs l))
    {h : Suits none κ} (G : Generic (towF none κ h)) : ClosedUnderSeq G γ := by
  sorry

/-- **Exercise 3.9** (`ex:3.9`). Lemma 3.8 for the tower `ℚ^χ_{<κ}` and a cardinal `γ ≤ χ`. The
hypothesis asks for `χ < λ`, because for `λ < χ` the definition of semi-proper sets for `ℚ^χ_{<λ}`
is empty: no elementary submodel of `V_{λ+1}` of size less than `λ` has size `χ`. -/
theorem exercise3_9 (hκ : IsInacc κ) (hχ : χ ∈ κ) {γ : V} (hγ : IsCard γ) (hγχ : γ ⊆ χ)
    (hD : ∀ D, (∀ ξ, ξ ∈ γ → Predense (tow (some χ) κ) (app D ξ)) →
      ∃ l, l ∈ κ ∧ χ ∈ l ∧ IsBethFixed l ∧
        ∀ ξ, ξ ∈ γ → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l))
    {h : Suits (some χ) κ} (G : Generic (towF (some χ) κ h)) (hG : MeetsSize G) :
    ClosedUnderSeq G γ := by
  sorry

/-- **Theorem 3.10** (`thm:3.10`). Suppose that `δ` is a Woodin cardinal, and let `D_ξ` (`ξ < δ`) be
predense subsets of `ℙ_{<δ}`. Then there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is
semi-proper for each `ξ < λ`. -/
theorem theorem3_10 (hδ : IsWoodin δ) {D : V}
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) := by
  have hδl : IsLim δ := hδ.1.1.1
  obtain ⟨l, h1, -, h2, h3⟩ := exists_isMeasurable_semiProper (o := none) (D := D) hδ
    (fun γ h => by cases h) (empty_mem_lim hδl)
  exact ⟨l, h1, h2, fun ξ hξ => h3 ξ hξ ⟨(hD ξ (hδl.1.trans hξ h1)).1, fun a ha _ =>
    (hD ξ (hδl.1.trans hξ h1)).2 a ha⟩⟩

/-- **Corollary 3.11** (`cor:3.11`). Suppose that `δ` is a Woodin cardinal, `G ⊆ ℙ_{<δ}` is a
generic filter and `j : V → M` is the corresponding elementary embedding. Then `j(δ) = δ`, `M` is
closed under sequences of length less than `δ`, and `V_δ^M = V_δ^{V[G]}`. Here `M` is the image of
the Mostowski collapse `π` of `Ult(V, G)`, which is wellfounded. -/
theorem corollary3_11 (hδ : IsWoodin δ) {h : Suits none δ} (G : Generic (towF none δ h)) :
    (∀ γ, γ ∈ δ → ClosedUnderSeq G γ) ∧ ∃ π, IsCollOf G π ∧ π ((uf G).j δ) = G.chkEmb δ ∧
      (∀ γ, γ ∈ δ → ∀ s : G.Ext, IsFn s (G.chkEmb γ) →
        (∀ y, y ∈ ran s → ∃ u, y = π u) → ∃ u, s = π u) ∧
      ∀ x, x ∈ Vs (G.chkEmb δ) ↔ ∃ u, u ∈ Vs ((uf G).j δ) ∧ x = π u := by
  sorry

/-- **Proof of Corollary 3.11** (`cor:3.11-inacc`). For a Woodin cardinal `δ` and a generic filter
`G ⊆ ℙ_{<δ}`, the ordinal `δ` is strongly inaccessible in `Ult(V, G)`: it is `j(δ)`. -/
theorem corollary3_11_inacc (hδ : IsWoodin δ) {h : Suits none δ} (G : Generic (towF none δ h)) :
    IsInacc ((uf G).j δ) ∧ IsOrdOf G ((uf G).j δ) δ := by
  sorry

/-- The set of the elements of `A` that are compatible with `b` in the tower `tow o δ`. -/
noncomputable def compatSet (o : Option V) (δ A b : V) : V :=
  sep A fun a => ∃ c, c ∈ tow o δ ∧ Pr c a ∧ Pr c b

/-- **Exercise 3.12** (`ex:3.12`), corrected: if `δ` is a Woodin cardinal, `γ < δ`, and `A_ξ`
(`ξ < γ`) are antichains in `ℙ_{<δ}`, then for densely many `b ∈ ℙ_{<δ}`, the set of the elements of
`A_ξ` compatible with `b` has size less than `δ`, for each `ξ < γ`. The paper has `δ` many
antichains, for which this is false (`exercise3_12_false`). -/
theorem exercise3_12 (hδ : IsWoodin δ) {γ A : V} (hγ : γ ∈ δ)
    (hA : ∀ ξ, ξ ∈ γ → IsAnti (tow none δ) (app A ξ)) :
    ∀ b₀, b₀ ∈ tow none δ → ∃ b, b ∈ tow none δ ∧ Pr b b₀ ∧
      ∀ ξ, ξ ∈ γ → SizeLt (compatSet none δ (app A ξ) b) δ := by
  sorry

/-- **Exercise 3.12** (`ex:3.12-false`) is false for `δ` many antichains: for a Woodin cardinal `δ`,
there are maximal antichains `A_ξ` (`ξ < δ`) in `ℙ_{<δ}` such that, for each condition `b`, some
`A_ξ` has `δ` many elements compatible with `b`. The antichain `A_ξ` decides the value of `j(ξ)`. -/
theorem exercise3_12_false (hδ : IsWoodin δ) :
    ∃ A, (∀ ξ, ξ ∈ δ → IsAnti (tow none δ) (app A ξ)) ∧
      ∀ b, b ∈ tow none δ → ∃ ξ, ξ ∈ δ ∧ ¬ SizeLt (compatSet none δ (app A ξ) b) δ := by
  sorry

/-- **Theorem 3.10** for the tower `ℚ^χ_{<δ}` and `δ` many predense sets `D_ξ` (`ξ < δ`), where
`χ < δ` is an infinite cardinal: there is a measurable cardinal `λ` with `χ < λ < δ` such that
`D_ξ ∩ V_λ` is semi-proper for each `ξ < λ`. -/
theorem theorem3_10_size (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ) {D : V}
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow (some χ) δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ χ ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ l → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l) := by
  have hδO : IsOrd δ := hδ.1.1.1.1
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_isMeasurable_semiProper (o := some χ) (D := D) hδ
    (fun γ h => Option.some.inj h ▸ ⟨hχ, hω, hχδ⟩) hχδ
  exact ⟨l, h1, h2, h3, fun ξ hξ => h4 ξ hξ ⟨(hD ξ (hδO.trans hξ h1)).1, fun a ha _ =>
    (hD ξ (hδO.trans hξ h1)).2 a ha⟩⟩

/-- **Exercise 3.13** (`ex:3.13`). Theorem 3.10 for the tower `ℚ^χ_{<δ}` and predense sets `D_ξ`
(`ξ < χ`), for an infinite cardinal `χ < δ`. -/
theorem exercise3_13 (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ) {D : V}
    (hD : ∀ ξ, ξ ∈ χ → Predense (tow (some χ) δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ χ ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ χ → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l) := by
  obtain ⟨D', -, h1⟩ := exists_fn (R := fun ξ y => (ξ ∈ χ → y = app D ξ) ∧
    (ξ ∉ χ → y = tow (some χ) δ)) δ fun ξ _ => by
      by_cases h : ξ ∈ χ
      · exact ⟨_, fun _ => rfl, fun h' => (h' h).elim⟩
      · exact ⟨_, fun h' => (h h').elim, fun _ => rfl⟩
  obtain ⟨l, h2, h3, h4, h5⟩ := theorem3_10_size hδ hχ hω hχδ (D := D') fun ξ hξ => by
    by_cases h : ξ ∈ χ
    · rw [(h1 ξ hξ).1 h]; exact hD ξ h
    · rw [(h1 ξ hξ).2 h]
      exact ⟨Subset.refl _, fun a ha => ⟨a, ha, a, ha, .refl a, .refl a⟩⟩
  have hδO : IsOrd δ := hδ.1.1.1.1
  refine ⟨l, h2, h3, h4, fun ξ hξ => ?_⟩
  rw [← (h1 ξ (hδO.trans hξ hχδ)).1 hξ]
  exact h5 ξ (h4.1.1.trans hξ h3)

/-- **Exercise 3.13** (`ex:3.13-closed`). It follows that the generic ultrapower by `ℚ^χ_{<δ}` is
closed under sequences of length `χ`, that `j(χ⁺) = δ`, and that `V_δ^M = V_δ^{V[G]}`. -/
theorem exercise3_13_closed (hδ : IsWoodin δ) (hχδ : χ ∈ δ) {h : Suits (some χ) δ}
    (G : Generic (towF (some χ) δ h)) (hG : MeetsSize G) :
    ClosedUnderSeq G χ ∧ ∃ π, IsCollOf G π ∧ π ((uf G).j (csucc χ)) = G.chkEmb δ ∧
      (∀ s : G.Ext, IsFn s (G.chkEmb χ) → (∀ y, y ∈ ran s → ∃ u, y = π u) → ∃ u, s = π u) ∧
      ∀ x, x ∈ Vs (G.chkEmb δ) ↔ ∃ u, u ∈ Vs ((uf G).j (csucc χ)) ∧ x = π u := by
  sorry

/-- **Exercise 3.13** (`ex:3.13-antichains`). Exercise 3.12 for the tower `ℚ^χ_{<δ}` and `χ` many
antichains. For an uncountable `χ`, the density is below the condition `[χ]^χ`. -/
theorem exercise3_13_antichains (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ)
    {A : V} (hA : ∀ ξ, ξ ∈ χ → IsAnti (tow (some χ) δ) (app A ξ)) :
    ∀ b₀, b₀ ∈ tow (some χ) δ → (χ = omega ∨ Pr b₀ (pkEq χ χ)) →
      ∃ b, b ∈ tow (some χ) δ ∧ Pr b b₀ ∧
        ∀ ξ, ξ ∈ χ → SizeLt (compatSet (some χ) δ (app A ξ) b) δ := by
  sorry

/-- **Definition 3.14** (`def:3.14`) in terms of measures: for `κ ≤ l`, the cardinal `κ` is
`l`-supercompact if and only if there is a `κ`-complete, fine and normal ultrafilter on the set of
the subsets of `l` of size less than `κ`. -/
theorem definition3_14_iff {l : V} (hκ : IsOrd κ) (hω : omega ∈ κ) (hl : IsOrd l) (hκl : κ ⊆ l) :
    IsSupercompactFor κ l ↔ ∃ U, IsNormalMeasure U κ l := by
  sorry

/-- **Exercise 3.15** (`ex:3.15`). If `κ` is `2^κ`-supercompact, then every predense subset of
`ℙ_{<κ}` is semi-proper. -/
theorem exercise3_15 (hω : omega ∈ κ) (hκ : IsCard κ)
    (hs : IsSupercompactFor κ (card (power κ))) {D : V}
    (hD : Predense (tow none κ) D) : IsSemiProper κ D := by
  sorry

/-- **Exercise 3.15** (`ex:3.15-size`) for the tower `ℚ^λ_{<κ}`, where `λ < κ` is an infinite
cardinal. -/
theorem exercise3_15_size {l : V} (hω : omega ∈ κ) (hκ : IsCard κ)
    (hs : IsSupercompactFor κ (card (power κ))) (hl : IsCard l) (hlω : omega ⊆ l) (hlκ : l ∈ κ)
    {D : V} (hD : PredenseIn (some l) κ D) : IsSemiProperFor (some l) κ D := by
  sorry

/-- **After Exercise 3.15** (`rem:3.15`). Exercise 3.15 holds for strongly compact cardinals as
well. -/
theorem remark3_15 (hκ : IsStronglyCompact κ) :
    (∀ D, Predense (tow none κ) D → IsSemiProper κ D) ∧
    ∀ l, IsCard l → omega ⊆ l → l ∈ κ → ∀ D, PredenseIn (some l) κ D →
      IsSemiProperFor (some l) κ D := by
  sorry

end Larson2012
