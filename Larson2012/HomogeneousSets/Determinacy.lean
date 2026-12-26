module

public import Larson2012.External.Martin.CoanalyticSets
public import Larson2012.External.Martin.HomogeneousGames
public import Larson2012.External.MartinSteel.Complements

/-!
# Homogeneously Suslin sets and determinacy (Section 8, 8.5 to 8.9)

The results 8.7 to 8.9 are cited in the paper. Their proofs are in `Larson2012.External.Martin` and
`Larson2012.External.MartinSteel`.

* `theorem8_7`, `theorem8_8`, `theorem8_9`: the theorems of Martin and of Martin and Steel.
* `isHomSuslin_of_isPiSucc`: `Π¹_{m+1}` sets are homogeneously Suslin if there are `m` Woodin
  cardinals below a measurable cardinal.
* `remark8_6_projective`, `remark8_6_limit`: the consequences that the paper states before Theorem
  8.7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ δ A : V}

/-- **Theorem 8.7** (`thm:8.7`, Martin). If `κ` is a measurable cardinal, then coanalytic sets are
`κ`-homogeneously Suslin. -/
theorem theorem8_7 (hκ : IsMeasurable κ) (hA : IsCoanalytic A) : IsHomSuslin κ A :=
  isHomSuslin_of_isCoanalytic hκ hA

/-- **Theorem 8.8** (`thm:8.8`, Martin). Homogeneously Suslin subsets of `ω^ω` are determined. -/
theorem theorem8_8 {ω₁ : V} (h1 : IsOmega1 ω₁) (hA : IsHomSuslin ω₁ A) : IsDet omega evs A :=
  hA.isDet h1 evs

/-- **Theorem 8.9** (`thm:8.9`, Martin and Steel). If `δ` is a Woodin cardinal and `A ⊆ ω^ω` is
`δ⁺`-weakly homogeneously Suslin, then `ω^ω ∖ A` is `<δ`-homogeneously Suslin. The paper prints
"weakly homogeneously Suslin", which is `ℵ_1`-weakly homogeneously Suslin. With this hypothesis the
theorem could be applied repeatedly with the same `δ`, because its conclusion gives its hypothesis
for the next projection. By Theorem 8.7 for a measurable cardinal below `δ`, all projective sets
would be homogeneously Suslin, so that one Woodin cardinal would give projective determinacy. This
fails in the minimal inner model with a Woodin cardinal, whose reals have a projective well-order.
-/
theorem theorem8_9 (hδ : IsWoodin δ) (hA : IsWHomSuslin (csucc δ) A) :
    IsHomSuslinLt δ (Rl V \ A) :=
  hA.isHomSuslinLt_compl hδ

theorem csucc_mem_of_isInacc (hκ : IsInacc κ) (hδ : δ ∈ κ) : csucc δ ∈ κ := by
  obtain ⟨γ, hγ, h1⟩ := hκ.2.2 δ hδ
  have h2 : csucc δ ∈ csucc γ :=
    mem_csucc.2 ⟨isOrd_csucc δ, (csucc_leC_iff.2 (not_power_leC δ)).trans h1⟩
  exact hκ.1.isCard.csucc_subset hγ _ h2

/-- For Woodin cardinals `d_0 < ⋯ < d_{m-1}` below a measurable cardinal `κ`, all `Π¹_{m+1}` sets
are `γ`-homogeneously Suslin for the cardinals `γ ≤ κ` below all `d_i`. The proof is by induction on
`m`, from Theorem 8.7 and Theorem 8.9. -/
theorem isHomSuslin_of_isPiSucc (hκ : IsMeasurable κ) :
    ∀ (m : ℕ) (d : Fin m → V) (A γ : V), (∀ i, IsWoodin (d i)) → (∀ i i', i < i' → d i ∈ d i') →
      (∀ i, d i ∈ κ) → IsPiSucc m A → IsCard γ → γ ⊆ κ → (∀ i, γ ∈ d i) → IsHomSuslin γ A
  | 0, _, _, _, _, _, _, hA, _, hγ, _ => (theorem8_7 hκ hA).mono hγ
  | m + 1, d, A, γ, hd, hi, hdκ, hA, hγ, _, hγd => by
    obtain ⟨B, hB, rfl⟩ := hA
    have h1 := isHomSuslin_of_isPiSucc hκ m (fun i => d i.succ) B (csucc (d 0)) (fun i => hd _)
      (fun i i' h => hi _ _ (Fin.succ_lt_succ_iff.2 h)) (fun i => hdκ _) hB (isCard_csucc _)
        (hκ.1.csucc_subset (hdκ 0)) fun i =>
          csucc_mem_of_isInacc (hd i.succ).1 (hi 0 i.succ (Fin.succ_pos i))
    exact theorem8_9 (hd 0) h1.exReal γ (hγd 0) hγ

/-- **Before Theorem 8.7** (`rem:8.6-projective`). If there are `m` Woodin cardinals below a
measurable cardinal, then all `Π¹_{m+1}` sets are determined. This follows from
`isHomSuslin_of_isPiSucc` and Theorem 8.8. -/
theorem remark8_6_projective {m : ℕ} {d : Fin m → V} (hd : ∀ i, IsWoodin (d i))
    (hi : ∀ i i', i < i' → d i ∈ d i') (hκ : IsMeasurable κ) (hdκ : ∀ i, d i ∈ κ)
    (hA : IsPiSucc m A) : IsDet omega evs A :=
  theorem8_8 (isOmega1_csucc (V := V)) (isHomSuslin_of_isPiSucc hκ m d A (csucc omega) hd hi hdκ hA
    (isCard_csucc _) (hκ.1.csucc_subset hκ.2.1) fun i => csucc_mem_of_isInacc (hd i).1 (hd i).1.2.1)

/-- **Before Theorem 8.7** (`rem:8.6-limit`). If `λ` is a limit of Woodin cardinals, then the
`<λ`-weakly homogeneously Suslin sets are exactly the `<λ`-homogeneously Suslin sets. For a cardinal
`γ < λ` and Woodin cardinals `γ < δ_1 < δ_2 < λ`, Theorem 8.9 is applied to `A` and `δ_2`, and to
`ω^ω ∖ A` and `δ_1`. -/
theorem remark8_6_limit {l : V} (hl : IsOrd l) (_h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) :
    IsWHomSuslinLt l A ↔ IsHomSuslinLt l A := by
  refine ⟨fun h γ hγ hγc => ?_, fun h γ hγ hγc => (h γ hγ hγc).isWHomSuslin⟩
  obtain ⟨δ₁, hγδ, h1, h1W⟩ := hW γ hγ
  obtain ⟨δ₂, h12, h2, h2W⟩ := hW δ₁ h1
  obtain ⟨δ₃, h23, h3, h3W⟩ := hW δ₂ h2
  have h4 := h _ (hl.trans (csucc_mem_of_isInacc h3W.1 h23) h3) (isCard_csucc δ₂)
  have h5 := theorem8_9 h2W h4 _ (csucc_mem_of_isInacc h2W.1 h12) (isCard_csucc δ₁)
  have h6 := theorem8_9 h1W h5.isWHomSuslin γ hγδ hγc
  rwa [sdiff_sdiff_Rl h4.1] at h6

end Larson2012
