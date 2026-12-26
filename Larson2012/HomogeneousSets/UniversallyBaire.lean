module

public import Larson2012.HomogeneousSets.Determinacy
public import Larson2012.HomogeneousSets.ComplementingTrees
public import Larson2012.HomogeneousSets.FlipSets
public import Larson2012.External.MartinSolovay.WeaklyHomogeneous
public import Larson2012.External.Woodin.WeaklyHomogeneous
public import Larson2012.Factoring.Factoring

/-!
# Universally Baire sets and weakly homogeneously Suslin sets (Section 8, 8.10 to 8.14)

The results 8.13 and 8.14 are cited in the paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {κ δ A : V}

/-- **Remark 8.12** (`rem:8.12`). For an infinite cardinal `κ`, and for `κ ≤ 1`, the definition of
`κ`-universally Baire does not change if "by partial orders of cardinality at most `κ`" is replaced
by "by `Col(ω, κ)`". For a partial order `ℙ` of size at most an infinite `κ`, McAloon's theorem
(Exercise 6.3) gives that each extension by `ℙ` is contained in an extension by `Col(ω, κ)`
(`extIn_colSeq`), and that two trees project to complements is absolute between them. For `κ ≤ 1`
none of these partial orders adds a set, and both conditions hold for every set of reals.

The paper has any cardinal `κ`. For a finite `κ ≥ 2` the statement is false
(`remark8_12_false_of_finite`). -/
theorem remark8_12 (hκ : IsCard κ) (hκ' : omega ⊆ κ ∨ κ ⊆ succ ∅) : IsUBIn κ A ↔
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧ A = proj S γ ∧
      ComplProj (colSeq κ) S T γ := by
  rcases hκ' with hω | h1
  · exact ⟨fun ⟨γ, S, T, hγ, hS, hT, hA, h⟩ =>
      ⟨γ, S, T, hγ, hS, hT, hA, h _ (FinSeq_leC_ord hκ.1 hω)⟩,
    fun ⟨γ, S, T, hγ, hS, hT, hA, h⟩ =>
      ⟨γ, S, T, hγ, hS, hT, hA, fun _ hP => h.of_extIn hγ hS hT (extIn_colSeq hκ.1 hP)⟩⟩
  · have h2 : κ ∈ (omega : V) := hκ.1.mem_of_subset_of_mem isOrd_omega h1
      (succ_mem_omega empty_mem_omega)
    have h3 : A ⊆ Rl V → IsUBIn κ A ∧ ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
        A = proj S γ ∧ ComplProj (colSeq κ) S T γ := fun hA => by
      obtain ⟨γ, S, T, hγ, hS, hT, hA', h⟩ := exists_trees_of_subset hA
      exact ⟨⟨γ, S, T, hγ, hS, hT, hA', fun ℙ hP => complProj_of_finite h2 hP hγ hS hT h⟩,
        γ, S, T, hγ, hS, hT, hA', complProj_colSeq_of_subset_one h1 hγ hS hT h⟩
    exact ⟨fun ⟨γ, S, _, _, _, _, hA, _⟩ => (h3 (hA ▸ fun _ hx => ((mem_sep).1 hx).1)).2,
      fun ⟨γ, S, _, _, _, _, hA, _⟩ => (h3 (hA ▸ fun _ hx => ((mem_sep).1 hx).1)).1⟩

/-- **Remark 8.12** (`rem:8.12`) is false for every finite cardinal `κ ≥ 2`. A partial order with at
most `κ` elements adds nothing, so that every set of reals is `κ`-universally Baire
(`complProj_of_finite`). But `Col(ω, κ)` is forcing equivalent to `Col(ω, ω)`, so that trees for
`Col(ω, κ)` give the property of Baire, and a set without it is `κ`-universally Baire and has no
such trees (`not_complProj_of_flip`). -/
theorem remark8_12_false_of_finite (hκ : κ ∈ (omega : V)) (h1 : succ ∅ ∈ κ) : ∃ A, IsUBIn κ A ∧
    ¬ ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧ A = proj S γ ∧
      ComplProj (colSeq κ) S T γ := by
  obtain ⟨A, hA, hflip⟩ := exists_flip_set (V := V)
  obtain ⟨γ, S, T, hγ, hS, hT, h2, h3⟩ := exists_trees_of_subset hA
  refine ⟨A, ⟨γ, S, T, hγ, hS, hT, h2, fun ℙ hP => complProj_of_finite hκ hP hγ hS hT h3⟩, ?_⟩
  rintro ⟨γ, S, T, hγ, hS, hT, rfl, hc⟩
  have h0 : ∅ ∈ κ := (isOrd_of_mem_omega hκ).trans (mem_succ.2 (.inr rfl)) h1
  have h01 : (∅ : V) ≠ succ ∅ := (succ_ne_empty ∅).symm
  have h4 : ForcEquiv (colSeq omega) (colSeq κ) := forcEquiv_of_countable
    (atomless_colSeq empty_mem_omega (succ_mem_omega empty_mem_omega) h01)
    (atomless_colSeq h0 h1 h01) (FinSeq_leC (.refl _))
    (FinSeq_leC (leC_of_subset (mem_omega_subset hκ)))
  exact not_complProj_of_flip hS hT hflip (hc.of_extIn hγ hS hT h4.extIn)

/-- **Theorem 8.13** (`thm:8.13`, Martin and Solovay). If `κ` is a cardinal and `A ⊆ ω^ω` is
`κ`-weakly homogeneously Suslin, then `A` is `<κ`-universally Baire. The paper cites this result.
For an infinite cardinal `l < κ`, the trees for `Col(ω, l)` are the trees of Martin and Solovay
(`IsWHomSuslin.isCompl`), and they work for all partial orders of size at most `l` by Remark 8.12.
A finite partial order adds nothing, and every set of reals has two trees that project to it and to
its complement in `V`. -/
theorem theorem8_13 (hκ : IsCard κ) (hA : IsWHomSuslin κ A) : IsUBLt κ A := fun l hl hlc => by
  rcases hlc.1.mem_or_subset isOrd_omega with h | h
  · obtain ⟨γ, S, T, hγ, hS, hT, h1, h2⟩ := exists_trees_of_subset hA.1
    exact ⟨γ, S, T, hγ, hS, hT, h1, fun ℙ hP => complProj_of_finite h hP hγ hS hT h2⟩
  · have hω : omega ∈ κ := isOrd_omega.mem_of_subset_of_mem hκ.1 h hl
    have hκl := hκ.isLim (hκ.1.1 _ hω)
    obtain ⟨S, T, γ, h1⟩ := hA.isCompl (ℙ := colSeq l) hκl hω
      (FinSeq_mem_Vs hκl hω (ord_mem_Vs hκl hl))
    exact (remark8_12 hlc (.inl h)).2
      ⟨γ, S, T, h1.isOrd, h1.tree₀, h1.tree₁, h1.proj₀.symm, h1.generic⟩

/-- **Theorem 8.14** (`thm:8.14`, Woodin). Suppose that `δ` is a Woodin cardinal and that `S` and
`T` are trees on `ω × γ`, for some ordinal `γ`, such that `S` and `T` project to complements in all
generic extensions by `ℚ_{<δ}`. Then `p[S]` is `<δ`-weakly homogeneously Suslin. The paper cites
this result. The trees give the property of Baire for the preimages of `p[S]` under the names of
reals for `ℚ_{<δ}`, and the capturing argument for a countable set of measures needs only these
names (`isWHomSuslinLt_of_complProj`). -/
theorem theorem8_14 (hδ : IsWoodin δ) {h : Suits (some omega) δ} {S T γ : V} (hγ : IsOrd γ)
    (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (hc : ComplProj (towF (some omega) δ h) S T γ) :
    IsWHomSuslinLt δ (proj S γ) :=
  isWHomSuslinLt_of_complProj hδ hγ hS hT hc

/-- **Before Theorem 8.13** (`rem:8.12-limit`). If `λ` is a limit of Woodin cardinals, then the
`<λ`-weakly homogeneously Suslin subsets of `ω^ω` are exactly the `<λ`-universally Baire sets. For
`α < λ` let `δ` be a Woodin cardinal with `α < δ < λ`. The partial order `ℚ_{<δ}` has size at most
`δ`, so that Theorem 8.14 applies to the trees for `δ`. The other direction is Theorem 8.13. -/
theorem remark8_12_limit {l : V} (_hl : IsOrd l) (_h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) :
    IsWHomSuslinLt l A ↔ IsUBLt l A := by
  refine ⟨fun h p hp hpc => ?_, fun h α hα hαc => ?_⟩
  · obtain ⟨δ, hpδ, hδl, hδ⟩ := hW p hp
    exact theorem8_13 hδ.1.1.isCard (h δ hδl hδ.1.1.isCard) p hpδ hpc
  · obtain ⟨δ, hαδ, hδl, hδ⟩ := hW α hα
    obtain ⟨γ, S, T, hγ, hS, hT, rfl, hc⟩ := h δ hδl hδ.1.1.isCard
    have hs : Suits (some omega) δ :=
      suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
    refine theorem8_14 hδ (h := hs) hγ hS hT (hc _ (LeC.trans (leC_of_subset fun a ha => ?_)
      hδ.1.Vs_leC)) α hαδ hαc
    exact (mem_tow.1 ha).1

end Larson2012
