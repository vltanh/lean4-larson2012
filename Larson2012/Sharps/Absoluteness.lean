module

public import Larson2012.Sharps.TheoryOfReals
public import Larson2012.Sharps.WoodinSequences
public import Larson2012.HomogeneousSets.TreeProduction

/-!
# Generic absoluteness of `ℝ^#` (Section 7, and the last paragraphs of Section 8)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- **Section 7** (`sec7:woodin-limit`). If `δ` is a Woodin limit of Woodin cardinals and `V[H]` is
a generic extension by a partial order of cardinality less than `δ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`.
-/
theorem sec7_woodinLimit {δ : V} (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ)
    (H : Generic ℙ) : ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧
      ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  sorry

section Limit

variable {d α : V}

/-- The condition of Section 7: the countable elements of the set of Exercise 5.3. -/
noncomputable def ctblGenSeq (d : V) : V :=
  selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega

/-- **Section 7** (`sec7:condition`). Let `λ` be the limit of an increasing sequence of Woodin
cardinals `⟨δ_i : i < ω⟩`, and let `α > λ` be a limit ordinal. The set `a` of the countable
`X ≺ V_{λ+1}` that are generic for all `ℚ_{<δ_i}` is a condition of `ℙ_{<α}`, and it forces that
`G ∩ ℚ_{<δ_i}` is `V`-generic for each `i < ω`. -/
theorem sec7_condition (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) {h : Suits none α} :
    ctblGenSeq d ∈ tow none α ∧ ∀ G : Generic (towF none α h), ctblGenSeq d ∈ G →
      ∀ i, i ∈ (omega : V) → IsGen (tow (some omega) (app d i))
        (towerRel (tow (some omega) (app d i))) {b | b ∈ G ∧ b ∈ tow (some omega) (app d i)} := by
  sorry

/-- `N` is the limit model of Section 7 for the generic filter `G`: the direct limit of the generic
ultrapowers `M_i` that are induced by the filters `G_i = G ∩ ℚ_{<δ_i}`, under the factor embeddings
of Remark 5.4. The map `k i` is the embedding of `M_i` in `N`, and `jN` the embedding of `V`. -/
structure IsLimModel {h : Suits none α} (G : Generic (towF none α h))
    (h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i))
    (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi)))
    (N : Type u) [L.Structure N] (jN : V ↪ₑ[L] N) (k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N) :
    Prop where
  trace : ∀ i hi b, b ∈ G' i hi ↔ b ∈ G ∧ b ∈ tow (some omega) (app d i)
  comm : ∀ i hi x, k i hi ((uf (G' i hi)).j x) = jN x
  factor : ∀ i l hi hl f b, i ⊆ l → b ∈ G' i hi → IsFn f b →
    k l hl (cl (G' l hl) f) = k i hi (cl (G' i hi) f)
  surj : ∀ u, ∃ i hi v, u = k i hi v

/-- **Section 7** (`sec7:limit`). The generic filter `G` gives a sequence of embeddings `j_i : V →
M_i`, each induced by `G ∩ ℚ_{<δ_i}`, with factor embeddings and a limit model `N`, and `N` embeds
in the generic ultrapower of `V` by `G`. -/
theorem sec7_limit (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) {h : Suits none α}
    (G : Generic (towF none α h)) (hG : ctblGenSeq d ∈ G) :
    ∃ (h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i))
      (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi)))
      (N : Type u) (_ : L.Structure N) (jN : V ↪ₑ[L] N)
      (k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N), IsLimModel G h' G' N jN k ∧
      ∃ m : N ↪ₑ[L] (uf G).Ult, ∀ i hi f b, b ∈ G' i hi → IsFn f b →
        m (k i hi (cl (G' i hi) f)) = cl G f := by
  sorry

/-- The element `r'` of `N` is the real `r` of an extension `W` of `V`: they are functions from `ω`
to `ω` with the same values. The maps `i : V → W` and `j : V → N` give the natural numbers of `W`
and of `N`. -/
def SameReal {W N : Type u} [L.Structure W] [IsZF W] [L.Structure N] [IsZF N] (i : V → W)
    (j : V → N) (r : W) (r' : N) : Prop :=
  r ∈ Rl W ∧ r' ∈ Rl N ∧ ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) →
    (app r (i k) = i m ↔ app r' (j k) = j m)

/-- **Section 7** (`sec7:symmetric`). One can force over `V[G]` to find a `V`-generic filter
`H ⊆ Col(ω, <λ)` such that the reals of `N` are the reals of the models `V[H ∩ Col(ω, <γ)]` for
`γ < λ`. The paper prints `Col(ω, λ)`. -/
theorem sec7_symmetric (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) {h : Suits none α}
    (G : Generic (towF none α h)) (hG : ctblGenSeq d ∈ G)
    {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) : ∃ ℚ : ForcingNotion G.Ext, ∀ K : Generic ℚ,
      ∃ (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) (R : H.Ext),
        (∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧ IsSymReals H R ∧
        (∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') ∧
        ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r' := by
  sorry

/-- **Section 7** (`sec7:sharp`). If `α` is a Woodin cardinal or a completely Jónsson cardinal, so
that `N` is wellfounded enough, and `V[H]` is a generic extension by a partial order of cardinality
less than `λ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`. -/
theorem sec7_sharp (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) (h : IsWoodin α ∨ IsComplJonsson α)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P (supSeq d)) (H : Generic ℙ) :
    ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧ ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  sorry

end Limit

/-- **Remark 6.4** (`rem:6.4-reals`), last sentences, for `L(ℝ)`. If `δ` is a limit of Woodin
cardinals and there is a measurable cardinal above `δ`, then no forcing of cardinality less than `δ`
can change the theory of `L(ℝ)`: the first `ω` Woodin cardinals above the cardinality of the forcing
have a supremum `λ ≤ δ`, and `sec7_sharp` applies to them. The paper claims this for the Chang
model, without a proof. -/
theorem remark6_4_reals {δ κ : V} (hδ : IsOrd δ)
    (hW : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) (hκ : δ ∈ κ) (hm : IsMeasurable κ)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ) (H : Generic ℙ) :
    classSub (InL (Rl V)) ≅[L] classSub (InL (Rl H.Ext)) := by
  obtain ⟨β, hβ, h1⟩ := hP
  obtain ⟨d, h2, h3, h4⟩ := exists_woodinSeq hδ hW hβ
  have h5 : β ∈ supSeq d := (mem_supSeq_iff h2).2 ⟨∅, empty_mem_omega, h3⟩
  have h6 : supSeq d ∈ κ := (isOrd_supSeq h2).mem_of_subset_of_mem hm.1.1 h4 hκ
  obtain ⟨B, h7, B', h8, h9⟩ := sec7_sharp h2 h6 (.inr (theorem2_4 hm).1) ⟨β, h5, h1⟩ H
  exact elementarilyEquivalent_of_isSharp h7 h8 H.chkEmb h9

/-! ### Consequences for the sets of reals of `L(ℝ)` -/

/-- **Section 8, last paragraphs** (`sec8:sharp-ub`). Suppose that `⟨δ_i : i < ω⟩` is an increasing
sequence of Woodin cardinals with the supremum `λ`, and that there is a Woodin cardinal or a
measurable cardinal above `λ`. Then `ℝ^#`, coded as a set of reals, is `<λ`-universally Baire. The
paper prints "`<δ`-universally Baire" for this conclusion, where `δ` is the first of the
cardinals. -/
theorem sec8_sharp_ub {d α B u : V} (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsMeasurable α) (hB : IsSharp (Rl V) B) (hu : IsEnumHF u) :
    IsUBLt (supSeq d) (codeSet u B) := by
  sorry

/-- **Section 8, last paragraphs** (`sec8:sets`). Under the hypotheses of `sec8_sharp_ub`, every set
of reals in `L(ℝ)` is `<λ`-universally Baire, and thus `<λ`-homogeneously Suslin. -/
theorem sec8_sets {d α A : V} (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsMeasurable α) (hA : InL (Rl V) A) (hAR : A ⊆ Rl V) :
    IsUBLt (supSeq d) A ∧ IsHomSuslinLt (supSeq d) A := by
  sorry

end Larson2012
