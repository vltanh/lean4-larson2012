module

public import Larson2012.Basic.Forcing.Existence
public import Larson2012.ChangModel.ForcedComparison
public import Larson2012.ChangModel.McAloon
public import Larson2012.ChangModel.SmallForcing
public import Larson2012.ChangModel.SymmetricReals
public import Larson2012.External.Solovay.Baire
public import Larson2012.External.Solovay.Definition
public import Larson2012.External.Solovay.Measure
public import Larson2012.External.Solovay.PerfectSet
public import Larson2012.ForcingApplications.IterationExtensions
public import Larson2012.Sharps.SmallForcingWoodin

/-!
# Absoluteness for the Chang model (Section 6)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The Chang model (Section 6, first paragraph, `sec6:zf`) is a model of ZF. -/
instance chang_isZF : IsZF (Chang V) := isZF_chang

/-- The Chang model (Section 6, first paragraph, `sec6:closure`) is the constructible closure of the
class of the countable sequences of ordinals: it is transitive, contains all ordinals and all
countable sequences of ordinals, and it is contained in every transitive class model of ZF with
these properties. -/
theorem chang_least :
    (∀ x y : V, InChang x → y ∈ x → InChang y) ∧ (∀ β : V, IsOrd β → InChang β) ∧
    (∀ β s : V, IsOrd β → IsFunc s omega β → InChang s) ∧
    ∀ M : V → Prop, (∀ x y, M x → y ∈ x → M y) → (∀ β, IsOrd β → M β) →
      (∀ β s, IsOrd β → IsFunc s omega β → M s) → IsZF (classSub M) → ∀ x, InChang x → M x :=
  ⟨fun _ _ hx hy => hx.mem hy, fun _ => .ord, fun _ _ => .seq,
    fun _ hM hO hs _ _ hx => hx.of_class hM hO hs⟩

/-- The Chang model (Section 6, first paragraph, `sec6:dc`) is a model of DC. -/
theorem chang_dc : DC (Chang V) := dc_chang

/-- **Theorem 6.1** (`thm:6.1`, Solovay). If `κ` is a strongly inaccessible cardinal, then after
forcing with `Col(ω, <κ)` every set of reals in the Chang model is Lebesgue measurable and has the
perfect set property and the property of Baire. Lebesgue measurability is stated for the subsets of
the Cantor space `2^ω`. The binary expansion maps `2^ω` onto `[0, 1]`, it preserves the measure, and
it is injective outside a countable set. It is definable without parameters, so that the preimage of
a set of reals of the Chang model is a set of the Chang model. Hence the sets of reals in `[0, 1]`
are measurable too. -/
theorem theorem6_1 {κ : V} (hκ : IsInacc κ) (G : Generic (levyCol κ)) :
    (∀ A : G.Ext, InChang A → A ⊆ cantor G.Ext → LebMeas A) ∧
    ∀ A : G.Ext, InChang A → A ⊆ Rl G.Ext → HasPSP A ∧ HasBP (Rl G.Ext) (openR G.Ext) A := by
  refine ⟨fun A hA hA' => ?_, fun A hA hA' => ⟨?_, ?_⟩⟩ <;> by_contra h
  · obtain ⟨W, _, _, _, κ', hκ', G', B, h1, h2, h3⟩ := exists_countable_ext hκ G (n := 1)
      (Q := fun M c => InChang (c 0) ∧ c 0 ⊆ cantor M ∧ ¬ LebMeas (c 0)) (by prove_up) (fun _ => A)
      ⟨hA, hA', h⟩
    exact h3 ((G'.collapseLike hκ').lebMeas h1 h2)
  · obtain ⟨W, _, _, _, κ', hκ', G', B, h1, h2, h3⟩ := exists_countable_ext hκ G (n := 1)
      (Q := fun M c => InChang (c 0) ∧ c 0 ⊆ Rl M ∧ ¬ HasPSP (c 0)) (by prove_up) (fun _ => A)
      ⟨hA, hA', h⟩
    exact h3 ((G'.collapseLike hκ').hasPSP h1 h2)
  · obtain ⟨W, _, _, _, κ', hκ', G', B, h1, h3⟩ := exists_countable_ext hκ G (n := 1)
      (Q := fun M c => InChang (c 0) ∧ ¬ HasBP (Rl M) (openR M) (c 0)) (by prove_up) (fun _ => A)
      ⟨hA, h⟩
    exact h3 ((G'.collapseLike hκ').hasBP h1)

/-- The Chang model is not necessarily a model of the Axiom of Choice (Section 6, first paragraph,
`sec6:choice`): it is not one after forcing with `Col(ω, <κ)`, for a strongly inaccessible `κ`. The
paper attributes the failure of choice to Kunen. -/
theorem chang_not_choice {κ : V} (hκ : IsInacc κ) (G : Generic (levyCol κ)) :
    ¬ IsZFC (Chang G.Ext) := by
  intro h
  obtain ⟨W, _, _, _, κ', hκ', G', a, h1⟩ := exists_countable_ext hκ G
    (Q := fun M c => relP (InChang (V := M)) (fun M' (_ : Fin 0 → M') => IsZFC M') c) (by prove_up)
    ![] ((SetModel.relP_iff ![] fun i => i.elim0).2 h)
  exact (G'.collapseLike hκ').not_isZFC_chang
    ((SetModel.relP_iff ![] fun i => i.elim0).1 h1)

variable [Countable V]

/-- `δ` is a Woodin limit of Woodin cardinals. -/
def IsWoodinLim (δ : V) : Prop :=
  IsWoodin δ ∧ ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β

omit [Countable V] in
/-- **Theorem 6.2**, first claim of the proof (`thm:6.2-ult`). Let `δ` be a Woodin cardinal, let
`G ⊆ ℚ_{<δ}` be a generic filter, and let `M` be the transitive collapse of the generic ultrapower.
Then `M` and `V[G]` have the same Chang model. -/
theorem theorem6_2_ult {δ : V} (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) : ∃ π, IsCollOf G π ∧
      ∀ x : G.Ext, InChang x ↔ ∃ u : (uf G).Ult, InChang u ∧ x = π u := by
  obtain ⟨π, hπ, -, h1⟩ := exists_sameSeq_tower hδ G
  refine ⟨π, hπ, fun x => ⟨fun hx => ?_, fun ⟨u, hu, hx⟩ => ?_⟩⟩
  · obtain ⟨u, hu, h2⟩ := h1.symm.exists_inChang hx; exact ⟨u, hu, h2.symm⟩
  · obtain ⟨y, hy, h2⟩ := h1.exists_inChang hu; exact (h2.trans hx.symm) ▸ hy

/-- **Theorem 6.2**, second claim of the proof (`thm:6.2-ext`). Let `δ` be a Woodin limit of Woodin
cardinals, and let `G ⊆ ℚ_{<δ}` be a generic filter. Let `P = collapseFilters G.chkEmb _` be the
partial order of the pairs `(α, h)`, where `α < δ` and `h ∈ V[G]` is a `V`-generic filter for
`Col(ω, <α)`, ordered by extension of the filters. Let `K` be any `V[G]`-generic filter on `P`. Then
the union `H` of the filters of the conditions in `K` is `V`-generic for `Col(ω, <δ)`, and `V[G]`
and `V[H]` have the same `ω`-sequences of ordinals and the same Chang model.

Every countable sequence of ordinals of `V[G]` belongs to `V[G ∩ ℚ_{<β}]` for some `β < δ`, by
Lemma 5.1 in the form of Remark 5.2 for the countable tower. Let `h ∈ V[G ∩ ℚ_{<β}]` be a
condition. The model `V[G ∩ ℚ_{<β}]` is a generic extension of `V[h]` by a partial order `τ`. This
is what Remark 4.1 gives for a fixed filter `h`, and the proof takes it from
`Generic.exists_quotient`. For the filters that extend `h` and absorb `τ`, the paper takes a name
`σ` such that `τ ∗ σ` is forcing equivalent to a collapse `Col(ω, <[α, γ))`. The proof uses the
projection of the collapse on `τ` along one coordinate, whose quotient is such a `σ`: the filter is
built from the conditions that `h` and the generic filter on `τ` allow (`Generic.exists_absorb`). -/
theorem theorem6_2_ext {δ : V} (hδ : IsWoodinLim δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) (K : Generic (collapseFilters G.chkEmb hδ.1.1.1.1)) :
    ∃ (H : Generic (levyCol δ)) (i : EndEmb H.Ext K.Ext),
      (∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ G.chkEmb q ∈ psnd z) ∧
      (∀ x, i (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧ SameSeq i K.chkEmb ∧
      ∀ z : K.Ext, (∃ x : G.Ext, InChang x ∧ z = K.chkEmb x) ↔
        ∃ y : H.Ext, InChang y ∧ z = i y := by
  obtain ⟨H, i, h1, h2, h3⟩ := (collapseLike_tower hδ.1 hδ.2 G).exists_sameSeq_union K
  refine ⟨H, i, h1, h2, h3, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h4⟩ := h3.symm.exists_inChang hx; exact ⟨y, hy, h4.symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h4⟩ := h3.exists_inChang hy; exact ⟨x, hx, h4.symm⟩

/-- **Theorem 6.2** (`thm:6.2`). Suppose that `δ` is a Woodin limit of Woodin cardinals. Then in a
forcing extension `V[K]` there is an elementary embedding `e` from the Chang model of `V` to the
Chang model of a forcing extension `V[H]` of `V` by `Col(ω, <δ)`. The extension `V[H]` is a
submodel of `V[K]` over `V`, given by `i`, and the restriction of `e` to each set of `V` belongs to
`V[K]`. The embedding is the generic embedding `j : V → M` of the tower `ℚ_{<δ}`, restricted to the
Chang model, where the Chang models of `M`, `V[G]` and `V[H]` are the same by the two claims. The
forcing notion is the iteration of `ℚ_{<δ}` and the partial order `P` of the second claim. -/
theorem theorem6_2 {δ : V} (hδ : IsWoodinLim δ) :
    ∃ ℙ : ForcingNotion V, ∀ K : Generic ℙ, ∃ (H : Generic (levyCol δ)) (i : EndEmb H.Ext K.Ext)
      (e : Chang V ↪ₑ[L] Chang H.Ext), (∀ x, i (H.chkEmb x) = K.chkEmb x) ∧
      ∀ x : V, ∃ f : K.Ext, ∀ z, z ∈ f ↔
        ∃ y : Chang V, y.val ∈ x ∧ z = opair (K.chkEmb y.val) (i (e y).val) := by
  have hs : Suits (some omega) δ :=
    suits_some_of_isInacc hδ.1.1 isCard_omega (Subset.refl _) hδ.1.1.2.1
  have hO : ∀ {ℙ : ForcingNotion V} (H : Generic ℙ) (a : H.Ext), IsOrd a → ∃ b, a = H.chkEmb b :=
    fun H a ha => let ⟨b, hb⟩ := H.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩
  have hc₁ := fun G : Generic (towF (some omega) δ hs) => (collapseLike_tower hδ.1 hδ.2 G).caught
  have hc₂ := fun K : Generic (levyCol δ) => K.caught_levyCol hδ.1.1
  -- the iteration of the tower and the partial order `P`
  obtain ⟨A, R, hAR⟩ := exists_names_collapseFilters (towF (some omega) δ hs) δ
  have hP : ∀ G : Generic (towF (some omega) δ hs), IsPoset (G.val A) (G.val R) := fun G => by
    rw [(hAR G).1, (hAR G).2]; exact (collapseFilters G.chkEmb hδ.1.1.1.1).isPoset
  refine ⟨iterF _ A R hP, fun K => ?_⟩
  -- each extension contains `V[G]` and `V[H]` with the same countable sequences of ordinals
  have h3 := iterF_forall up_sameSeqFilters hP (seqParams (towF (some omega) δ hs) (levyCol δ) δ)
    (fun G H' => by
      have key : ∀ ℍ : ForcingNotion G.Ext, ℍ = collapseFilters G.chkEmb hδ.1.1.1.1 →
          ∀ K : Generic ℍ, SameSeqFilters ⟨K.Ext⟩ fun i => K.chkEmb (G.chkEmb
            (seqParams (towF (some omega) δ hs) (levyCol δ) δ i)) := fun ℍ hℍ K => by
        subst hℍ
        obtain ⟨H, i, -, h1, h2, -⟩ := theorem6_2_ext hδ G K
        refine (exists_sameSeq_iff hδ.1.1 hc₁ hc₂ (K.chkEmb.comp G.chkEmb) fun a ha => ?_).2
          ⟨G, H, K.chkEmb, i, fun _ => rfl, h1, h2.symm⟩
        obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd ha
        obtain ⟨c, rfl⟩ := hO G b (K.chkEmb.isOrd_iff.1 ha)
        exact ⟨c, rfl⟩
      exact key _ (eq_collapseFilters hδ.1.1.1.1 (hAR G).1 (hAR G).2) H') K
  obtain ⟨G, H, E₁, E₂, h4, h5, h6⟩ := (exists_sameSeq_iff hδ.1.1 hc₁ hc₂ K.chkEmb (hO K)).1 h3
  obtain ⟨π, hπ, h7⟩ := theorem6_2_ult hδ.1 G
  have h8 : SameSeq hπ.emb (EndEmb.id G.Ext) := .of_inChang (fun a ha => hπ.exists_ord ha)
    (fun a _ => ⟨a, rfl⟩) fun z => ⟨fun h => ⟨z, (h7 z).2 h, rfl⟩, fun ⟨y, hy, h⟩ => by
      rw [show z = y from h]; exact (h7 y).1 hy⟩
  obtain ⟨f₁, hf₁⟩ := h8.exists_equiv
  obtain ⟨f₂, hf₂⟩ := h6.exists_equiv
  refine ⟨H, E₂, f₂.toElementaryEmbedding.comp (f₁.toElementaryEmbedding.comp (changJ G)), h5,
    fun x => ?_⟩
  have h9 : ∀ y : Chang V, E₂ (f₂ (f₁ (changJ G y))).val = E₁ (π ((uf G).j y.val)) := fun y =>
    (hf₂ _).trans (congrArg E₁ (hf₁ (changJ G y)))
  obtain ⟨f, hf⟩ := hπ.exists_graph (sep x fun y => InChang y)
  refine ⟨E₁ f, fun z => ?_⟩
  rw [E₁.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hf w).1 hw
    obtain ⟨hy, hyC⟩ := (mem_sep).1 hy
    refine ⟨⟨y, hyC⟩, hy, ?_⟩
    rw [E₁.map_opair, h4]; exact congrArg _ (h9 ⟨y, hyC⟩).symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, (hf _).2 ⟨y.1, (mem_sep).2 ⟨hy, y.2⟩, rfl⟩, ?_⟩
    rw [E₁.map_opair, h4]; exact congrArg _ (h9 y)

/-- **Exercise 6.3** (`ex:6.3`, McAloon). If `ℙ` is an atomless partial order such that forcing with
`ℙ` makes `ℙ` countable, then `ℙ` is forcing equivalent to `Col(ω, ℙ)`. The paper does not say that
`ℙ` is atomless, and without this the statement is false (`exercise6_3_false_of_atoms`).

Departure from the paper: the tree consists of regular open sets, not of conditions, because the
last step of the hint, `π(a) ≤ p`, needs a separative partial order. For example, let `ℙ` be the set
of the pairs `(s, i)` of a finite sequence `s` of zeros and ones and `i < 2`, with `(s, i) ≤ (t, j)`
if `t ⊆ s` and `j ≤ i`. The conditions `(s, 0)` and `(s, 1)` belong to the same generic filters, so
that all antichains of the hint can consist of conditions `(s, 0)`, and none of these is below
`(∅, 1)`. The hint also does not say why there are antichains of size `|ℙ|` below each condition:
for an uncountable regular size they exist because `ℙ` makes it countable, and for a singular size
they are unions of antichains of smaller sizes along the cofinality. -/
theorem exercise6_3 {ℙ : ForcingNotion V} (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) : ForcEquiv ℙ (colSeq ℙ.P) :=
  mcAloon ha hc

/-- **Exercise 6.3** (`ex:6.3`) as printed is false: for a partial order `ℙ` that consists of two
incompatible conditions, `Col(ω, ℙ)` adds a real, and `ℙ` adds nothing. -/
theorem exercise6_3_false_of_atoms : ∃ ℙ : ForcingNotion V,
    (∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) ∧ ¬ ForcEquiv ℙ (colSeq ℙ.P) :=
  mcAloon_false_of_atoms

/-- **Remark 6.4** (`rem:6.4-absorption`). For every cardinal `κ` and every partial order `ℙ` of
cardinality less than `κ`, the product `ℙ × Col(ω, <κ)` is forcing equivalent to `Col(ω, <κ)`. -/
theorem remark6_4_absorption {κ : V} (hκ : IsCard κ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P κ) :
    ForcEquiv (prodF ℙ (levyCol κ)) (levyCol κ) :=
  prod_levyCol_forcEquiv hκ hP

/-- **Remark 6.4** (`rem:6.4`). If `δ` is a Woodin limit of Woodin cardinals, then no forcing of
cardinality less than `δ` can change the theory of the Chang model. The cardinal `δ` remains a
Woodin limit of Woodin cardinals in `V[H]`. By Theorem 6.2, applied in `V` and in `V[H]`, the Chang
models of `V` and `V[H]` have the theories of those of their extensions by `Col(ω, <δ)`, and an
extension of `V[H]` by `Col(ω, <δ)` is one of `V` by the absorption of `ℙ`.

The paper adds, without proof, that a weaker hypothesis suffices: `δ` is a limit of Woodin cardinals
with a measurable cardinal above it. That claim is not stated here. -/
theorem remark6_4 {δ : V} (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ)
    (H : Generic ℙ) : Chang V ≅[L] Chang H.Ext := by
  have key : ∀ {W : Type u} [L.Structure W] [IsZFC W] [Countable W] {δ : W}, IsWoodinLim δ →
      ∃ K : Generic (levyCol δ), Chang W ≅[L] Chang K.Ext := fun h => by
    obtain ⟨ℙ, hℙ⟩ := theorem6_2 h
    obtain ⟨H⟩ := ℙ.nonempty_generic
    obtain ⟨K, -, e, -⟩ := hℙ H
    exact ⟨K, e.elementarilyEquivalent⟩
  -- a forcing notion of `V_δ` with the same extensions
  obtain ⟨ℚ, hPQ, hQ, hR⟩ := exists_small_copy hδ.1.1.1.1 hP
  obtain ⟨H', E, -, hE⟩ := hPQ.exists_ext H
  have h1 : IsWoodinLim (H'.chkEmb δ) := ⟨isWoodin_chk H' hδ.1 hQ hR,
    (IsLimWoodin.chk ⟨hδ.1.1.1.1, hδ.2⟩ H' hQ hR).woodin⟩
  obtain ⟨K, hK⟩ := key hδ
  obtain ⟨K', hK'⟩ := key h1
  obtain ⟨K₁, hK₁⟩ := exists_levyCol_of_forcEquiv
    (remark6_4_absorption hδ.1.1.1.isCard (hδ.1.1.sizeLt_of_mem hQ)) H' K'
  exact hK.trans ((chang_equiv_levyCol hδ.1.1 K K₁).trans
    (hK₁.trans (hK'.symm.trans (chang_equiv_of_surjective E hE).symm)))

omit [Countable V] in
/-- **Exercise 6.5** (`ex:6.5`). Suppose that `⟨δ_α : α ≤ ω⟩` is an increasing sequence of Woodin
cardinals, and let `λ` be the supremum of the `δ_i`, `i < ω`. Then the `L(ℝ)` of `V` is elementarily
equivalent to `L(ℝ*)`, where `ℝ*` is the set of the symmetric reals of a generic filter for
`Col(ω, <λ)`. This holds for every generic filter, because the argument gives a filter that contains
a given condition. The hypothesis `hdδ` says that `δ_i < δ_ω` for all `i < ω`, because `δ_ω` is
regular and uncountable.

The proof is that of the hint of the paper, first for a countable `V`. The condition of the hint is
that of `exercise5_3_countable`, for countable sets `X` and the towers `ℚ_{<δ_i}`, `i < ω`, because
Exercise 5.3 is false as printed (`exercise5_3_false`). Let `G` be a generic filter on `ℚ_{<δ_ω}`
that contains it. The direct limit `N` of the ultrapowers by the `G ∩ ℚ_{<δ_i}` embeds in
`Ult(V, G)`, so that it is wellfounded, and the reals of `N` are the symmetric reals of a filter `H`
on `Col(ω, <λ)`. In the proof of Theorem 6.2 the filter `H` is added by the partial order `P`. Here
`H` is built in `V[G]`, along the chain of the `G ∩ ℚ_{<δ_i}`. This is possible because `λ` has
cofinality `ω` and the dense sets of `V` for `Col(ω, <λ)` are countably many in `V[G]`, where `δ_ω`
is `ω₁`. For an arbitrary `V`, a counterexample is forced by a condition of `Col(ω, <λ)`, and it
transfers to a countable elementary submodel (`relP_inL_symReals`). -/
theorem exercise6_5 {d δ : V} (hd : IsWoodinSeq d) (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ)
    (H : Generic (levyCol (supSeq d))) : ∃ R : H.Ext, IsSymReals H R ∧
      (classSub (InL (Rl V)) ≅[L] classSub (InL R)) :=
  ⟨symReals H, isSymReals_symReals hd.isLim_supSeq.1.1 H,
    inL_elementarilyEquivalent_symReals hd hδ hdδ H⟩

end Larson2012
