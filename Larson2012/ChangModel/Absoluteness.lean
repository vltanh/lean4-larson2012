module

public import Larson2012.ChangModel.ForcedComparison
public import Larson2012.External.Solovay.Definition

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
the Cantor space `2^ω`. -/
theorem theorem6_1 {κ : V} (hκ : IsInacc κ) (G : Generic (levyCol κ)) :
    (∀ A : G.Ext, InChang A → A ⊆ cantor G.Ext → LebMeas A) ∧
    ∀ A : G.Ext, InChang A → A ⊆ Rl G.Ext → HasPSP A ∧ HasBP (Rl G.Ext) (openR G.Ext) A := by
  sorry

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
/-- **Theorem 6.2**, first claim of the proof (`thm:6.2-ult`). Let `δ` be a Woodin cardinal, let `G ⊆
ℚ_{<δ}` be a generic filter, and let `M` be the transitive collapse of the generic ultrapower. Then
`M` and `V[G]` have the same Chang model. -/
theorem theorem6_2_ult {δ : V} (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) : ∃ π, IsCollOf G π ∧
      ∀ x : G.Ext, InChang x ↔ ∃ u : (uf G).Ult, InChang u ∧ x = π u := by
  obtain ⟨π, hπ, -, h1⟩ := exists_sameSeq_tower hδ G
  refine ⟨π, hπ, fun x => ⟨fun hx => ?_, fun ⟨u, hu, hx⟩ => ?_⟩⟩
  · obtain ⟨u, hu, h2⟩ := h1.symm.exists_inChang hx; exact ⟨u, hu, h2.symm⟩
  · obtain ⟨y, hy, h2⟩ := h1.exists_inChang hu; exact (h2.trans hx.symm) ▸ hy

/-- **Theorem 6.2**, second claim of the proof (`thm:6.2-ext`). Let `δ` be a Woodin limit of Woodin
cardinals, and let `G ⊆ ℚ_{<δ}` be a generic filter. Then some forcing notion `ℚ` of `V[G]` adds a
`V`-generic filter `H ⊆ Col(ω, <δ)` such that `V[G]` and `V[H]` have the same Chang model, as a
class of the extension of `V[G]`. -/
theorem theorem6_2_ext {δ : V} (hδ : IsWoodinLim δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) : ∃ ℚ : ForcingNotion G.Ext, ∀ K : Generic ℚ,
      ∃ (H : Generic (levyCol δ)) (i : EndEmb H.Ext K.Ext),
        (∀ x, i (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧
        ∀ z : K.Ext, (∃ x : G.Ext, InChang x ∧ z = K.chkEmb x) ↔
          ∃ y : H.Ext, InChang y ∧ z = i y := by
  obtain ⟨ℚ, hℚ⟩ := (collapseLike_tower hδ.1 hδ.2 G).exists_forcing
  refine ⟨ℚ, fun K => ?_⟩
  obtain ⟨H, i, h1, h2⟩ := hℚ K
  refine ⟨H, i, h1, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h3⟩ := h2.symm.exists_inChang hx; exact ⟨y, hy, h3.symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h3⟩ := h2.exists_inChang hy; exact ⟨x, hx, h3.symm⟩

/-- **Theorem 6.2** (`thm:6.2`). Suppose that `δ` is a Woodin limit of Woodin cardinals. Then in a
forcing extension `V[H]` there is an elementary embedding `e` from the Chang model of `V` to the
Chang model of a forcing extension `V[K]` of `V` by `Col(ω, <δ)`. The extension `V[K]` is a
submodel of `V[H]` over `V`, given by `i`, and the restriction of `e` to each set of `V` belongs to
`V[H]`. -/
theorem theorem6_2 {δ : V} (hδ : IsWoodinLim δ) :
    ∃ ℙ : ForcingNotion V, ∀ H : Generic ℙ, ∃ (K : Generic (levyCol δ)) (i : EndEmb K.Ext H.Ext)
      (e : Chang V ↪ₑ[L] Chang K.Ext), (∀ x, i (K.chkEmb x) = H.chkEmb x) ∧
      ∀ x : V, ∃ f : H.Ext, ∀ z, z ∈ f ↔
        ∃ y : Chang V, y.val ∈ x ∧ z = opair (H.chkEmb y.val) (i (e y).val) := by
  sorry

/-- **Exercise 6.3** (`ex:6.3`, McAloon). If `ℙ` is an atomless partial order such that forcing with
`ℙ` makes `ℙ` countable, then `ℙ` is forcing equivalent to `Col(ω, ℙ)`. The paper does not say that
`ℙ` is atomless, and without this the statement is false (`exercise6_3_false_of_atoms`). -/
theorem exercise6_3 {ℙ : ForcingNotion V} (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) : ForcEquiv ℙ (colSeq ℙ.P) := by
  sorry

/-- **Exercise 6.3** (`ex:6.3`) as printed is false: for a partial order `ℙ` that consists of two
incompatible conditions, `Col(ω, ℙ)` adds a real, and `ℙ` adds nothing. -/
theorem exercise6_3_false_of_atoms : ∃ ℙ : ForcingNotion V,
    (∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) ∧ ¬ ForcEquiv ℙ (colSeq ℙ.P) := by
  sorry

/-- **Remark 6.4** (`rem:6.4-absorption`). For every infinite cardinal `κ` and every partial order
`ℙ` of cardinality less than `κ`, the product `ℙ × Col(ω, <κ)` is forcing equivalent to
`Col(ω, <κ)`. -/
theorem remark6_4_absorption {κ : V} (hκ : IsCard κ) (hω : omega ≼ᶜ κ) {ℙ : ForcingNotion V}
    (hP : SizeLt ℙ.P κ) : ForcEquiv (prodF ℙ (levyCol κ)) (levyCol κ) := by
  sorry

/-- **Remark 6.4** (`rem:6.4`). If `δ` is a Woodin limit of Woodin cardinals, then no forcing of
cardinality less than `δ` can change the theory of the Chang model. -/
theorem remark6_4 {δ : V} (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ)
    (H : Generic ℙ) : Chang V ≅[L] Chang H.Ext := by
  sorry

/-- **Exercise 6.5** (`ex:6.5`). Suppose that `⟨δ_α : α ≤ ω⟩` is an increasing sequence of Woodin
cardinals, and let `λ` be the supremum of the `δ_i`, `i < ω`. Then the `L(ℝ)` of `V` is elementarily
equivalent to `L(ℝ*)`, where `ℝ*` is the set of the symmetric reals of a generic filter for
`Col(ω, <λ)`. This holds for every generic filter, because the collapse is homogeneous. -/
theorem exercise6_5 {d δ : V} (hd : IsWoodinSeq d) (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ)
    (H : Generic (levyCol (supSeq d))) : ∃ R : H.Ext, IsSymReals H R ∧
      (classSub (InL (Rl V)) ≅[L] classSub (InL R)) := by
  sorry

end Larson2012
