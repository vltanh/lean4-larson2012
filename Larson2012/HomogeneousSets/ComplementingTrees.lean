module

public import Larson2012.HomogeneousSets.Defs
public import Larson2012.ChangModel.McAloon
public import Larson2012.ForcingApplications.DenseEmbeddings
public import SetModel.UniversallyBaire.TreeAbsoluteness

/-!
# Trees that project to complements in smaller extensions (Section 8)

`ExtIn ℙ ℚ`: each condition of `ℙ` belongs to a generic filter `G` such that `V[G]` is contained in
an extension of `V` by `ℚ`. If two trees project to complements after forcing with `ℚ`, then they do
so after forcing with `ℙ` (`ComplProj.of_extIn`), because membership in the projection of a tree is
absolute.

* `extIn_prodF`: this holds for a factor of a product. `ForcEquiv.extIn`: for equivalent partial
  orders.
* `extIn_colSeq`: for `|ℙ| ≤ |l|` and `Col(ω, l)`. `extIn_levyCol`: for `|ℙ| < κ` and `Col(ω, <κ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℚ ℝ : ForcingNotion V} {S T γ : V}

/-- Each condition of `ℙ` belongs to a generic filter `G` such that `V[G]` is contained, over `V`,
in an extension by `ℚ`. -/
def ExtIn (ℙ ℚ : ForcingNotion V) : Prop :=
  ∀ p, p ∈ ℙ.P → ∃ (G : Generic ℙ) (H : Generic ℚ) (E : EndEmb G.Ext H.Ext), p ∈ G ∧
    ∀ x, E (G.chkEmb x) = H.chkEmb x

/-- If two trees project to complements in an extension, then they do so in the intermediate
models. -/
theorem complProj_down {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {S T γ : W} (hγ : IsOrd γ) (hS : IsTreeOn S γ) (hT : IsTreeOn T γ)
    (h : proj (e S) (e γ) = Rl U \ proj (e T) (e γ)) : proj S γ = Rl W \ proj T γ := by
  refine ext fun x => ?_
  rw [← e.mem_proj_iff_of_ord hS (.of_ord hγ), h, mem_sdiff, mem_sdiff,
    e.mem_proj_iff_of_ord hT (.of_ord hγ), mem_Rl, mem_Rl, ← e.isReal_iff]

theorem ComplProj.of_extIn [Countable V] (hγ : IsOrd γ) (hS : IsTreeOn S γ) (hT : IsTreeOn T γ)
    (h : ExtIn ℙ ℚ) (hc : ComplProj ℚ S T γ) : ComplProj ℙ S T γ := fun G => by
  by_contra h1
  have hU : UP.{u} fun M (c : Fin 3 → M) => proj (c 0) (c 2) ≠ Rl M \ proj (c 1) (c 2) := by
    prove_up
  obtain ⟨p, hp, h2⟩ := hU.exists_forced G ![chk S, chk T, chk γ] h1
  obtain ⟨G', H, E, hp', hE⟩ := h p (G.mem_P hp)
  have h3 : proj (G'.chkEmb S) (G'.chkEmb γ) = Rl G'.Ext \ proj (G'.chkEmb T) (G'.chkEmb γ) := by
    refine complProj_down E (G'.chkEmb.isOrd_iff.2 hγ) (G'.chkEmb.isTreeOn hS)
      (G'.chkEmb.isTreeOn hT) ?_
    rw [hE, hE, hE]
    exact hc H
  exact h2 G' hp' h3

theorem ForcEquiv.extIn [Countable V] (h : ForcEquiv ℙ ℚ) : ExtIn ℙ ℚ := fun p hp => by
  obtain ⟨G, hG⟩ := exists_generic ℙ hp
  obtain ⟨H, E, hE, -⟩ := h.exists_ext G
  exact ⟨G, H, E, hG, hE⟩

/-- The projection of a generic filter on `ℙ × ℚ` to `ℙ`. -/
def genFst (H : Generic (prodF ℙ ℚ)) : Generic ℙ where
  carrier := {p | ∃ q, opair p q ∈ H}
  mem_P := fun ⟨_, h⟩ => (opair_mem_prod.1 (H.mem_P h)).1
  up := fun ⟨q, h⟩ h1 => ⟨q, H.up h (le_prodF.2
    ⟨h1, ℚ.isPoset.refl (opair_mem_prod.1 (H.mem_P h)).2⟩)⟩
  dir := fun ⟨q, h⟩ ⟨q', h'⟩ => by
    obtain ⟨r, hr, h1, h2⟩ := H.dir h h'
    obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (H.mem_P hr)
    exact ⟨a, ⟨b, hr⟩, (le_prodF.1 h1).1, (le_prodF.1 h2).1⟩
  meets := fun D hD => by
    obtain ⟨z, hz, h1⟩ := H.meets (prod D ℚ.P) fun z hz => by
      obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hz
      obtain ⟨d, hd, h2⟩ := hD p hp
      exact ⟨opair d q, opair_mem_prod.2 ⟨hd, hq⟩, le_prodF.2 ⟨h2, ℚ.isPoset.refl hq⟩⟩
    obtain ⟨d, q, hd, -, rfl⟩ := mem_prod.1 hz
    exact ⟨d, hd, q, h1⟩

/-- An extension by the first factor is contained in the extension by the product. -/
theorem exists_ext_genFst (H : Generic (prodF ℙ ℚ)) : ∃ E : EndEmb (genFst H).Ext H.Ext,
    ∀ x, E ((genFst H).chkEmb x) = H.chkEmb x := by
  let g : H.Ext := H.sel (sep (prod ℙ.P (prod ℙ.P ℚ.P)) fun z => pfst (psnd z) = pfst z)
  have hg : ∀ p, H.chkEmb p ∈ g ↔ p ∈ genFst H := fun p => by
    refine H.mem_sel.trans ⟨?_, ?_⟩
    · rintro ⟨x, q, h1, h2, h3⟩
      obtain rfl := H.chkEmb.eq_iff.1 h3
      obtain ⟨h4, h5⟩ := (mem_sep).1 h1
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (H.mem_P h2)
      rw [psnd_opair, pfst_opair, pfst_opair] at h5
      exact ⟨b, h5 ▸ h2⟩
    · rintro ⟨q, hq⟩
      have h1 := H.mem_P hq
      exact ⟨p, opair p q, (mem_sep).2 ⟨opair_mem_prod.2 ⟨(opair_mem_prod.1 h1).1, h1⟩, by simp⟩,
        hq, rfl⟩
  exact ⟨Generic.evEmb H.chkEmb hg, Generic.evEmb_chk H.chkEmb hg⟩

theorem ExtIn.of_prodF [Countable V] (h : ExtIn (prodF ℙ ℚ) ℝ) : ExtIn ℙ ℝ := fun p hp => by
  obtain ⟨q, hq⟩ := ℚ.isPoset.1
  obtain ⟨G, H, E, hG, hE⟩ := h (opair p q) (opair_mem_prod.2 ⟨hp, hq⟩)
  obtain ⟨E', hE'⟩ := exists_ext_genFst G
  exact ⟨_, H, E.comp E', ⟨q, hG⟩, fun x => (congrArg E (hE' x)).trans (hE x)⟩

/-- The extensions by partial orders of size at most `|l|` are contained in extensions by
`Col(ω, l)`. -/
theorem extIn_colSeq [Countable V] {l : V} (hl : IsOrd l) (hω : omega ⊆ l) (hP : ℙ.P ≼ᶜ l) :
    ExtIn ℙ (colSeq l) :=
  (forcEquiv_prod_colSeq hl hω hP).extIn.of_prodF

/-- The extensions by partial orders of size less than `κ` are contained in extensions by
`Col(ω, <κ)`. -/
theorem extIn_levyCol [Countable V] {κ : V} (hκ : IsCard κ) (hω : omega ≼ᶜ κ)
    (hP : SizeLt ℙ.P κ) : ExtIn ℙ (levyCol κ) :=
  (prod_levyCol_forcEquiv hκ hω hP).extIn.of_prodF

end Larson2012
