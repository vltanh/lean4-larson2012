module

public import Larson2012.ChangModel.ProductForcing
public import Larson2012.Sharps.BaseChange
public import Larson2012.Sharps.ForcedSharp
public import Larson2012.Sharps.WoodinSequences
public import SetModel.UniversallyBaire.CollapseReduction

/-!
# The symmetric reals over the ground model of a small extension

Let `l` be a limit of Woodin cardinals, `G` a `V`-generic filter for a poset in `V_l`, and `H₂` a
`V[G]`-generic filter for `Col(ω, <l)`. In a larger model there is a `V`-generic filter `H` for
`Col(ω, <l)` with the same symmetric reals (`exists_symReals_ground`): the products of `G` with the
restrictions of `H₂` to the partial orders `Col(ω, <α)`, `α < l`, form a chain of generic filters
over `V`. This is the absorption of small forcing in the Levy collapse, for the reals.

If the sharp of the symmetric reals extends `ℝ^#` (`SymSharp`) both in `V` and in `V[G]`, then the
sharps of the reals of `V` and of `V[G]` contain the same sentences of `V` (`mem_sharp_chk_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Product

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {l : V}
  {ℙ : ForcingNotion V} {G : Generic ℙ} {i : EndEmb G.Ext U} {e : EndEmb V U}

/-- The set of the pairs of a condition of `G` and a condition of the restriction to `Col(ω, <α)` of
a filter over `V[G]` is a generic filter over `V`, and it gives the same extension. -/
theorem exists_isImg_prod (he : ∀ x, i (G.chkEmb x) = e x) (hl : IsOrd l)
    {H : Generic (levyCol (G.chkEmb l))} {S : U} (hS : IsImg i H S) {α : V} (hα : α ∈ l) :
    ∃ F : Generic (prodF ℙ (levyCol α)), IsImg e F (prod (i G.gen) (S ∩ e (colP α))) ∧
      ∀ y, InExt e (prod (i G.gen) (S ∩ e (colP α))) y ↔ InExt i (S ∩ e (colP α)) y := by
  obtain ⟨k, -, hk⟩ := exists_isImg_restrict (G.chkEmb.isOrd_iff.2 hl) hS (G.chkEmb.mem_iff.2 hα)
  have h0 : i (colP (G.chkEmb α)) = e (colP α) := by rw [← G.chkEmb.map_colP, he]
  rw [h0] at hk
  obtain ⟨F, E, hF, hE, hE'⟩ := exists_generic_prod (ℚ := levyCol α) G
    (𝕊 := levyCol (G.chkEmb α)) (G.chkEmb.map_colP α).symm (G.chkEmb.map_colR α).symm k
  let E₁ := hk.emb.comp E
  have hE₁ : ∀ x, E₁ (F.chkEmb x) = e x := fun x =>
    (congrArg hk.emb (hE x)).trans ((hk.emb_chk _).trans (he x))
  have h1 : IsImg e F (prod (i G.gen) (S ∩ e (colP α))) := fun u => by
    rw [mem_prod]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨x, hx', rfl⟩ := i.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hx'
      obtain ⟨q, hq, rfl⟩ := (hk y).1 hy
      have hq' : q ∈ G.chkEmb (colP α) := by rw [G.chkEmb.map_colP]; exact k.mem_P hq
      obtain ⟨q, -, rfl⟩ := G.chkEmb.mem_map.1 hq'
      exact ⟨opair p q, (hF p q).2 ⟨hp, hq⟩, by rw [e.map_opair, ← he, ← he]; rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, q, -, -, rfl⟩ := mem_prod.1 (F.mem_P hz)
      obtain ⟨hp, hq⟩ := (hF p q).1 hz
      exact ⟨e p, e q, by rw [← he]; exact i.mem_iff.2 (G.chk_mem_gen.2 hp),
        (hk _).2 ⟨_, hq, (he q).symm⟩, e.map_opair p q⟩
  have h2 : prod (i G.gen) (S ∩ e (colP α)) = E₁ F.gen := SetModel.ext fun u =>
    (h1 u).trans ((isImg_emb_gen hE₁) u).symm
  refine ⟨F, h1, fun y => ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩⟩
  · refine hk.inExt_iff.2 ⟨E (F.val a), ?_⟩
    rw [ha, h2, ← F.ev_gen]
    exact ((E₁.map_ev _ _).trans (by rw [hE₁])).symm
  · obtain ⟨b, rfl⟩ := hk.inExt_iff.1 h
    obtain ⟨c, rfl⟩ := hE' b
    obtain ⟨a, rfl⟩ := F.val_surjective c
    refine ⟨a, ?_⟩
    rw [h2, ← F.ev_gen]
    exact (E₁.map_ev _ _).trans (by rw [hE₁])

/-- **The chain over the ground model.** The products of `G` with the restrictions of a filter `H`
over `V[G]`, along an increasing sequence that is cofinal in `l`, form a chain over `V`. -/
theorem isChain_prod (he : ∀ x, i (G.chkEmb x) = e x) (hl : IsLimWoodin l) (hP : ℙ.P ∈ Vs l)
    (hR : ℙ.R ∈ Vs l) {H : Generic (levyCol (G.chkEmb l))} {S d : U} (hS : IsImg i H S)
    (hd : IsFunc d omega (e l)) (hd₁ : ∀ n, n ∈ (omega : U) → app d n ⊆ app d (succ n))
    (hd₂ : ∀ ξ, ξ ∈ e l → ∃ n, n ∈ (omega : U) ∧ ξ ∈ app d n) :
    IsChain e l (lam omega fun n => prod (i G.gen) (S ∩ colP (app d n))) := by
  have hl' := hl.chk G hP hR
  have h1 : ∀ n, n ∈ (omega : U) → ∃ α, α ∈ l ∧ app d n = e α ∧
      app (lam omega fun n => prod (i G.gen) (S ∩ colP (app d n))) n =
        prod (i G.gen) (S ∩ e (colP α)) := fun n hn => by
    obtain ⟨α, hα, h2⟩ := e.mem_map.1 (hd.app_mem hn)
    exact ⟨α, hα, h2, by rw [app_lam hn, h2, e.map_colP]⟩
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩
  · obtain ⟨α, hα, -, h2⟩ := h1 n hn
    obtain ⟨F, hF, -⟩ := exists_isImg_prod he hl.isLim.1 hS hα
    have h3 := prod_mem_Vs hl.isLim hP (levyCol_mem_Vs hl.isLim hl.omega_mem hα).1
    have h4 : (prodF ℙ (levyCol α)).R ⊆ prod (prod ℙ.P (levyCol α).P) (prod ℙ.P (levyCol α).P) :=
      fun z hz => by simp only [prodF] at hz; rw [mem_sep] at hz; exact hz.1
    exact ⟨prodF ℙ (levyCol α), h3, isTrans_mem_Vs hl.isLim h4 (prod_mem_Vs hl.isLim h3 h3), F,
      h2 ▸ hF⟩
  · obtain ⟨α, hα, h2, h3⟩ := h1 n hn
    obtain ⟨β, hβ, h4, h5⟩ := h1 _ (succ_mem_omega hn)
    rw [h3, h5]
    obtain ⟨F, hF, h6⟩ := exists_isImg_prod he hl.isLim.1 hS hβ
    refine (h6 _).2 ?_
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl'.isLim.1 hS (G.chkEmb.mem_iff.2 hβ)
    have h7 := inExt_restrict hl'.isLim.1 hS (G.chkEmb.mem_iff.2 hβ)
      (G.chkEmb.subset_iff.2 (e.subset_iff.1 (h2 ▸ h4 ▸ hd₁ n hn)))
    have h0 : ∀ γ, i (colP (G.chkEmb γ)) = e (colP γ) := fun γ => by
      rw [← G.chkEmb.map_colP, he]
    rw [h0, h0] at h7
    rw [h0] at hk
    obtain ⟨b, hb⟩ := hk.inExt_iff.1 h7
    exact hk.inExt_iff.2 ⟨prod (k.chkEmb G.gen) b, by rw [hk.emb.map_prod, hk.emb_chk, hb]⟩
  · have hi : i (G.chkEmb l) = e l := he l
    obtain ⟨n, hn, a, ha⟩ := (isChain_restrict hl'.isLim hl'.omega_mem (fun _ => hl'.sizeLt_Vs)
      hS (hi ▸ hd) hd₁ (hi ▸ hd₂)).ctbl _ (G.chkEmb.mem_iff.2 hη)
    obtain ⟨α, hα, h2, h3⟩ := h1 n hn
    rw [app_lam hn, h2, ← e.map_colP] at ha
    obtain ⟨F, hF, h6⟩ := exists_isImg_prod he hl.isLim.1 hS hα
    obtain ⟨b, hb⟩ := (h6 _).2 ⟨a, rfl⟩
    refine ⟨n, hn, b, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := e.mem_map.1 hx
    rw [h3, ← hb]
    exact ha _ (by rw [← he]; exact i.mem_iff.2 ((chk_mem_Vs G (hl.isLim.1.mem hη)).2 hv))

end Product

/-- Every set is countable in a generic extension, which has the same ordinals. -/
theorem exists_ext_leC_omega_ord {W : Type u} [L.Structure W] [IsZFC W] [Countable W] (x : W) :
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (E : EndEmb W U),
      E x ≼ᶜ omega ∧ ∀ β : U, IsOrd β → ∃ γ, E γ = β := by
  obtain ⟨κ, hκ, h1, -⟩ := exists_card x
  obtain ⟨K, -⟩ := exists_generic (levyCol (succ κ)) (p := ∅) (empty_mem_colP _)
  exact ⟨K.Ext, _, inferInstance, K.chkEmb, (K.chkEmb.leC h1).trans
    (levyCol_ctbl hκ.1.succ K (mem_succ.2 (.inr rfl))), fun _ => K.exists_eq_chk_of_isOrd⟩

/-- An extension by a partial order of size less than `l` is an extension by one of `V_l`. -/
theorem exists_small_ext {V : Type u} [L.Structure V] [IsZFC V] {l : V} (hl : IsLim l)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P l) (H : Generic ℙ) :
    ∃ (ℚ : ForcingNotion V) (G : Generic ℚ) (F : EndEmb G.Ext H.Ext), ℚ.P ∈ Vs l ∧ ℚ.R ∈ Vs l ∧
      (∀ x, F (G.chkEmb x) = H.chkEmb x) ∧ Function.Surjective F := by
  obtain ⟨ℚ, hPQ, hQ, hR⟩ := exists_small_copy hl hP
  obtain ⟨G, E, hE, hE'⟩ := hPQ.exists_ext H
  obtain ⟨F, hF, -⟩ := exists_inv_of_surjective E hE'
  exact ⟨ℚ, G, F, hQ, hR, fun x => by rw [← hE, hF], fun x => ⟨E x, hF x⟩⟩

/-- **The symmetric reals over the ground model.** Let `l` be a limit of Woodin cardinals, `G` a
`V`-generic filter for a poset in `V_l`, and `H₂` a `V[G]`-generic filter for `Col(ω, <l)`. In a
larger model, the reals of the symmetric extension of `V[G]` by `H₂` are the reals of a symmetric
extension of `V`. -/
theorem exists_symReals_ground {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l : V}
    (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l)
    (G : Generic ℙ) (H₂ : Generic (levyCol (G.chkEmb l))) :
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (E₂ : EndEmb H₂.Ext U)
      (H : Generic (levyCol l)) (E : EndEmb H.Ext U),
      (∀ a, E (H.chkEmb a) = E₂ (H₂.chkEmb (G.chkEmb a))) ∧ E (symReals H) = E₂ (symReals H₂) ∧
        ∀ β : U, IsOrd β → ∃ γ, E₂ γ = β := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have : Countable H₂.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨U, _, _, E₂, hc, hO⟩ := exists_ext_leC_omega_ord
    (H₂.chkEmb (G.chkEmb (power (colP l))) ∪ H₂.chkEmb (G.chkEmb l))
  let i : EndEmb G.Ext U := E₂.comp H₂.chkEmb
  let e : EndEmb V U := i.comp G.chkEmb
  have he : ∀ x, i (G.chkEmb x) = e x := fun _ => rfl
  have hS : IsImg i H₂ (E₂ H₂.gen) := isImg_emb_gen fun _ => rfl
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_cofinal_omega (e.isLim_iff.2 hl.isLim)
    ((leC_of_subset (E₂.subset_iff.2 fun z hz => mem_union.2 (.inr hz))).trans hc)
  obtain ⟨H, E, -, hE, h1⟩ := exists_symReals_of_isChain (isChain_prod he hl hP hR hS hd hd₁ hd₂)
    hl.isLim hl.omega_mem (fun _ => hl.sizeLt_Vs)
    ((leC_of_subset (E₂.subset_iff.2 fun z hz => mem_union.2 (.inl hz))).trans hc)
    (empty_mem_colP _)
  refine ⟨U, _, inferInstance, E₂, H, E, hE, SetModel.ext fun y => ?_, hO⟩
  rw [h1, mem_emb_symReals (e := i) (hl.chk G hP hR).isLim.1 fun _ => rfl]
  refine and_congr_right fun _ => ⟨fun ⟨n, hn, h2⟩ => ?_, fun ⟨α, hα, h2⟩ => ?_⟩
  · obtain ⟨α, hα, h3⟩ := e.mem_map.1 (hd.app_mem hn)
    rw [app_lam hn, h3, ← e.map_colP] at h2
    obtain ⟨F, -, h4⟩ := exists_isImg_prod he hl.isLim.1 hS hα
    exact ⟨_, G.chkEmb.mem_iff.2 hα, by rw [← G.chkEmb.map_colP]; exact (h4 _).1 h2⟩
  · obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    obtain ⟨n, hn, h3⟩ := hd₂ _ (e.mem_iff.2 hα')
    obtain ⟨β, hβ, h4⟩ := e.mem_map.1 (hd.app_mem hn)
    obtain ⟨F, -, h5⟩ := exists_isImg_prod he hl.isLim.1 hS hβ
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict (hl.chk G hP hR).isLim.1 hS
      (G.chkEmb.mem_iff.2 hβ)
    refine ⟨n, hn, ?_⟩
    rw [app_lam hn, h4, ← e.map_colP]
    refine (h5 _).2 ?_
    have h6 := inExt_restrict (hl.chk G hP hR).isLim.1 hS (G.chkEmb.mem_iff.2 hβ)
      (G.chkEmb.subset_iff.2 ((hl.isLim.1.mem hβ).1 _ (e.mem_iff.1 (h4 ▸ h3))))
    have h7 := hk.trans h6 h2
    rwa [← G.chkEmb.map_colP] at h7

/-- **The comparison of the sharps of `V` and of a small extension.** Both are compared with the
sharp of the symmetric reals, which are the same for a filter over `V` and a filter over `V[G]`. -/
theorem mem_sharp_chk_iff {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l : V}
    (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l)
    (G : Generic ℙ) (h : SymSharp l) (h' : SymSharp (G.chkEmb l)) {B : V} {B' : G.Ext}
    (hB : IsSharp (Rl V) B) (hB' : IsSharp (Rl G.Ext) B') {z : V} (hz : z ∈ sentences (Rl V)) :
    z ∈ B ↔ G.chkEmb z ∈ B' := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨H₂, -⟩ := exists_generic (levyCol (G.chkEmb l)) (p := ∅) (empty_mem_colP _)
  obtain ⟨U, _, _, E₂, H, E, h1, h2, hO⟩ := exists_symReals_ground hl hP hR G H₂
  obtain ⟨B₁, h3, h4⟩ := h B hB H
  obtain ⟨B₂, h5, h6⟩ := h' B' hB' H₂
  have hO' : ∀ β : U, IsOrd β → ∃ γ, E γ = β := fun β hβ => by
    obtain ⟨β, rfl⟩ := hO β hβ
    obtain ⟨β, rfl⟩ := H₂.exists_eq_chk_of_isOrd (E₂.isOrd_iff.1 hβ)
    obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd (H₂.chkEmb.isOrd_iff.1 (E₂.isOrd_iff.1 hβ))
    exact ⟨_, h1 β⟩
  have h7 : E B₁ = E₂ B₂ := sec7_unique (E.isSharp_map hO' h3) (h2 ▸ E₂.isSharp_map hO h5)
  have hz' : G.chkEmb z ∈ sentences (Rl G.Ext) :=
    sentences_mono (G.chkEmb.forall_mem.2 fun r hr => G.chkEmb.mem_Rl_iff.2 hr) _
      (by rw [← G.chkEmb.map_sentences]; exact G.chkEmb.mem_iff.2 hz)
  rw [h4 z hz, h6 _ hz', ← E.mem_iff, h1, h7, E₂.mem_iff]

/-! ### Sequences of Woodin cardinals in small extensions -/

section Sequences

variable {V : Type u} [L.Structure V] [IsZFC V] {d : V}

/-- The supremum of an increasing sequence of Woodin cardinals is a limit of Woodin cardinals. -/
theorem IsWoodinSeq.isLimWoodin (hd : IsWoodinSeq d) : IsLimWoodin (supSeq d) where
  isLim := (isLim_supSeq hd).1
  woodin α hα := by
    obtain ⟨i, hi, h1⟩ := (mem_supSeq_iff hd).1 hα
    exact ⟨app d i, h1, woodinSeq_mem_supSeq hd hi, hd.2.1 i hi⟩

theorem chkEmb_supSeq {ℙ : ForcingNotion V} (G : Generic ℙ) (d : V) :
    G.chkEmb (supSeq d) = supSeq (G.chkEmb d) := by
  rw [supSeq, supSeq, G.chkEmb.map_sUnion, G.chkEmb.map_ran]

/-- An increasing sequence of Woodin cardinals remains one in the extension by a poset in `V_δ`, for
the first element `δ` of the sequence. -/
theorem IsWoodinSeq.chk (hd : IsWoodinSeq d) {ℙ : ForcingNotion V} (G : Generic ℙ)
    (hP : ℙ.P ∈ Vs (app d ∅)) (hR : ℙ.R ∈ Vs (app d ∅)) : IsWoodinSeq (G.chkEmb d) := by
  have h0 : ∀ i, i ∈ (omega : V) → Vs (app d ∅) ⊆ Vs (app d i) := fun i hi => by
    refine Vs_mono (isOrd_woodinSeq hd empty_mem_omega) (isOrd_woodinSeq hd hi) ?_
    rcases isOrd_empty.mem_or_subset (isOrd_of_mem_omega hi) with h1 | h1
    · exact (isOrd_woodinSeq hd hi).1 _ (woodinSeq_mono hd hi _ h1)
    · rw [eq_empty_iff.2 fun z hz => notMem_empty z (h1 z hz)]; exact Subset.refl _
  refine ⟨by rw [← G.chkEmb.map_omega]; exact G.chkEmb.isFn_iff.2 hd.1, fun i hi => ?_,
    fun i hi => ?_⟩ <;>
  · rw [← G.chkEmb.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
    first
    | rw [← G.chkEmb.map_app]
      exact isWoodin_chk G (hd.2.1 i hi') (h0 i hi' _ hP) (h0 i hi' _ hR)
    | rw [← G.chkEmb.map_succ, ← G.chkEmb.map_app, ← G.chkEmb.map_app, G.chkEmb.mem_iff]
      exact hd.2.2 i hi'

end Sequences

end Larson2012
