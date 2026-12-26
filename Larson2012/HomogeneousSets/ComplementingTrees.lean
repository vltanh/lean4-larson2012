module

public import Larson2012.HomogeneousSets.Defs
public import Larson2012.ChangModel.McAloon
public import Larson2012.ForcingApplications.DenseEmbeddings
public import SetModel.UniversallyBaire.TreeAbsoluteness
public import Larson2012.Basic.SetTheory.OrdinalTrees

/-!
# Trees that project to complements in smaller extensions (Section 8)

`ExtIn ℙ ℚ`: each condition of `ℙ` belongs to a generic filter `G` such that `V[G]` is contained in
an extension of `V` by `ℚ`. If two trees project to complements after forcing with `ℚ`, then they do
so after forcing with `ℙ` (`ComplProj.of_extIn`), because membership in the projection of a tree is
absolute.

* `ExtIn.of_prodF`: this holds for a factor of a product. `ForcEquiv.extIn`: for equivalent partial
  orders.
* `extIn_colSeq`: for an ordinal `l`, `|ℙ| ≤ |l|` and `Col(ω, l)`.
* `extIn_levyCol`: for `|ℙ| < κ` and `Col(ω, <κ)`.
* `complProj_of_finite`, `complProj_colSeq_of_subset_one`: the extensions by finite partial orders,
  and those by `Col(ω, κ)` for `κ ≤ 1`, are equal to `V`.
* `exists_trees_of_subset`: every set of reals has two trees that project to it and to its
  complement in `V`.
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
theorem extIn_colSeq [Countable V] {l : V} (hl : IsOrd l) (hP : ℙ.P ≼ᶜ l) : ExtIn ℙ (colSeq l) :=
  (remark6_4_step hl hP).extIn.of_prodF

/-- The extensions by partial orders of size less than `κ` are contained in extensions by
`Col(ω, <κ)`. -/
theorem extIn_levyCol [Countable V] {κ : V} (hκ : IsCard κ) (hP : SizeLt ℙ.P κ) :
    ExtIn ℙ (levyCol κ) :=
  (prod_levyCol_forcEquiv hκ hP).extIn.of_prodF

/-! ### Finite partial orders -/

/-- The cone below the condition `p`. -/
noncomputable def coneF (ℙ : ForcingNotion V) {p : V} (hp : p ∈ ℙ.P) : ForcingNotion V where
  P := sep ℙ.P fun r => Le ℙ.P ℙ.R r p
  R := ℙ.R
  isPoset := by
    have h : ∀ {r}, r ∈ sep ℙ.P (fun r => Le ℙ.P ℙ.R r p) ↔ r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r p :=
      fun {r} => mem_sep (P := fun r => Le ℙ.P ℙ.R r p)
    refine ⟨⟨p, h.2 ⟨hp, ℙ.isPoset.refl hp⟩⟩, fun r hr => ⟨hr, hr, (ℙ.isPoset.refl (h.1 hr).1).2.2⟩,
      fun q r s h1 h2 => ⟨h1.1, h2.2.1, (ℙ.isPoset.trans ⟨(h.1 h1.1).1, (h.1 h1.2.1).1, h1.2.2⟩
        ⟨(h.1 h2.1).1, (h.1 h2.2.1).1, h2.2.2⟩).2.2⟩⟩

theorem mem_coneF {p r : V} (hp : p ∈ ℙ.P) :
    r ∈ (coneF ℙ hp).P ↔ r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r p :=
  mem_sep (P := fun r => Le ℙ.P ℙ.R r p)

theorem le_coneF {p q r : V} (hp : p ∈ ℙ.P) : Le (coneF ℙ hp).P (coneF ℙ hp).R q r ↔
    Le ℙ.P ℙ.R q r ∧ Le ℙ.P ℙ.R r p := by
  have h : ∀ {r}, r ∈ (coneF ℙ hp).P ↔ r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r p := mem_coneF hp
  exact ⟨fun h1 => ⟨⟨(h.1 h1.1).1, (h.1 h1.2.1).1, h1.2.2⟩, (h.1 h1.2.1).2⟩, fun ⟨h1, h2⟩ =>
    ⟨h.2 ⟨h1.1, ℙ.isPoset.trans h1 h2⟩, h.2 ⟨h1.2.1, h2⟩, h1.2.2⟩⟩

/-- Below each condition of a finite partial order there is a condition whose extensions are
pairwise compatible. -/
theorem exists_atom_of_finite {l p : V} (hl : l ∈ (omega : V)) (hP : ℙ.P ≼ᶜ l) (hp : p ∈ ℙ.P) :
    ∃ a, Le ℙ.P ℙ.R a p ∧ ∀ q r, Le ℙ.P ℙ.R q a → Le ℙ.P ℙ.R r a → Comp ℙ q r := by
  by_contra hcon
  push Not at hcon
  have ha : Atomless (coneF ℙ hp) := fun q hq => by
    have hq' : Le ℙ.P ℙ.R q p := ((mem_coneF hp).1 hq).2
    obtain ⟨r, s, h1, h2, h3⟩ := hcon q hq'
    exact ⟨r, s, (le_coneF hp).2 ⟨h1, hq'⟩, (le_coneF hp).2 ⟨h2, hq'⟩, fun ⟨t, h4, h5⟩ =>
      h3 ⟨t, ((le_coneF hp).1 h4).1, ((le_coneF hp).1 h5).1⟩⟩
  obtain ⟨F, hF, hF'⟩ := ha.exists_incFam_omega (p := p) ((mem_coneF hp).2 ⟨hp, ℙ.isPoset.refl hp⟩)
  have h1 : omega ≼ᶜ ℙ.P := leC_of (F := app F) (fun n hn => ((le_coneF hp).1 (hF n hn)).1.1)
    fun n m hn hm h => by_contra fun hnm => hF' n m hn hm hnm (h ▸ comp_self (hF n hn).1)
  exact isCard_omega.2 l hl (h1.trans hP)

/-- Two trees that project to complements in `V` do so after forcing with a partial order in which
there is, below each condition, a condition whose extensions are pairwise compatible. A generic
filter contains such a condition, so that it belongs to `V`. -/
theorem complProj_of_atoms (hP : ∀ p, p ∈ ℙ.P → ∃ a, Le ℙ.P ℙ.R a p ∧
      ∀ q r, Le ℙ.P ℙ.R q a → Le ℙ.P ℙ.R r a → Comp ℙ q r) (hγ : IsOrd γ)
    (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (h : proj S γ = Rl V \ proj T γ) :
    ComplProj ℙ S T γ := fun G => by
  obtain ⟨a, ha, ha'⟩ := G.meets' (D := fun a => ∀ q r, Le ℙ.P ℙ.R q a → Le ℙ.P ℙ.R r a →
    Comp ℙ q r) (by unfold Comp; prove_def) hP
  have hg : ∀ q, EndEmb.id V q ∈ sep ℙ.P (fun q => ∃ r, Le ℙ.P ℙ.R r q ∧ Le ℙ.P ℙ.R r a) ↔
      q ∈ G := fun q => by
    refine (mem_sep).trans ⟨fun ⟨hq, r, h1, h2⟩ => ?_, fun hq => ⟨G.mem_P hq, ?_⟩⟩
    · obtain ⟨d, hd, h3 | h3⟩ := G.meets' (D := fun d => Le ℙ.P ℙ.R d q ∨
        ∀ t, Le ℙ.P ℙ.R t d → ¬ Le ℙ.P ℙ.R t q) (by prove_def) fun p hp => by
          by_cases h4 : ∃ t, Le ℙ.P ℙ.R t p ∧ Le ℙ.P ℙ.R t q
          · obtain ⟨t, h5, h6⟩ := h4
            exact ⟨t, h5, .inl h6⟩
          · exact ⟨p, ℙ.isPoset.refl hp, .inr fun t h5 h6 => h4 ⟨t, h5, h6⟩⟩
      · exact G.up hd h3
      · obtain ⟨t, -, h4, h5⟩ := G.dir hd ha
        obtain ⟨u, h6, h7⟩ := ha' t r h5 h2
        exact (h3 u (ℙ.isPoset.trans h6 h4) (ℙ.isPoset.trans h7 h1)).elim
    · obtain ⟨r, -, h1, h2⟩ := G.dir hq ha
      exact ⟨r, h1, h2⟩
  let E : EndEmb G.Ext V := Generic.evEmb (EndEmb.id V) hg
  have hE : ∀ x, E (G.chkEmb x) = x := Generic.evEmb_chk (EndEmb.id V) hg
  refine complProj_down E (G.chkEmb.isOrd_iff.2 hγ) (G.chkEmb.isTreeOn hS) (G.chkEmb.isTreeOn hT) ?_
  rw [hE, hE, hE]; exact h

/-- Two trees that project to complements in `V` do so after forcing with a finite partial
order. -/
theorem complProj_of_finite {l : V} (hl : l ∈ (omega : V)) (hP : ℙ.P ≼ᶜ l) (hγ : IsOrd γ)
    (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (h : proj S γ = Rl V \ proj T γ) :
    ComplProj ℙ S T γ :=
  complProj_of_atoms (fun _ hp => exists_atom_of_finite hl hP hp) hγ hS hT h

/-- Two trees that project to complements in `V` do so after forcing with `Col(ω, κ)` for `κ ≤ 1`:
its conditions are pairwise compatible. -/
theorem complProj_colSeq_of_subset_one {κ : V} (hκ : κ ⊆ succ ∅) (hγ : IsOrd γ)
    (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (h : proj S γ = Rl V \ proj T γ) :
    ComplProj (colSeq κ) S T γ := by
  have h0 : ∀ x, x ∈ κ → x = ∅ := fun x hx =>
    (mem_succ.1 (hκ x hx)).resolve_left (notMem_empty x)
  exact complProj_of_atoms (fun p hp => ⟨p, (colSeq κ).isPoset.refl hp, fun q r hq hr =>
    comp_colSeq_of_forall_eq (fun x y hx hy => (h0 x hx).trans (h0 y hy).symm) hq.1 hr.1⟩)
    hγ hS hT h

/-- The condition of the tree on `ω × X` that searches for a real and copies of it. -/
def CondCopy (k s t : V) : Prop := s = rst (app t ∅) (succ k)

@[defn] protected theorem DP.condCopy {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => CondCopy (f c) (g c) (h c) := by
  unfold Larson2012.CondCopy; prove_def

/-- Every set of reals has two trees that project to it and to its complement. -/
theorem exists_trees_of_subset {A : V} (hA : A ⊆ Rl V) : ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧
    IsTreeOn T γ ∧ A = proj S γ ∧ proj S γ = Rl V \ proj T γ := by
  have hd : DP fun c : Fin 3 → V => CondCopy (c 0) (c 1) (c 2) := by prove_def
  have key : ∀ X, X ⊆ Rl V → IsTreeOn (iniTree X CondCopy) X ∧
      proj (iniTree X CondCopy) X = X := fun X hX => by
    refine ⟨isTreeOn_iniTree hd, ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨y, hy, h1⟩ := exists_of_mem_proj_iniTree hd hx
      have hx' := (mem_proj.1 hx).1
      have h2 := hy.app_mem empty_mem_omega
      suffices x = app y ∅ by rw [this]; exact h2
      refine hx'.isFn.ext (mem_Rl.1 (hX _ h2)).isFn fun k hk => ?_
      have hk' := mem_omega_subset (succ_mem_omega hk)
      have h3 := h1 k hk
      have h0 : ∅ ∈ succ k := ((isOrd_empty).mem_succ_iff (isOrd_of_mem_omega hk)).2
        fun z hz => (notMem_empty z hz).elim
      unfold CondCopy at h3
      rw [hy.app_rst hk' h0] at h3
      rw [← hx'.app_rst hk' (by simp : k ∈ succ k), h3,
        (mem_Rl.1 (hX _ h2)).app_rst hk' (by simp)]
    · have hx' := mem_Rl.1 (hX x hx)
      have hy : IsFunc (lam omega fun _ => x) omega X :=
        (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx
      refine (EndEmb.id V).mem_proj_iniTree hd hx' hy fun k s t hk hs ht hsx htx => ?_
      have hk' := mem_omega_subset (succ_mem_omega hk)
      have h0 : ∅ ∈ succ k := ((isOrd_empty).mem_succ_iff (isOrd_of_mem_omega hk)).2
        fun z hz => (notMem_empty z hz).elim
      unfold CondCopy
      rw [show s = rst x (succ k) from hsx, show t = rst _ (succ k) from htx, hy.app_rst hk' h0,
        app_lam empty_mem_omega]
  obtain ⟨h1, h2⟩ := key A hA
  obtain ⟨h3, h4⟩ := key (Rl V \ A) fun x hx => (mem_sdiff.1 hx).1
  obtain ⟨γ, S, T, hγ, hS, hT, ⟨h5, h6⟩, -⟩ := exists_ordinal_trees h1 h3
  refine ⟨γ, S, T, hγ, hS, hT, (h5.trans h2).symm, ?_⟩
  rw [h5, h2, h6, h4]
  refine ext fun x => ?_
  rw [mem_sdiff, mem_sdiff]
  exact ⟨fun h => ⟨hA x h, fun h' => h'.2 h⟩, fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩⟩

end Larson2012
