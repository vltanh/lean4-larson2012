module

public import Larson2012.Basic.SetTheory.CountableSubmodel
public import Larson2012.ChangModel.LimitReals
public import Larson2012.Basic.ChangModel.Uniform
public import Larson2012.Sharps.SymmetricTransfer

/-!
# The theory of the constructible closure of the reals

Let `δ_0 < δ_1 < …` be Woodin cardinals with the supremum `λ`, and let `δ > λ` be a Woodin cardinal.
Then `L(ℝ)` has the same truths as `L(ℝ*)`, for the set `ℝ*` of the symmetric reals of a `V`-generic
filter for `Col(ω, <λ)` (`inL_elementarilyEquivalent_symReals`).

* `IsSymReals H R`: the set `R` consists of the symmetric reals of the generic filter `H`.
* `relP_inL_iff_of_emb`: the truths of `L(X)` are the same in a model and in an end extension with
  the same ordinals.
* `exists_relP_inL_iff`: the case of a countable model. The generic ultrapowers by the factors of a
  generic filter on `ℚ_{<δ}` have a direct limit `N`, and `j : V → N` is elementary. The model `N`
  is isomorphic to a transitive class of `V[G]` that contains the ordinals, and the image of the
  reals of `N` is the set of the symmetric reals of a filter.
* `isSymReals_symReals`: the set `symReals H` consists of the symmetric reals of `H`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- `R` is the set of the **symmetric reals** of the generic filter `H ⊆ Col(ω, <l)`: the reals that
belong to `V[H ∩ Col(ω, <γ)]` for some `γ < l`. Such a real `x` has a nice name `t`: it is the set
of the `v` with `(v, q) ∈ t` for some `q ∈ H ∩ Col(ω, <γ)`. -/
def IsSymReals {V : Type u} [L.Structure V] [IsZFC V] {l : V} (H : Generic (levyCol l))
    (R : H.Ext) : Prop :=
  ∀ x, x ∈ R ↔ x ∈ Rl H.Ext ∧ ∃ γ t : V, γ ∈ l ∧
    ∀ u, u ∈ x ↔ ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP γ ∧ u = H.chkEmb v

section InL

variable {n k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

/-- The truth of a uniformly definable notion in `L(X)` is uniformly definable. -/
@[defnu] theorem UP.relP_inL {p : ∀ A : ZModel.{u}, (Fin n → A) → A}
    {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hΦ : UP Φ) (hp : UT p)
    (hw : ∀ i, UT fun A c => w A c i) : UP fun A c => relP (InL (p A c)) Φ (w A c) :=
  SetModel.UP.relP (N := fun _ X x => InL X x) (by prove_up) hΦ hp (w := fun i A c => w A c i) hw

/-- If a model and an end extension have the same ordinals, then the truths of `L(X)` are the same
in both. -/
theorem relP_inL_iff_of_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (E : EndEmb W U) (hE : ∀ β : U, IsOrd β → ∃ b, E b = β)
    {Φ : ∀ A : ZModel.{u}, (Fin 0 → A) → Prop} (hΦ : UP Φ) (X : W) :
    relP (InL X) Φ ![] ↔ relP (InL (E X)) Φ ![] := by
  let f : classSub (InL X) → classSub (InL (E X)) := fun x => ⟨E x, (E.inL_iff hE).2 x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (E.inj (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := E.exists_of_inL hE y.property
    exact ⟨⟨x, (E.inL_iff hE).1 (hx ▸ y.property)⟩, Subtype.ext hx.symm⟩
  let e : classSub (InL X) ≃[L] classSub (InL (E X)) := equivOfMem (Equiv.ofBijective f hf)
    fun x y => by
      rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]; exact E.mem_iff
  rw [SetModel.relP_iff ![] fun i => i.elim0, SetModel.relP_iff ![] fun i => i.elim0,
    ← UP.map_iff hΦ e.toElementaryEmbedding]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end InL

section Symmetric

/-- The set `symReals H` consists of the symmetric reals of `H`. -/
theorem isSymReals_symReals {V : Type u} [L.Structure V] [IsZFC V] {l : V} (hl : IsOrd l)
    (H : Generic (levyCol l)) : IsSymReals H (symReals H) := fun x => by
  unfold symReals symR
  rw [mem_sep]
  refine and_congr_right fun hx => ?_
  have h0 : ∀ (γ t : V) (u : H.Ext), u ∈ vlN (H.gen ∩ colP (H.chkEmb γ)) (H.chkEmb t) ↔
      ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP γ ∧ u = H.chkEmb v := fun γ t u => by
    rw [vlN_eq, mem_ev_selN, ← H.chkEmb.map_colP]
    constructor
    · rintro ⟨q, hq, h1⟩
      obtain ⟨v, q, h2, rfl, rfl⟩ := H.chkEmb.opair_mem.1 h1
      obtain ⟨h3, h4⟩ := mem_inter.1 hq
      exact ⟨v, q, h2, H.chk_mem_gen.1 h3, H.chkEmb.mem_iff.1 h4, rfl⟩
    · rintro ⟨v, q, h1, h2, h3, rfl⟩
      exact ⟨_, mem_inter.2 ⟨H.chk_mem_gen.2 h2, H.chkEmb.mem_iff.2 h3⟩,
        H.chkEmb.opair_mem.2 ⟨v, q, h1, rfl, rfl⟩⟩
  have key : ∀ γ t : V, x = vlN (H.gen ∩ colP (H.chkEmb γ)) (H.chkEmb t) ↔
      ∀ u, u ∈ x ↔ ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP γ ∧ u = H.chkEmb v := fun γ t =>
    ⟨fun h u => h ▸ h0 γ t u, fun h => SetModel.ext fun u => (h u).trans (h0 γ t u).symm⟩
  constructor
  · rintro ⟨γ, hγ, t, ht, h1⟩
    obtain ⟨γ, hγ', rfl⟩ := H.chkEmb.mem_map.1 hγ
    obtain ⟨t, -, rfl⟩ := H.chkEmb.mem_map.1 ht
    exact ⟨γ, t, hγ', (key γ t).1 h1⟩
  · rintro ⟨γ, t, hγ, h1⟩
    let t' : V := prod (prod omega omega) (colP l) ∩ t
    refine ⟨_, H.chkEmb.mem_iff.2 hγ, H.chkEmb t', H.chkEmb.mem_iff.2
      (mem_power.2 fun z hz => (mem_inter.1 hz).1), (key γ t').2 fun u => (h1 u).trans ?_⟩
    refine exists_congr fun v => exists_congr fun q => ⟨fun ⟨h2, h3, h4, h5⟩ => ?_,
      fun ⟨h2, h3⟩ => ⟨(mem_inter.1 h2).2, h3⟩⟩
    refine ⟨mem_inter.2 ⟨opair_mem_prod.2 ⟨?_, colP_mono (hl.1 γ hγ) q h4⟩, h2⟩, h3, h4, h5⟩
    have h6 := (mem_Rl.1 hx).1 u ((h1 u).2 ⟨v, q, h2, h3, h4, h5⟩)
    rwa [h5, ← H.chkEmb.map_omega, ← H.chkEmb.map_prod, H.chkEmb.mem_iff] at h6

/-- **Exercise 6.5 for a countable model.** Let `G ⊆ ℚ_{<δ}` be a generic filter that contains the
set of Exercise 5.3, let `j : V → N` be the embedding in the direct limit of the ultrapowers by the
factors of `G`, and let `E` be the isomorphism of `N` with a transitive class of `V[G]`. The reals
of `N` are mapped to the symmetric reals of a filter `H`. So the `L(ℝ)` of `V`, the `L(ℝ)` of `N`
and `L(ℝ*)` have the same truths. -/
theorem exists_relP_inL_iff {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {d δ q : V}
    (hd : IsWoodinSeq d) (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ) (hq : q ∈ colP (supSeq d)) :
    ∃ H : Generic (levyCol (supSeq d)), q ∈ H ∧
      ∀ Φ : ∀ A : ZModel.{u}, (Fin 0 → A) → Prop, UP Φ →
        (relP (InL (Rl V)) Φ ![] ↔ relP (InL (symReals H)) Φ ![]) := by
  obtain ⟨G, hG⟩ := exists_generic (towF (some omega) δ hδ.suits)
    (hd.selfGenSeq_mem_tow hδ.1.1.1 hdδ).1
  have hk : ∀ i (hi : i ∈ (omega : V)),
      ∃ k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits), IsFactor G k := fun i hi =>
    ⟨(hd.isGen_factor hdδ hG hi : IsGen (towF _ _ (hd.2.1 i hi).suits).P _ _).generic,
      fun _ => Iff.rfl⟩
  obtain ⟨J, hJ⟩ := exists_limitUF hd hk
  obtain ⟨π, hπ, -⟩ := exists_sameSeq_tower hδ G
  obtain ⟨E, hE⟩ := hπ.exists_endEmb hJ
  obtain ⟨H, E', hqH, hE', hR⟩ := exists_symReals_factor hd hδ hdδ hk hq
  have h1 : E (Rl J.Ult) = E' (symReals H) := SetModel.ext fun y =>
    (mem_emb_Rl_iff hd hk hJ fun n hn => map_nat_of_graph hE hn).trans (hR y).symm
  refine ⟨H, hqH, fun Φ hΦ => ?_⟩
  have h2 := up_j_iff (P := fun A c => relP (InL (Rl A)) Φ c)
    (UP.relP_inL hΦ (by prove_up) fun i => i.elim0) J ![]
  rw [show (fun i => J.j (![] i)) = ![] from Subsingleton.elim _ _] at h2
  refine h2.symm.trans ((relP_inL_iff_of_emb E (exists_ord_of_graph hE) hΦ _).trans ?_)
  rw [h1]
  refine (relP_inL_iff_of_emb E' (fun β hβ => ?_) hΦ _).symm
  obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd hβ
  exact ⟨_, hE' b⟩

/-- **Exercise 6.5** for the truths without parameters. A truth of `L(ℝ)` that fails in `L(ℝ*)` is
forced to fail by a condition of `Col(ω, <λ)`. This is a statement about the condition, which
transfers to a countable elementary submodel, where the condition belongs to a filter as in
`exists_relP_inL_iff`. -/
theorem relP_inL_symReals {V : Type u} [L.Structure V] [IsZFC V] {d δ : V} (hd : IsWoodinSeq d)
    (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ) (H : Generic (levyCol (supSeq d)))
    {Φ : ∀ A : ZModel.{u}, (Fin 0 → A) → Prop} (hΦ : UP Φ) (h : relP (InL (Rl V)) Φ ![]) :
    relP (InL (symReals H)) Φ ![] := by
  by_contra h1
  obtain ⟨F, hF, hF'⟩ := exists_forced (Φ := fun A R _ _ _ => ¬ relP (InL R) Φ ![])
    (UP.relP_inL hΦ (by prove_up) fun i => i.elim0).not
  obtain ⟨q, -, h2⟩ := ((hF' V (supSeq d) ∅ ∅ ∅).2 H).1 h1
  refine up_of_countable (n := 3) (P := fun A c => ((IsFn (c 0) omega ∧
    (∀ i, i ∈ (omega : A) → IsWoodin (app (c 0) i)) ∧
      ∀ i, i ∈ (omega : A) → app (c 0) i ∈ app (c 0) (succ i)) ∧ IsWoodin (c 1) ∧
        sUnion (ran (c 0)) ∈ c 1) ∧ relP (InL (Rl A)) Φ ![] ∧
          F A (c 2) (sUnion (ran (c 0))) ∅ ∅ ∅)
    (Q := fun _ _ => False) ?_ (by prove_up) (c := ![d, δ, q]) ⟨⟨hd, hδ, hdδ⟩, h, h2⟩ ?_
  · refine .and (by unfold IsWoodin; prove_up)
      ((UP.relP_inL hΦ (by prove_up) fun i => i.elim0).and ?_)
    exact hF.subst (t := ![fun _ c => c 2, fun _ c => sUnion (ran (c 0)), fun _ _ => ∅,
      fun _ _ => ∅, fun _ _ => ∅]) fun i => by fin_cases i <;> dsimp <;> prove_up
  · rintro S c hS ⟨⟨h3, h4, h5⟩, h6, h7⟩
    obtain ⟨H, hq, h8⟩ := exists_relP_inL_iff h3 h4 h5 ((hF' S _ _ _ _).1 _ h7)
    exact ((hF' S _ _ _ _).2 H).2 ⟨_, hq, h7⟩ ((h8 Φ hΦ).1 h6)

/-- **Exercise 6.5**: the models `L(ℝ)` and `L(ℝ*)` are elementarily equivalent. -/
theorem inL_elementarilyEquivalent_symReals {V : Type u} [L.Structure V] [IsZFC V] {d δ : V}
    (hd : IsWoodinSeq d) (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ)
    (H : Generic (levyCol (supSeq d))) :
    classSub (InL (Rl V)) ≅[L] classSub (InL (symReals H)) := by
  have key : ∀ (M : Type u) [L.Structure M] (φ : L.Sentence) (c : Fin 0 → M),
      BoundedFormula.Realize φ Empty.elim c ↔ M ⊨ φ := fun M _ φ c =>
    iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have h1 : ∀ φ : L.Sentence, classSub (InL (Rl V)) ⊨ φ → classSub (InL (symReals H)) ⊨ φ :=
      fun φ h => by
    have h2 := relP_inL_symReals hd hδ hdδ H
      (Φ := fun M c => BoundedFormula.Realize φ Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩
    rw [SetModel.relP_iff ![] fun i => i.elim0, SetModel.relP_iff ![] fun i => i.elim0] at h2
    exact (key _ φ _).1 (h2 ((key _ φ _).2 h))
  refine elementarilyEquivalent_iff.2 fun φ => ⟨h1 φ, fun h => ?_⟩
  by_contra h2
  exact (Sentence.realize_not _).1 (h1 φ.not ((Sentence.realize_not _).2 h2)) h

end Symmetric

end Larson2012
