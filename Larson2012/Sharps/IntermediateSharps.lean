module

public import Larson2012.HomogeneousSets.IntermediateTruth
public import Larson2012.Sharps.GroundSymmetric
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.SymmetricReals

/-!
# The sharp of the reals in the models `V[r]`

Let `r` be a real of an extension `V[G]` by a small partial order. If in `V[r]` and in `V[G]` the
sharp of the reals agrees with the sharp of the symmetric reals after `Col(ω, <l)`, then `V[r]` and
`V[G]` have the same sentences with constants of `V[r]` in their sharps (`mem_sharp_subEmb_iff`).
One formula expresses in all models that a real codes an element of the sharp of the symmetric reals
(`exists_forcedCode_formula`). These are the ingredients of the hypotheses of the Tree Production
Lemma for the formulas of Section 8.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

/-- A real codes a sentence. -/
theorem decode_mem_sentences {V : Type u} [L.Structure V] [IsZF V] {u x : V} (hu : IsEnumHF u)
    (hx : x ∈ Rl V) : decode u x ∈ sentences (Rl V) := by
  have h1 := odd_mem hx
  refine opair_mem_prod.2 ⟨hu.1.app_mem (tg_mem hx), mem_FinSeq.2 ⟨_, tg_mem h1,
    (isFn_lam _).isFunc fun i hi => ?_⟩⟩
  rw [app_lam hi]
  have h2 := odd_mem (row_mem (odd_mem h1) (mem_omega_subset (tg_mem h1) i hi))
  by_cases h : tg (row i (odd (odd x))) = ∅
  · rw [cases_pos h]; exact mem_union.2 (.inr (tg_mem h2))
  · rw [cases_neg h]; exact mem_union.2 (.inl h2)

/-! ### The formulas -/

/-- One formula expresses `SymSharp l` in all countable models. -/
theorem exists_symSharp_formula : ∃ S : ∀ M : ZModel.{u}, M → Prop,
    (UP fun M (c : Fin 1 → M) => S M (c 0)) ∧
      ∀ (V : Type u) [L.Structure V] [IsZFC V] [Countable V] (l : V), S ⟨V⟩ l ↔ SymSharp l := by
  let Φ : ∀ M : ZModel.{u}, M → M → M → M → Prop := fun M R b s _ =>
    ¬ ∃ B', IsSharp R B' ∧ ∀ z, z ∈ s → (z ∈ b ↔ z ∈ B')
  have hΦ : UP fun M (c : Fin 4 → M) =>
      ¬ ∃ B', IsSharp (c 0) B' ∧ ∀ z, z ∈ c 2 → (z ∈ c 1 ↔ z ∈ B') := by prove_up
  obtain ⟨F, hF, hF'⟩ := exists_forced (Φ := Φ) hΦ
  refine ⟨fun M l => ∀ B, IsSharp (Rl M) B → ∀ q, ¬ F M q l B (sentences (Rl M)) ∅, ?_,
    fun V _ _ _ l => ?_⟩
  · refine .all (.imp (by prove_up) (.all (.not ?_)))
    refine (hF.subst (t := ![fun M (c : Fin 3 → M) => c 2, fun _ c => c 0, fun _ c => c 1,
      fun M _ => sentences (Rl M), fun _ _ => ∅]) fun i => ?_)
    fin_cases i <;> dsimp <;> prove_up
  · have key : ∀ (B : V) (H : Generic (levyCol l)),
        ¬ Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb B) (H.chkEmb (sentences (Rl V))) (H.chkEmb ∅) ↔
          SymSharpAt B H := fun B H => by
      refine not_not.trans (exists_congr fun B' => and_congr_right fun _ => ?_)
      rw [H.chkEmb.forall_mem]
      exact forall₂_congr fun z _ => by rw [H.chkEmb.mem_iff]
    refine ⟨fun h B hB H => (key B H).1 fun h1 => ?_, fun h B hB q hq => ?_⟩
    · obtain ⟨q, -, h2⟩ := ((hF' V l B (sentences (Rl V)) ∅).2 H).1 h1
      exact h B hB q h2
    · obtain ⟨H, hH⟩ := exists_generic (levyCol l) ((hF' V l B (sentences (Rl V)) ∅).1 q hq)
      exact (key B H).2 (h B hB H) (((hF' V l B (sentences (Rl V)) ∅).2 H).2 ⟨q, hH, hq⟩)

/-- An isomorphism preserves `SymSharp`. -/
theorem SymSharp.map {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W]
    [Countable V] [Countable W] {l : V} (h : SymSharp l) (E : EndEmb V W)
    (hE : Function.Surjective E) : SymSharp (E l) := by
  obtain ⟨S, hS, hS'⟩ := exists_symSharp_formula.{u}
  let f : V ≃[L] W := equivOfMem (Equiv.ofBijective E ⟨E.inj, hE⟩) fun x y => E.mem_iff
  exact (hS' W (E l)).1 ((UP.map_iff (P := fun M c => S M (c 0)) hS f.toElementaryEmbedding
    ![l]).2 ((hS' V l).2 h))

/-- One formula expresses in all countable models that the real `r` codes, by the enumeration `u`,
an element of the sharp of the symmetric reals after forcing with `Col(ω, <l)`. -/
theorem exists_forcedCode_formula : ∃ ψ : L.BoundedFormula Empty 2,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] [Countable V] (r l u : V),
      HoldsAt ψ r (opair l u) ↔ ∀ H : Generic (levyCol l),
        ∃ B, IsSharp (symReals H) B ∧ H.chkEmb r ∈ codeSet (H.chkEmb u) B := by
  let Φ : ∀ M : ZModel.{u}, M → M → M → M → Prop := fun M R r v _ =>
    ¬ ∃ B, IsSharp R B ∧ r ∈ codeSet v B
  have hΦ : UP fun M (c : Fin 4 → M) => ¬ ∃ B, IsSharp (c 0) B ∧ c 1 ∈ codeSet (c 2) B := by
    prove_up
  obtain ⟨F, hF, hF'⟩ := exists_forced (Φ := Φ) hΦ
  obtain ⟨ψ, hψ⟩ := exists_holdsAt
    (Z := fun M r c => ∀ q, ¬ F M q (pfst c) r (psnd c) ∅) (by
      refine .all (.not ?_)
      refine (hF.subst (t := ![fun M (c : Fin 3 → M) => c 2, fun _ c => pfst (c 1), fun _ c => c 0,
        fun M c => psnd (c 1), fun _ _ => ∅]) fun i => ?_)
      fin_cases i <;> dsimp <;> prove_up)
  refine ⟨ψ, fun V _ _ _ r l u => (hψ ⟨V⟩ r (opair l u)).trans ?_⟩
  simp only [pfst_opair, psnd_opair]
  refine ⟨fun h H => by_contra fun h1 => ?_, fun h q hq => ?_⟩
  · obtain ⟨q, -, h2⟩ := ((hF' V l r u ∅).2 H).1 h1
    exact h q h2
  · obtain ⟨H, hH⟩ := exists_generic (levyCol l) ((hF' V l r u ∅).1 q hq)
    exact ((hF' V l r u ∅).2 H).2 ⟨q, hH, hq⟩ (h H)

/-- If the sharp of the reals agrees with that of the symmetric reals, then a real codes an element
of the first if and only if this is forced for the second. -/
theorem forall_mem_codeSet_iff {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l B r u : V}
    (h : SymSharp l) (hB : IsSharp (Rl V) B) (hu : IsEnumHF u) (hr : r ∈ Rl V) :
    (∀ H : Generic (levyCol l), ∃ B, IsSharp (symReals H) B ∧
      H.chkEmb r ∈ codeSet (H.chkEmb u) B) ↔ decode u r ∈ B := by
  have key : ∀ (H : Generic (levyCol l)) (B' : H.Ext), H.chkEmb r ∈ codeSet (H.chkEmb u) B' ↔
      H.chkEmb (decode u r) ∈ B' := fun H B' => by
    rw [codeSet, mem_sep, H.chkEmb.map_decode, H.chkEmb.mem_Rl_iff, and_iff_right hr]
  constructor
  · intro h1
    obtain ⟨H, -⟩ := exists_generic (levyCol l) (p := ∅) (empty_mem_colP _)
    obtain ⟨B₁, h2, h3⟩ := h1 H
    obtain ⟨B₂, h4, h5⟩ := h B hB H
    obtain rfl := sec7_unique h2 h4
    exact (h5 _ (decode_mem_sentences hu hr)).2 ((key H _).1 h3)
  · intro h1 H
    obtain ⟨B', h2, h3⟩ := h B hB H
    exact ⟨B', h2, (key H B').2 ((h3 _ (decode_mem_sentences hu hr)).1 h1)⟩

/-- The set of the symmetric reals, in the form of `IsSymReals`. -/
theorem forall_symReals_iff {V : Type u} [L.Structure V] [IsZFC V] {l r u : V} (hl : IsOrd l) :
    (∀ H : Generic (levyCol l), ∃ B, IsSharp (symReals H) B ∧
      H.chkEmb r ∈ codeSet (H.chkEmb u) B) ↔
    ∀ H : Generic (levyCol l), ∃ R B, IsSymReals H R ∧ IsSharp R B ∧
      H.chkEmb r ∈ codeSet (H.chkEmb u) B := by
  refine forall_congr' fun H => ⟨fun ⟨B, h1, h2⟩ => ⟨_, B, isSymReals_symReals hl H, h1, h2⟩,
    fun ⟨R, B, h1, h2, h3⟩ => ⟨B, ?_, h3⟩⟩
  rwa [h1.eq_symReals hl] at h2

/-! ### The comparison of `V[r]` and `V[G]` -/

/-- The model `V[r]` is a transitive class of `V[G]`. -/
noncomputable def adjEmb {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V}
    (G : Generic ℙ) (r : G.Ext) : EndEmb (Adj G r) G.Ext :=
  classEmb fun _ _ ⟨α, hα, h⟩ hy => ⟨α, hα, h.mem hy⟩

section Subalgebra

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V} {l τ : V}

theorem subF_mem_Vs (hl : IsLim l) (hP : ℙ.P ∈ Vs l) :
    (subF ℙ τ).P ∈ Vs l ∧ (subF ℙ τ).R ∈ Vs l := by
  have h1 : (subF ℙ τ).P ∈ Vs l :=
    isTrans_mem_Vs hl (fun b hb => by
      obtain ⟨-, c, rfl⟩ := mem_subP.1 hb; exact mem_power.2 btSet_subset) (power_mem_Vs hl hP)
  exact ⟨h1, isTrans_mem_Vs hl (fun z hz => by
    replace hz : z ∈ subR ℙ τ := hz
    rw [subR, mem_sep] at hz; exact hz.1) (prod_mem_Vs hl h1 h1)⟩

/-- **The extension `V[G]` is a small extension of `V[r]`**, with the same subsets. -/
theorem exists_ext_subEmb (hl : IsLim l) (hP : ℙ.P ∈ Vs l) (G : Generic ℙ) (τ : V) :
    ∃ (𝕋 : ForcingNotion (subGen G τ).Ext) (K : Generic 𝕋) (E : EndEmb G.Ext K.Ext),
      𝕋.P ∈ Vs ((subGen G τ).chkEmb l) ∧ 𝕋.R ∈ Vs ((subGen G τ).chkEmb l) ∧
      Function.Surjective E ∧ ∀ x, E (subEmb G τ x) = K.chkEmb x := by
  let H := subGen G τ
  obtain ⟨𝕋, h1, K₀, h2⟩ := G.exists_quotient H (s := subGenS G τ) fun x => ⟨fun hx => by
    obtain ⟨b, -, rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hx).1
    exact ⟨b, (mem_subGenS G τ).1 hx, rfl⟩, by
    rintro ⟨q, hq, rfl⟩; exact (mem_subGenS G τ).2 hq⟩
  have hl' := H.chkEmb.isLim_iff.2 hl
  have h3 : 𝕋.P ∈ Vs (H.chkEmb l) := isTrans_mem_Vs hl' h1 ((chk_mem_Vs H hl.1).2 hP)
  let K : Generic (trimF 𝕋) := genTrim K₀
  have h4 : IsImg (K.chkEmb.comp H.chkEmb) G K.gen := fun x => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (h2 q).1 hq
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, (h2 _).2 ⟨p, hp, rfl⟩, rfl⟩
  have h5 : h4.emb (subGenS G τ) = K.chkEmb H.gen := h4.emb.eq_of fun x => by
    rw [K.chkEmb.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨b, hb, rfl⟩ := H.mem_gen.1 hw
      exact ⟨_, (mem_subGenS G τ).2 hb, (h4.emb_chk b).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨b, -, rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hw).1
      exact ⟨_, H.chk_mem_gen.2 ((mem_subGenS G τ).1 hw), h4.emb_chk b⟩
  have h6 : ∀ x, h4.emb (subEmb G τ x) = K.chkEmb x := fun x => by
    obtain ⟨a, rfl⟩ := H.val_surjective x
    rw [show subEmb G τ (H.val a) = ev (subGenS G τ) (G.chkEmb a) from Generic.evEmb_val _ _ a,
      h4.emb.map_ev, h5, h4.emb_chk, ← H.ev_gen, K.chkEmb.map_ev]
    rfl
  refine ⟨trimF 𝕋, K, h4.emb, h3, isTrans_mem_Vs hl' (fun z hz => (mem_inter.1 hz).2)
    (prod_mem_Vs hl' h3 h3), fun y => ?_, h6⟩
  obtain ⟨a, rfl⟩ := K.val_surjective y
  exact ⟨ev G.gen (subEmb G τ a), by rw [h4.emb.map_ev, h4.emb_gen, h6, K.ev_gen]⟩

/-- **The comparison of the sharps of `V[r]` and `V[G]`.** -/
theorem mem_sharp_subEmb_iff (hl : IsLimWoodin l) (hP : ℙ.P ∈ Vs l) (G : Generic ℙ)
    (h : SymSharp ((subGen G τ).chkEmb l)) (h' : SymSharp (G.chkEmb l)) {B : (subGen G τ).Ext}
    {B' : G.Ext} (hB : IsSharp (Rl (subGen G τ).Ext) B) (hB' : IsSharp (Rl G.Ext) B')
    {z : (subGen G τ).Ext} (hz : z ∈ sentences (Rl (subGen G τ).Ext)) :
    z ∈ B ↔ subEmb G τ z ∈ B' := by
  obtain ⟨h1, h2⟩ := subF_mem_Vs (τ := τ) hl.isLim hP
  obtain ⟨𝕋, K, E, h3, h4, h5, h6⟩ := exists_ext_subEmb hl.isLim hP G τ
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have : Countable (subGen G τ).Ext := inferInstanceAs (Countable (Quotient _))
  have : Countable K.Ext := inferInstanceAs (Countable (Quotient _))
  have h7 := h'.map E h5
  rw [← subEmb_chk, h6] at h7
  rw [mem_sharp_chk_iff (hl.chk _ h1 h2) h3 h4 K h h7 hB (E.isSharp_Rl_of_surjective h5 hB') hz,
    ← h6, E.mem_iff]

end Subalgebra

section Ultrapower

variable {V : Type u} [L.Structure V] [IsZFC V] {δ u B : V} {h : Suits (some omega) δ}

theorem towF_mem_Vs {β : V} (hβ : IsLim β) (hδ : δ ∈ β) :
    (towF (some omega) δ h).P ∈ Vs β ∧ (towF (some omega) δ h).R ∈ Vs β := by
  have h1 : tow (some omega) δ ∈ Vs β :=
    isTrans_mem_Vs hβ (fun a ha => (mem_tow.1 ha).1) (Vs_mem_Vs hβ hδ)
  refine ⟨h1, isTrans_mem_Vs hβ (fun z hz => ?_) (prod_mem_Vs hβ h1 h1)⟩
  replace hz : z ∈ towerRel (tow (some omega) δ) := hz
  rw [towerRel, mem_sep] at hz; exact hz.1

/-- The generic embedding `j : V → Ult(V, G)`, as an elementary embedding. -/
noncomputable def jElem (G : Generic (towF (some omega) δ h)) : V ↪ₑ[L] (uf G).Ult :=
  elemOf (uf G).j fun n φ x => up_j_iff (P := fun M (c : Fin n → M) => φ.Realize Empty.elim c)
    ⟨φ, fun _ _ => Iff.rfl⟩ (uf G) x

/-- The hereditarily finite sets are fixed by the generic embedding. -/
theorem emb_jElem_of_mem_Vs_omega {G : Generic (towF (some omega) δ h)} {π : (uf G).Ult → G.Ext}
    (hπ : IsCollOf G π) {x : V} (hx : x ∈ Vs (omega : V)) :
    hπ.emb (jElem G x) = G.chkEmb x := by
  refine (congrArg hπ.emb (j_eq_wf_of_mem_Vs_omega hx)).trans ?_
  exact hπ.map_wf (Vs_mono isOrd_omega h.lim.1 (h.lim.1.1 _ h.omega_mem) _ hx)

/-- **The sharp of the reals of the generic ultrapower** by `ℚ_{<δ}`, for a Woodin cardinal `δ`, is
that of `V[G]`: the collapse of the ultrapower is a transitive class of `V[G]` with the same reals
and all ordinals. -/
theorem mem_codeSet_ult_iff (hδ : IsWoodin δ) (G : Generic (towF (some omega) δ h))
    (hu : IsEnumHF u) (hB : IsSharp (Rl V) B) {B' : G.Ext} (hB' : IsSharp (Rl G.Ext) B') {r : G.Ext}
    {r' : (uf G).Ult} (hr : IsRealOf G r r') :
    (∃ B₁, IsSharp (Rl (uf G).Ult) B₁ ∧ r' ∈ codeSet ((uf G).j u) B₁) ↔
      decode (G.chkEmb u) r ∈ B' := by
  obtain ⟨π, hπ, -, -⟩ := exists_sameSeq_tower hδ G
  have hσ : ∀ x, x ∈ Vs (omega : V) → hπ.emb (jElem G x) = G.chkEmb x := fun _ =>
    emb_jElem_of_mem_Vs_omega hπ
  obtain ⟨h1, h2⟩ := exists_sameReal_ult hδ G
  have h3 : hπ.emb (Rl (uf G).Ult) = Rl G.Ext := by
    refine map_Rl_eq_of_sameReal (i := G.chkEmb) (j := jElem G) hσ h1
      fun r' hr' => ?_
    obtain ⟨r, h3⟩ := h2 r' hr'
    exact ⟨r, h3.1, h3⟩
  have h6 : hπ.emb ((uf G).j u) = G.chkEmb u :=
    map_enumHF_eq (i := G.chkEmb) (j := jElem G) hσ hu
  have h7 : hπ.emb r' = r := SameReal.map_eq (i := G.chkEmb) (j := jElem G) hσ hr
  have h4 : ∀ B₁, IsSharp (Rl (uf G).Ult) B₁ →
      (r' ∈ codeSet ((uf G).j u) B₁ ↔ decode (G.chkEmb u) r ∈ B') := fun B₁ hB₁ => by
    have h5 := sec7_unique (h3 ▸ hπ.emb.isSharp_map (fun _ hβ => hπ.exists_ord hβ) hB₁) hB'
    rw [← hπ.emb.mem_codeSet_iff, h5, h6, h7, codeSet, mem_sep, and_iff_right hr.1]
  refine ⟨fun ⟨B₁, h5, h6⟩ => (h4 B₁ h5).1 h6, fun h5 => ?_⟩
  have h8 := (up_j_iff (P := fun M c => IsSharp (Rl M) (c 0)) (by prove_up) (uf G) ![B]).2 hB
  exact ⟨_, h8, (h4 _ h8).2 h5⟩

end Ultrapower

end Larson2012
