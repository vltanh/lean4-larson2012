module

public import Larson2012.Sharps.SymmetricTransfer
public import SetModel.Forcing.NameRank
public import SetModel.Reflection.Setting

/-!
# Chains of filters over a small extension

Let `H` be a generic filter for `Col(ω, <l)`, where `l` is a strong limit. In a larger model in
which `l` has cofinality `ω`, the restrictions of `H` to `Col(ω, <α)`, for the terms `α` of a
cofinal sequence, form a chain of filters (`isChain_restrict`). A chain for `V` is a chain for each
extension `V[G]` by a poset in `V_l` such that `G` is in the extension by one of its filters
(`isChain_extend`). By the symmetric collapse of a chain, the reals that belong to the extensions by
the filters are the reals of a symmetric extension (`exists_symReals_of_isChain`), over `V` and over
`V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### The Levy collapse makes the ordinals below `l` countable -/

section Collapse

variable {V : Type u} [L.Structure V] [IsZF V] {l γ : V}

/-- A condition of `Col(ω, <l)` leaves a coordinate `(γ, i)`, `i ∈ ω`, undefined. -/
theorem exists_undefined_coordinate {p : V} (hp : p ∈ colP l) (γ : V) :
    ∃ i, i ∈ (omega : V) ∧ ∀ v, opair (opair γ i) v ∉ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, -⟩ := mem_colP.1 hp
  refine not_omega_leC_of_mem_fins h1 ?_
  let F : V → V := fun i => sUnion (sep p fun w => ∃ v, w = opair (opair γ i) v)
  have hF : ∀ i v, opair (opair γ i) v ∈ p → F i = opair (opair γ i) v := fun i v hv => by
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => mem_sUnion.2 ⟨_, (mem_sep).2
      ⟨hv, v, rfl⟩, hz⟩⟩
    obtain ⟨w, hw, hz⟩ := mem_sUnion.1 hz
    obtain ⟨hw, v', rfl⟩ := (mem_sep).1 hw
    rwa [h2 _ _ _ hv hw]
  refine ⟨lam omega F, (isFn_lam _).isFunc fun i hi => ?_, fun i j hi hj h => ?_⟩
  · obtain ⟨v, hv⟩ := hcon i hi
    rw [app_lam hi, hF i v hv]; exact hv
  · obtain ⟨v, hv⟩ := hcon i hi
    obtain ⟨w, hw⟩ := hcon j hj
    rw [app_lam hi, app_lam hj, hF i v hv, hF j w hw] at h
    exact (opair_inj.1 (opair_inj.1 h).1).2

/-- **An ordinal below `l` is countable in the extension by `Col(ω, <l)`.** -/
theorem levyCol_ctbl (hl : IsOrd l) (H : Generic (levyCol l)) (hγ : γ ∈ l) :
    H.chkEmb γ ≼ᶜ omega := by
  refine leC_of_surj_ord isOrd_omega (F := fun i => sUnion (sep (H.chkEmb γ) fun β =>
    ∃ p, p ∈ H.gen ∧ opair (opair (H.chkEmb γ) i) β ∈ p)) fun b hb => ?_
  obtain ⟨β, hβ, rfl⟩ := H.chkEmb.mem_map.1 hb
  obtain ⟨p, hp, i, hi, h1⟩ := H.meets'
      (D := fun p => ∃ i, i ∈ (omega : V) ∧ opair (opair γ i) β ∈ p) (by prove_def) fun q hq => by
    obtain ⟨i, hi, h1⟩ := exists_undefined_coordinate hq γ
    have h2 : opair (opair γ i) β ∈ q ∪ upair (opair (opair γ i) β) (opair (opair γ i) β) :=
      mem_union.2 (.inr (by simp))
    refine ⟨_, le_colR.2 ⟨mem_colP.2 ⟨insert_mem_fins (mem_colP.1 hq).1 (opair_mem_prod.2
      ⟨opair_mem_prod.2 ⟨hγ, hi⟩, hl.1 _ hγ _ hβ⟩), fun z v w hv hw => ?_, fun ξ n v hv => ?_⟩, hq,
        fun z hz => mem_union.2 (.inl hz)⟩, i, hi, h2⟩
    · have h3 : ∀ {z v}, opair z v ∈ q ∪ upair (opair (opair γ i) β) (opair (opair γ i) β) →
          opair z v ∈ q ∨ z = opair γ i ∧ v = β := fun h => by
        rw [mem_union, mem_upair, or_self, opair_inj] at h; exact h
      rcases h3 hv with h4 | ⟨rfl, rfl⟩ <;> rcases h3 hw with h5 | ⟨h5, h6⟩
      · exact (mem_colP.1 hq).2.1 _ _ _ h4 h5
      · exact (h1 _ (h5 ▸ h4)).elim
      · exact (h1 _ h5).elim
      · exact h6.symm
    · rw [mem_union, mem_upair, or_self, opair_inj, opair_inj] at hv
      rcases hv with hv | ⟨⟨rfl, -⟩, rfl⟩
      · exact (mem_colP.1 hq).2.2 _ _ _ hv
      · exact hβ
  refine ⟨H.chkEmb i, H.chkEmb.mem_omega_iff.2 hi, SetModel.ext fun z => ⟨fun hz => ?_,
    fun hz => mem_sUnion.2 ⟨_, (mem_sep).2 ⟨hb, _, H.chk_mem_gen.2 hp, ?_⟩, hz⟩⟩⟩
  · obtain ⟨w, hw, hz⟩ := mem_sUnion.1 hz
    obtain ⟨-, p', hp', h2⟩ := (mem_sep).1 hw
    obtain ⟨p', hp₂, rfl⟩ := H.mem_gen.1 hp'
    obtain ⟨z', β', h3, h4, rfl⟩ := H.chkEmb.opair_mem.1 h2
    rw [← H.chkEmb.map_opair] at h4
    obtain rfl := H.chkEmb.inj h4
    obtain ⟨r, hr, h5, h6⟩ := H.dir hp hp₂
    rwa [(mem_colP.1 (H.mem_P hr)).2.1 _ _ _ ((le_colR.1 h5).2.2 _ h1)
      ((le_colR.1 h6).2.2 _ h3)]
  · rw [← H.chkEmb.map_opair, ← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h1

end Collapse

/-! ### The chain of the restrictions of a filter on the Levy collapse -/

section Restrictions

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {e : EndEmb V U} {l : V}

/-- The restriction of a filter on `Col(ω, <l)` to `Col(ω, <α)`, seen in a larger model. -/
theorem exists_isImg_restrict (hl : IsOrd l) {H : Generic (levyCol l)} {S : U} (h : IsImg e H S)
    {α : V} (hα : α ∈ l) : ∃ k : Generic (levyCol α), (∀ q, q ∈ k ↔ q ∈ H ∧ q ∈ colP α) ∧
      IsImg e k (S ∩ e (colP α)) := by
  obtain ⟨k, hk⟩ := H.exists_restrict_levyCol hl hα
  refine ⟨k, hk, fun u => ?_⟩
  rw [mem_inter, h u]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h3⟩; exact ⟨q, (hk q).2 ⟨hq, e.mem_iff.1 h3⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, ((hk q).1 hq).1, rfl⟩, e.mem_iff.2 ((hk q).1 hq).2⟩

/-- The extensions by the restrictions of a filter on `Col(ω, <l)` increase. -/
theorem inExt_restrict (hl : IsOrd l) {H : Generic (levyCol l)} {S : U} (h : IsImg e H S)
    {α β : V} (hβ : β ∈ l) (hαβ : α ⊆ β) :
    InExt e (S ∩ e (colP β)) (S ∩ e (colP α)) := by
  obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl h hβ
  have h1 := hk.inExt_inter (colP α)
  rwa [show S ∩ e (colP β) ∩ e (colP α) = S ∩ e (colP α) from SetModel.ext fun u => by
    rw [mem_inter, mem_inter, mem_inter, and_assoc]
    exact and_congr_right fun _ => ⟨fun h => h.2, fun h =>
      ⟨e.subset_iff.2 (colP_mono hαβ) _ h, h⟩⟩] at h1

theorem levyCol_mem_Vs (hl : IsLim l) (hω : omega ∈ l) {α : V} (hα : α ∈ l) :
    (levyCol α).P ∈ Vs l ∧ (levyCol α).R ∈ Vs l := by
  have h := colP_mem_Vs hl hω hα
  refine ⟨h, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h h)⟩
  change z ∈ colR α at hz
  rw [colR, mem_sep] at hz; exact hz.1

/-- **The restrictions of a filter on `Col(ω, <l)` form a chain**, for each increasing sequence of
type `ω` of a larger model that is cofinal in `l`. -/
theorem isChain_restrict (hl : IsLim l) (hω : omega ∈ l) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l)
    {H : Generic (levyCol l)} {S d : U} (h : IsImg e H S) (hd : IsFunc d omega (e l))
    (hd₁ : ∀ n, n ∈ (omega : U) → app d n ⊆ app d (succ n))
    (hd₂ : ∀ ξ, ξ ∈ e l → ∃ n, n ∈ (omega : U) ∧ ξ ∈ app d n) :
    IsChain e l (lam omega fun n => S ∩ colP (app d n)) := by
  have h1 : ∀ n, n ∈ (omega : U) → ∃ α, α ∈ l ∧ app d n = e α ∧
      app (lam omega fun n => S ∩ colP (app d n)) n = S ∩ e (colP α) := fun n hn => by
    obtain ⟨α, hα, h2⟩ := e.mem_map.1 (hd.app_mem hn)
    exact ⟨α, hα, h2, by rw [app_lam hn, h2, e.map_colP]⟩
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩
  · obtain ⟨α, hα, -, h2⟩ := h1 n hn
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl.1 h hα
    have h3 := levyCol_mem_Vs hl hω hα
    exact ⟨levyCol α, h3.1, h3.2, k, h2 ▸ hk⟩
  · obtain ⟨α, hα, h2, h3⟩ := h1 n hn
    obtain ⟨β, hβ, h4, h5⟩ := h1 _ (succ_mem_omega hn)
    rw [h3, h5]
    exact inExt_restrict hl.1 h hβ (e.subset_iff.1 (h2 ▸ h4 ▸ hd₁ n hn))
  · obtain ⟨γ, f, hγ, hf⟩ := exists_enum_ord hl hs (Vs_mem_Vs hl hη)
    obtain ⟨n, hn, h2⟩ := hd₂ _ (e.mem_iff.2 hγ)
    obtain ⟨α, hα, h3, h4⟩ := h1 n hn
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl.1 h hα
    obtain ⟨F, -, -, hF⟩ :=
      exists_enum_omega ∅ (levyCol_ctbl (hl.1.mem hα) k (e.mem_iff.1 (h3 ▸ h2)))
    obtain ⟨a, ha⟩ := k.val_surjective (lam omega fun i => app (k.chkEmb f) (app F i))
    refine ⟨n, hn, a, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := hf x hx'
    obtain ⟨i, hi, h5⟩ := hF _ (k.chkEmb.mem_iff.2 hv)
    refine ⟨hk.emb i, hk.emb.mem_omega_iff.2 hi, ?_⟩
    rw [h4, ← hk.emb_val, ha, ← hk.emb.map_app, app_lam hi, h5, ← k.chkEmb.map_app, hk.emb_chk]

end Restrictions

/-! ### Chains over a small extension -/

section Extend

variable {V : Type u} [L.Structure V] [IsZF V]

/-- A forcing notion with the relation restricted to the set of conditions. -/
noncomputable def trimF (ℙ : ForcingNotion V) : ForcingNotion V :=
  have h : ∀ {q p}, Le ℙ.P (ℙ.R ∩ prod ℙ.P ℙ.P) q p ↔ Le ℙ.P ℙ.R q p := fun {_ _} =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (mem_inter.1 h3).1⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, mem_inter.2 ⟨h3, opair_mem_prod.2 ⟨h1, h2⟩⟩⟩⟩
  { P := ℙ.P
    R := ℙ.R ∩ prod ℙ.P ℙ.P
    isPoset := ⟨ℙ.isPoset.1, fun p hp => h.2 (ℙ.isPoset.2.1 p hp), fun p q r h1 h2 =>
      h.2 (ℙ.isPoset.2.2 p q r (h.1 h1) (h.1 h2))⟩ }

theorem le_trimF {ℙ : ForcingNotion V} {q p : V} :
    Le (trimF ℙ).P (trimF ℙ).R q p ↔ Le ℙ.P ℙ.R q p :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (mem_inter.1 h3).1⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, mem_inter.2 ⟨h3, opair_mem_prod.2 ⟨h1, h2⟩⟩⟩⟩

/-- A generic filter for `ℙ` as a generic filter for `trimF ℙ`. -/
def genTrim {ℙ : ForcingNotion V} (G : Generic ℙ) : Generic (trimF ℙ) where
  carrier := G.carrier
  mem_P h := G.mem_P h
  up hp h := G.up hp (le_trimF.1 h)
  dir hp hq := let ⟨r, hr, h1, h2⟩ := G.dir hp hq; ⟨r, hr, le_trimF.2 h1, le_trimF.2 h2⟩
  meets D hD := G.meets D fun p hp => let ⟨d, hd, h⟩ := hD p hp; ⟨d, hd, le_trimF.1 h⟩

theorem chk_mem_Vs {ℙ : ForcingNotion V} (G : Generic ℙ) {l x : V} (hl : IsOrd l) :
    G.chkEmb x ∈ Vs (G.chkEmb l) ↔ x ∈ Vs l := by
  rw [mem_Vs (G.chkEmb.isOrd_iff.2 hl), mem_Vs hl, ← G.chkEmb.map_rk, G.chkEmb.mem_iff]

end Extend

section Extend

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] [Countable V]
  {e : EndEmb V U} {l : V} {g : U}

omit [IsZFC U] [Countable V] in
theorem isImg_emb_gen [IsZF U] {ℙ : ForcingNotion V} {G : Generic ℙ} {E : EndEmb G.Ext U}
    (hE : ∀ a, E (G.chkEmb a) = e a) : IsImg e G (E G.gen) := fun u => by
  rw [E.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
    exact ⟨p, hp, hE p⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, G.chk_mem_gen.2 hp, (hE p).symm⟩

/-- **A chain over a small extension.** Let `g` be a chain for `l` and let `G` be a `V`-generic
filter for a poset in `V_l` that belongs to the extension of `V` by one of the filters of the chain.
From this filter on, the chain is a chain over `V[G]`, and it gives the same sets. -/
theorem isChain_extend (h : IsChain e l g) (hl : IsLim l)
    (hreg : ∀ α, α ∈ l → ∃ μ, μ ∈ l ∧ α ∈ μ ∧ IsReg μ) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l)
    (G : Generic ℙ) (E : EndEmb G.Ext U) (hE : ∀ a, E (G.chkEmb a) = e a) {m : U}
    (hm : m ∈ (omega : U)) (hG : InExt e (app g m) (E G.gen)) :
    ∃ g', IsChain E (G.chkEmb l) g' ∧ ∀ y, (∃ n, n ∈ (omega : U) ∧ InExt E (app g' n) y) ↔
      ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) y := by
  have hω : ∀ {n : U}, n ∈ (omega : U) → m ∪ n ∈ (omega : U) := fun hn =>
    isOrd_omega.union_mem hm hn
  have hg : ∀ n, n ∈ (omega : U) → app (lam omega fun n => app g (m ∪ n)) n = app g (m ∪ n) :=
    fun n hn => app_lam hn
  have hsm : ∀ N, N ∈ (omega : U) → m ⊆ N → ∃ ℚ : ForcingNotion V, ℚ.P ∈ Vs l ∧
      ∃ (k : Generic ℚ) (hk : IsImg e k (app g N)) (s : k.Ext), hk.emb s = E G.gen := by
    intro N hN hmN
    obtain ⟨ℚ, hℚ, -, k, hk⟩ := h.small N hN
    obtain ⟨s, hs⟩ := (IsImg.inExt_iff hk).1 (IsImg.trans hk (h.inExt hl.1 hm hN hmN) hG)
    exact ⟨ℚ, hℚ, k, hk, s, hs.symm⟩
  have hval : ∀ a, E (G.val a) = ev (E G.gen) (e a) := fun a => by
    rw [← G.ev_gen, E.map_ev, hE]
  refine ⟨lam omega fun n => app g (m ∪ n), ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩,
    fun y => ⟨fun ⟨n, hn, a, h1⟩ => ?_, fun ⟨n, hn, h1⟩ => ?_⟩⟩
  · obtain ⟨ℚ, hℚ, k, hk, s, hs⟩ := hsm _ (hω hn) fun z hz => mem_union.2 (.inl hz)
    obtain ⟨𝕋, h𝕋, G', hG'⟩ := k.exists_quotient G (hk.pull (hs ▸ isImg_emb_gen hE))
    have h1 : 𝕋.P ∈ Vs (G.chkEmb l) := isTrans_mem_Vs (G.chkEmb.isLim_iff.2 hl) h𝕋
      ((chk_mem_Vs G hl.1).2 hℚ)
    refine ⟨trimF 𝕋, h1, isTrans_mem_Vs (G.chkEmb.isLim_iff.2 hl) (fun z hz => (mem_inter.1 hz).2)
      (prod_mem_Vs (G.chkEmb.isLim_iff.2 hl) h1 h1), genTrim G', fun x => ?_⟩
    rw [hg n hn, hk x]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, (hG' _).2 ⟨p, hp, rfl⟩, (hE p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hG' q).1 hq
      exact ⟨p, hp, hE p⟩
  · rw [hg n hn, hg _ (succ_mem_omega hn)]
    obtain ⟨a, ha⟩ := h.inExt hl.1 (hω hn) (hω (succ_mem_omega hn)) fun z hz =>
      mem_union.2 ((mem_union.1 hz).imp id fun h => mem_succ.2 (.inl h))
    exact ⟨G.chkEmb a, by rw [hE]; exact ha⟩
  · obtain ⟨η, hη', rfl⟩ := G.chkEmb.mem_map.1 hη
    replace hη := hη'
    obtain ⟨μ, hμ, h1, hμr⟩ := hreg _ (hl.1.union_mem ((mem_Vs hl.1).1 hP) hη)
    have hμO := hl.1.mem hμ
    have hημ : η ∈ μ :=
      (hl.1.mem hη).mem_of_subset_of_mem hμO (fun z hz => mem_union.2 (.inr hz)) h1
    have hPμ : ℙ.P ∈ Vs μ := (mem_Vs hμO).2
      ((isOrd_rk _).mem_of_subset_of_mem hμO (fun z hz => mem_union.2 (.inl hz)) h1)
    obtain ⟨n, hn, a, ha⟩ := h.ctbl μ hμ
    obtain ⟨ℚ, -, k, hk, s, hs⟩ := hsm _ (hω hn) fun z hz => mem_union.2 (.inl hz)
    obtain ⟨F, hF⟩ := (IsImg.inExt_iff hk).1 (IsImg.trans hk (h.inExt hl.1 hn (hω hn) fun z hz =>
      mem_union.2 (.inr hz)) ⟨a, rfl⟩)
    obtain ⟨b, hb⟩ := k.val_surjective (lam omega fun i => ev s (app F i))
    refine ⟨n, hn, G.chkEmb b, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hx
    obtain ⟨c, hc, rfl⟩ := G.exists_mem_nmL (hl.1.mem hη) hy
    obtain ⟨i, hi, h2⟩ := ha (e c)
      (e.mem_iff.2 (isTrans_Vs hμO _ (nmL_mem hμr hPμ hημ) _ hc))
    obtain ⟨i, hi', rfl⟩ := hk.emb.exists_omega hi
    refine ⟨_, hi, ?_⟩
    rw [hg n hn, hE, ← hk.emb_val, hb, ← hk.emb.map_app, app_lam hi', hk.emb.map_ev, hs,
      hk.emb.map_app, ← hF, h2, hval]
  · rw [hg n hn] at h1
    obtain ⟨ℚ, -, k, hk, s, hs⟩ := hsm _ (hω hn) fun z hz => mem_union.2 (.inl hz)
    obtain ⟨a, rfl⟩ := G.val_surjective a
    refine ⟨_, hω hn, (IsImg.inExt_iff hk).2 ⟨ev k.gen (ev s (k.chkEmb a)), ?_⟩⟩
    rw [h1, hval, hk.emb.map_ev, hk.emb.map_ev, hs, hk.emb_gen, hk.emb_chk]
  · obtain ⟨ℚ, -, k, hk, -⟩ := hsm _ (hω hn) fun z hz => mem_union.2 (.inl hz)
    obtain ⟨a, ha⟩ := IsImg.trans hk (h.inExt hl.1 hn (hω hn) fun z hz =>
      mem_union.2 (.inr hz)) h1
    exact ⟨n, hn, G.chkEmb a, by rw [hg n hn, hE]; exact ha⟩

/-! ### The reals of a chain -/

omit [IsZFC U] [Countable V] in
/-- The reals of the symmetric extension are the reals that belong to the extension by a
restriction of the filter, seen in a larger model. -/
theorem mem_emb_symReals [IsZF U] (hl : IsOrd l) {H : Generic (levyCol l)} {E : EndEmb H.Ext U}
    (hE : ∀ a, E (H.chkEmb a) = e a) {y : U} : y ∈ E (symReals H) ↔
      y ∈ Rl U ∧ ∃ α, α ∈ l ∧ InExt e (E H.gen ∩ e (colP α)) y := by
  refine Iff.trans (iff_of_eq (congrArg (y ∈ ·) ?_)) ((isImg_emb_gen hE).mem_symR hl)
  rw [symReals, E.map_symR, hE, hE]

/-- **The symmetric collapse of a chain.** There is a `V`-generic filter for `Col(ω, <l)` that
contains a given condition, such that the reals of the symmetric extension are the reals in the
extensions of `V` by the filters of the chain. -/
theorem exists_symReals_of_isChain (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l)
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) (hD : e (power (colP l)) ≼ᶜ omega) {q : V}
    (hq : q ∈ colP l) : ∃ (H : Generic (levyCol l)) (E : EndEmb H.Ext U), q ∈ H ∧
      (∀ a, E (H.chkEmb a) = e a) ∧ ∀ y, y ∈ E (symReals H) ↔
        y ∈ Rl U ∧ ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) y := by
  obtain ⟨H, S, hS, hqH, h1⟩ := h.exists_collapse hl hω hs hD hq
  have hS' : IsImg e H S := hS
  refine ⟨H, hS'.emb, hqH, hS'.emb_chk, fun y => ?_⟩
  rw [mem_emb_symReals hl.1 hS'.emb_chk, hS'.emb_gen]
  exact and_congr_right fun _ => (h1 y).symm

end Extend

end Larson2012
