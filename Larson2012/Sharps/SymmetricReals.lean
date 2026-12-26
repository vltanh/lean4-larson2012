module

public import Larson2012.Sharps.LimitModel
public import Larson2012.Sharps.ChainForcing
public import Larson2012.ChangModel.Defs
public import Larson2012.Wellfoundedness.Closure
public import SetModel.Reflection.SymmetricLevel

/-!
# Symmetric reals and the reals of the limit model

* `isSymReals_iff_symR`: a definition of the set of the symmetric reals of a filter for
  `Col(ω, <l)`, and `IsSymReals.mem_emb_iff`: the symmetric reals in a larger model.
* `isChain_woodinSeq`: the filters `G_i ⊆ ℚ_{<δ_i}` of Section 7 form a chain of extensions of `V`.
* `exists_sameReal_ult`: a generic ultrapower by `ℚ_{<δ}`, for a Woodin cardinal `δ`, has the same
  reals as the generic extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Symmetric

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {l : V}
  {H : Generic (levyCol l)}

theorem isImg_gen {ℙ : ForcingNotion V} (G : Generic ℙ) : IsImg G.chkEmb G G.gen := fun _ =>
  G.mem_gen

/-- The nice names in the definition of `IsSymReals`, as names for selected sets. -/
theorem forall_mem_iff_eq_ev {x : H.Ext} {α t : V} :
    (∀ u, u ∈ x ↔ ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP α ∧ u = H.chkEmb v) ↔
      x = ev (H.gen ∩ H.chkEmb (colP α)) (selN (H.chkEmb t)) := by
  have h1 : ∀ u, u ∈ ev (H.gen ∩ H.chkEmb (colP α)) (selN (H.chkEmb t)) ↔
      ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP α ∧ u = H.chkEmb v := fun u => by
    rw [mem_ev_selN]
    constructor
    · rintro ⟨p, hp, h3⟩
      obtain ⟨v, q, h4, rfl, rfl⟩ := H.chkEmb.opair_mem.1 h3
      obtain ⟨h5, h6⟩ := mem_inter.1 hp
      exact ⟨v, q, h4, H.chk_mem_gen.1 h5, H.chkEmb.mem_iff.1 h6, rfl⟩
    · rintro ⟨v, q, h3, hq, hqα, rfl⟩
      exact ⟨H.chkEmb q, mem_inter.2 ⟨H.chk_mem_gen.2 hq, H.chkEmb.mem_iff.2 hqα⟩, by
        rw [← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h3⟩
  exact ⟨fun h2 => ext fun u => (h2 u).trans (h1 u).symm, fun h2 => h2 ▸ h1⟩

/-- The set of the symmetric reals. -/
theorem isSymReals_symR (hl : IsOrd l) (H : Generic (levyCol l)) :
    IsSymReals H (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) := by
  intro x
  constructor
  · intro h1
    obtain ⟨h2, a, ha, t, ht, h3⟩ := (mem_sep (by prove_def)).1 h1
    obtain ⟨α, hα, rfl⟩ := H.chkEmb.mem_map.1 ha
    obtain ⟨t, -, rfl⟩ := H.chkEmb.mem_map.1 ht
    refine ⟨h2, α, t, hα, forall_mem_iff_eq_ev.2 ?_⟩
    rw [h3, vlN_eq, H.chkEmb.map_colP]
  · rintro ⟨h1, α, t, hα, h2⟩
    exact ((isImg_gen H).mem_symR hl).2 ⟨h1, α, hα, selN t, by
      rw [H.chkEmb.map_selN]; exact forall_mem_iff_eq_ev.1 h2⟩

theorem IsSymReals.eq_symR (hl : IsOrd l) {R : H.Ext} (hR : IsSymReals H R) :
    R = symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen :=
  ext fun x => (hR x).trans (isSymReals_symR hl H x).symm

/-- The symmetric reals are the reals of the models `V[H ∩ Col(ω, <α)]`, `α < l`, seen in a larger
model. -/
theorem IsSymReals.mem_emb_iff (hl : IsOrd l) {e : EndEmb V U} {S : U} (h : IsImg e H S)
    {R : H.Ext} (hR : IsSymReals H R) {y : U} : y ∈ h.emb R ↔
      y ∈ Rl U ∧ ∃ α, α ∈ l ∧ ∃ a, y = ev (S ∩ e (colP α)) (e a) := by
  have h1 : ∀ α a, h.emb (ev (H.gen ∩ H.chkEmb (colP α)) (H.chkEmb a)) =
      ev (S ∩ e (colP α)) (e a) := fun α a => by
    rw [h.emb.map_ev, h.emb.map_inter, h.emb_gen, h.emb_chk, h.emb_chk]
  rw [h.emb.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hR.eq_symR hl, (isImg_gen H).mem_symR hl] at hx
    obtain ⟨h2, α, hα, a, rfl⟩ := hx
    exact ⟨mem_Rl.2 (h.emb.isReal_iff.2 (mem_Rl.1 h2)), α, hα, a, h1 α a⟩
  · rintro ⟨h2, α, hα, a, rfl⟩
    refine ⟨_, ?_, (h1 α a).symm⟩
    rw [hR.eq_symR hl, (isImg_gen H).mem_symR hl]
    rw [← h1, mem_Rl, h.emb.isReal_iff] at h2
    exact ⟨mem_Rl.2 h2, α, hα, a, rfl⟩

end Symmetric

section Chain

variable {V : Type u} [L.Structure V] [IsZFC V] {d δ η : V}

/-- For a Woodin cardinal `δ`, the levels `V_η`, `η < δ`, are countable in the extensions by
`ℚ_{<δ}`. -/
theorem exists_enum_Vs_of_isWoodin (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) (hη : η ∈ δ) :
    ∃ c : G.Ext, ∀ x, x ∈ Vs η → ∃ n, n ∈ (omega : V) ∧ app c (G.chkEmb n) = G.chkEmb x := by
  obtain ⟨-, π, hπ, -⟩ := exercise3_13_closed hδ h.omega_mem G
  obtain ⟨β, hβ, f, hf⟩ := hδ.1.sizeLt_Vs hη
  have hβ' := G.chkEmb.mem_iff.2 hβ
  rw [← hπ.map_j_csucc hδ h.omega_mem] at hβ'
  obtain ⟨u, hu⟩ := hπ.trans _ _ hβ'
  rw [hu] at hβ'
  obtain ⟨g, hg⟩ := (leC_of_mem_j_csucc ((hπ.mem_iff _ _).1 hβ')).2
  rw [show (uf G).j omega = omega from
    (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf G) ![omega]).2 rfl] at hg
  have h1 : G.chkEmb (Vs η) ≼ᶜ (omega : G.Ext) := .trans
    ⟨G.chkEmb f, G.chkEmb.isInj_iff.2 hf⟩ ⟨π g, by
      rw [hu, ← hπ.emb.map_omega]; exact hπ.emb.isInj_iff.2 hg⟩
  obtain ⟨c, -, -, h2⟩ := exists_enum_omega ∅ h1
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨n, hn, h3⟩ := h2 _ (G.chkEmb.mem_iff.2 hx)
  obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
  exact ⟨n, hn', h3⟩

/-- **The chain of Section 7.** The images in `U` of the generic filters `G_i ⊆ ℚ_{<δ_i}` with
`G_i = G_{i+1} ∩ ℚ_{<δ_i}` form a chain of extensions of `V`. -/
theorem isChain_woodinSeq {U : Type u} [L.Structure U] [IsZF U] {e : EndEmb V U}
    (hd : IsWoodinSeq d) {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))) {g : U}
    (hg : ∀ i hi, IsImg e (G' i hi) (app g (e i)))
    (hG' : ∀ i hi b, b ∈ G' i hi ↔
      b ∈ G' (succ i) (succ_mem_omega hi) ∧ b ∈ tow (some omega) (app d i)) :
    IsChain e (supSeq d) g where
  small n hn := by
    obtain ⟨i, hi, rfl⟩ := e.exists_omega hn
    have h1 := (isLim_supSeq hd).2.2 _ (woodinSeq_mem_supSeq hd hi)
    have h2 : tow (some omega) (app d i) ∈ Vs (supSeq d) := by
      refine isTrans_mem_Vs (isLim_supSeq hd) (fun b hb => (mem_tow.1 hb).1)
        (Vs_mem_Vs (isLim_supSeq hd) (woodinSeq_mem_supSeq hd hi))
    refine ⟨_, h2, ?_, G' i hi, hg i hi⟩
    refine isTrans_mem_Vs (isLim_supSeq hd) (fun z hz => ?_) (prod_mem_Vs (isLim_supSeq hd) h2 h2)
    change z ∈ towerRel _ at hz
    rw [towerRel, mem_sep] at hz
    exact hz.1
  mono n hn := by
    obtain ⟨i, hi, rfl⟩ := e.exists_omega hn
    rw [← e.map_succ]
    have h1 := (hg _ (succ_mem_omega hi)).inExt_inter (tow (some omega) (app d i))
    rwa [show app g (e (succ i)) ∩ e (tow (some omega) (app d i)) = app g (e i) from
      ext fun x => by
        rw [mem_inter, hg i hi, hg _ (succ_mem_omega hi)]
        constructor
        · rintro ⟨⟨b, hb, rfl⟩, h2⟩
          exact ⟨b, (hG' i hi b).2 ⟨hb, e.mem_iff.1 h2⟩, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          obtain ⟨h2, h3⟩ := (hG' i hi b).1 hb
          exact ⟨⟨b, h2, rfl⟩, e.mem_iff.2 h3⟩] at h1
  ctbl η hη := by
    obtain ⟨i, hi, h1⟩ := (mem_supSeq_iff hd).1 hη
    obtain ⟨c, hc⟩ := exists_enum_Vs_of_isWoodin (hd.2.1 i hi) (G' i hi) h1
    obtain ⟨a, rfl⟩ := (G' i hi).val_surjective c
    refine ⟨e i, by rw [← e.map_omega]; exact e.mem_iff.2 hi, a, e.forall_mem.2 fun x hx => ?_⟩
    obtain ⟨n, hn, h2⟩ := hc x hx
    refine ⟨e n, by rw [← e.map_omega]; exact e.mem_iff.2 hn, ?_⟩
    rw [← (hg i hi).emb_val, ← (hg i hi).emb_chk n, ← (hg i hi).emb.map_app, h2, (hg i hi).emb_chk]

end Chain

section SameReal

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-- The collapse `M` of the ultrapower by `ℚ_{<δ}` has the reals of `V[G]`, because it is closed
under `ω`-sequences. -/
theorem exists_sameReal_ult (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) :
    (∀ r, r ∈ Rl G.Ext → ∃ u, SameReal G.chkEmb (uf G).j r u) ∧
      ∀ u, u ∈ Rl (uf G).Ult → ∃ r, SameReal G.chkEmb (uf G).j r u := by
  obtain ⟨-, π, hπ, -, h1, -⟩ := exercise3_13_closed hδ h.omega_mem G
  have h2 : ∀ k, k ∈ (omega : V) → π ((uf G).j k) = G.chkEmb k := fun k hk => by
    have h3 := (isOrd_omega (V := V)).1 k hk
    rw [j_eq_wf_of_subset_omega h3, hπ.map_wf (ord_mem_Vs h.lim (h.lim.1.trans hk h.omega_mem))]
  have h3 : ∀ u, u ∈ Rl (uf G).Ult → SameReal G.chkEmb (uf G).j (π u) u := fun u hu => by
    refine ⟨mem_Rl.2 (hπ.emb.isReal_iff.2 (mem_Rl.1 hu)), hu, fun k m hk hm => ?_⟩
    rw [← h2 k hk, ← h2 m hm, ← hπ.emb_apply, ← hπ.emb_apply, ← hπ.emb_apply, ← hπ.emb.map_app,
      hπ.emb.eq_iff]
  refine ⟨fun r hr => ?_, fun u hu => ⟨_, h3 u hu⟩⟩
  have hr' := mem_Rl.1 hr
  obtain ⟨u, rfl⟩ := h1 omega h.omega_mem r (by
      rw [G.chkEmb.map_omega]; exact hr'.isFn) fun y hy => by
    obtain ⟨x, hx⟩ := mem_ran.1 hy
    obtain ⟨m, hm, rfl⟩ := G.chkEmb.exists_omega (opair_mem_prod.1 (hr'.1 _ hx)).2
    exact ⟨_, (h2 m hm).symm⟩
  exact ⟨u, h3 u (mem_Rl.2 (hπ.emb.isReal_iff.1 hr'))⟩

/-- The relation `SameReal` is preserved by isomorphisms with transitive classes on the left and by
elementary embeddings on the right. -/
theorem SameReal.map {W W' M N : Type u} [L.Structure W] [IsZF W] [L.Structure W'] [IsZF W']
    [L.Structure M] [IsZF M] [L.Structure N] [IsZF N] {i : V → W} {i' : V → W'} {j : V → M}
    {j' : V → N} {r : W} {u : M} (h : SameReal i j r u) (E : EndEmb W W') (hE : ∀ x, E (i x) = i' x)
    (k : M ↪ₑ[L] N) (hk : ∀ x, k (j x) = j' x) : SameReal i' j' (E r) (k u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨mem_Rl.2 (E.isReal_iff.2 (mem_Rl.1 h1)),
    (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) k ![u]).2 h2, fun n m hn hm => ?_⟩
  rw [← hE, ← hE, ← E.map_app, E.eq_iff, h3 n m hn hm, ← hk, ← hk]
  exact (UP.map_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) k ![u, j n, j m]).symm

end SameReal

section Limit

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {d α : V}

/-- **The filter `H` of Section 7**, with a given condition in it: a partial order of `V[G]` adds a
`V`-generic filter `H` for `Col(ω, <λ)` such that the reals of `N` are the symmetric reals of `H`.
-/
theorem IsLimModel.exists_symmetric (hd : IsWoodinSeq d) {h : Suits none α}
    {G : Generic (towF none α h)} {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) {q : V} (hq : q ∈ colP (supSeq d)) :
    ∃ ℚ : ForcingNotion G.Ext, ∀ K : Generic ℚ,
      ∃ (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) (R : H.Ext),
        q ∈ H ∧ (∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧ IsSymReals H R ∧
        (∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') ∧
        ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r' := by
  have hL := isLim_supSeq hd
  let s : V := lam omega fun i => tow (some omega) (app d i)
  have hs : ∀ i, i ∈ (omega : V) → app s i = tow (some omega) (app d i) := fun i hi => app_lam hi
  let g : G.Ext := lam omega fun i => G.gen ∩ app (G.chkEmb s) i
  have hg : ∀ i hi, IsImg G.chkEmb (G' i hi) (app g (G.chkEmb i)) := fun i hi x => by
    rw [show app g (G.chkEmb i) = _ from app_lam (by
      rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hi), ← G.chkEmb.map_app, hs i hi,
      mem_inter, G.mem_gen]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h1⟩
      exact ⟨b, (hN.trace i hi b).2 ⟨hb, G.chkEmb.mem_iff.1 h1⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := (hN.trace i hi b).1 hb
      exact ⟨⟨b, h1, rfl⟩, G.chkEmb.mem_iff.2 h2⟩
  have hc : IsChain G.chkEmb (supSeq d) g := isChain_woodinSeq hd G' hg fun i hi b => by
    rw [hN.trace, hN.trace]
    exact ⟨fun h1 => ⟨⟨h1.1, tow_subset_tow (isOrd_woodinSeq hd (succ_mem_omega hi))
      (hd.2.2 i hi) b h1.2⟩, h1.2⟩, fun h1 => ⟨h1.1.1, h1.2⟩⟩
  obtain ⟨ℚ, hℚ⟩ := hc.exists_forcing hL (omega_mem_supSeq hd) (fun _ => sizeLt_Vs_supSeq hd) hq
  refine ⟨ℚ, fun K => ?_⟩
  obtain ⟨H, S, hS, hqH, h1⟩ := hℚ K
  have hR := isSymReals_symR hL.1 H
  have h2 : ∀ i hi, IsImg (K.chkEmb.comp G.chkEmb) (G' i hi) (K.chkEmb (app g (G.chkEmb i))) :=
    fun i hi u => by
      rw [K.chkEmb.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (hg i hi w).1 hw
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨_, (hg i hi _).2 ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨H, hS.emb, _, hqH, hS.emb_chk, hR, fun r hr => ?_, fun r' hr' => ?_⟩
  · obtain ⟨h3, h4⟩ := (hR.mem_emb_iff hL.1 hS).1 hr
    obtain ⟨n, hn, a, rfl⟩ := (h1 r).2 h4
    obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
    have h5 := (h2 i hi).emb_val a
    obtain ⟨u, hu⟩ := (exists_sameReal_ult (hd.2.1 i hi) (G' i hi)).1 ((G' i hi).val a)
      (mem_Rl.2 ((h2 i hi).emb.isReal_iff.1 (by rw [h5]; exact mem_Rl.1 h3)))
    exact ⟨k i hi u, h5 ▸ hu.map (h2 i hi).emb (h2 i hi).emb_chk (k i hi) (hN.comm i hi)⟩
  · obtain ⟨i, hi, u, rfl⟩ := hN.surj r'
    obtain ⟨x, hx⟩ := (exists_sameReal_ult (hd.2.1 i hi) (G' i hi)).2 u
      ((UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (k i hi) ![u]).1 hr')
    have h3 := hx.map (h2 i hi).emb (h2 i hi).emb_chk (k i hi) (hN.comm i hi)
    obtain ⟨a, rfl⟩ := (G' i hi).val_surjective x
    refine ⟨_, (hR.mem_emb_iff hL.1 hS).2 ⟨h3.1, (h1 _).1 ⟨G.chkEmb i, ?_, a, ?_⟩⟩, h3⟩
    · rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hi
    · exact (h2 i hi).emb_val a

end Limit

end Larson2012
