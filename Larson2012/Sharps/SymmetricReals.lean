module

public import Larson2012.Sharps.LimitModel
public import Larson2012.Sharps.ChainForcing
public import Larson2012.ChangModel.SymmetricReals
public import Larson2012.Wellfoundedness.Closure
public import SetModel.Reflection.SymmetricLevel

/-!
# Symmetric reals and the reals of the limit model

* `IsSymReals.mem_emb_iff`: the symmetric reals of a filter for `Col(ω, <l)`, seen in a larger
  model.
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

theorem IsSymReals.eq_symReals (hl : IsOrd l) {R : H.Ext} (hR : IsSymReals H R) : R = symReals H :=
  ext fun x => (hR x).trans (isSymReals_symReals hl H x).symm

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
    rw [hR.eq_symReals hl, symReals, H.isImg_gen.mem_symR hl] at hx
    obtain ⟨h2, α, hα, a, rfl⟩ := hx
    exact ⟨mem_Rl.2 (h.emb.isReal_iff.2 (mem_Rl.1 h2)), α, hα, a, h1 α a⟩
  · rintro ⟨h2, α, hα, a, rfl⟩
    refine ⟨_, ?_, (h1 α a).symm⟩
    rw [hR.eq_symReals hl, symReals, H.isImg_gen.mem_symR hl]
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
  obtain ⟨c, -, -, h2⟩ := exists_enum_omega ∅
    (leC_omega_tower hδ G (Vs_mem_Vs hδ.1.1.1 hη))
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
    have h1 := hd.isLim_supSeq.1.2.2 _ (hd.isLim_supSeq.2 _ hi)
    have h2 : tow (some omega) (app d i) ∈ Vs (supSeq d) := by
      refine isTrans_mem_Vs hd.isLim_supSeq.1 (fun b hb => (mem_tow.1 hb).1)
        (Vs_mem_Vs hd.isLim_supSeq.1 (hd.isLim_supSeq.2 _ hi))
    refine ⟨_, h2, ?_, G' i hi, hg i hi⟩
    refine isTrans_mem_Vs hd.isLim_supSeq.1 (fun z hz => ?_) (prod_mem_Vs hd.isLim_supSeq.1 h2 h2)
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
    obtain ⟨i, hi, h1⟩ := hd.mem_supSeq.1 hη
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

/-- **The filter `H` of Section 7**, with a given condition `q` in it. The conditions of the partial
order of `V[G]` are the pairs `(α, h)` for which `α < λ` and `h` is a `V`-generic filter for
`Col(ω, <α)` that belongs to some `V[G_i]` and is compatible with `q`, ordered by extension. The
union `H` of the filters in a generic filter is `V`-generic for `Col(ω, <λ)`, and the reals of `N`
are the symmetric reals of `H`. -/
theorem IsLimModel.exists_symmetric (hd : IsWoodinSeq d) {h : Suits none α}
    {G : Generic (towF none α h)} {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) {q : V} (hq : q ∈ colP (supSeq d)) :
    ∃ ℚ : ForcingNotion G.Ext, (∀ z, z ∈ ℚ.P ↔ ∃ α, α ∈ supSeq d ∧ ∃ (f : Generic (levyCol α))
        (s : G.Ext), z = opair (G.chkEmb α) s ∧ IsImg G.chkEmb f s ∧ q ∩ colS α ∈ f ∧
          ∃ i hi g, IsImg G.chkEmb (G' i hi) g ∧ InExt G.chkEmb g s) ∧
      (∀ z z', Le ℚ.P ℚ.R z' z ↔
        z' ∈ ℚ.P ∧ z ∈ ℚ.P ∧ pfst z ⊆ pfst z' ∧ psnd z ⊆ psnd z') ∧
      ∀ K : Generic ℚ, ∃ (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) (R : H.Ext),
        q ∈ H ∧ (∀ p, p ∈ H ↔ ∃ z, z ∈ K ∧ G.chkEmb p ∈ psnd z) ∧
        (∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧ IsSymReals H R ∧
        (∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') ∧
        ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r' := by
  have hL := hd.isLim_supSeq.1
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
  obtain ⟨ℚ, hP, hQ, hℚ⟩ := hc.exists_forcing hL hd.omega_mem_supSeq
    (fun _ => sizeLt_Vs_of_sup hd.2.1 fun _ => hd.mem_supSeq) hq
  refine ⟨ℚ, fun z => ?_, fun z z' => by rw [hP, hQ]; exact le_chainR, fun K => ?_⟩
  · rw [hP, mem_chainP hc hL.1]
    refine exists_congr fun α => and_congr_right fun _ => exists₂_congr fun f s =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨n, hn, h1⟩
      obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
      exact ⟨i, hi, _, hg i hi, h1⟩
    · rintro ⟨i, hi, x, hx, h1⟩
      obtain rfl : x = app g (G.chkEmb i) := ext fun u => (hx u).trans (hg i hi u).symm
      exact ⟨_, G.chkEmb.map_omega ▸ G.chkEmb.mem_iff.2 hi, h1⟩
  obtain ⟨H, S, hS, hqH, hHK, h1⟩ := hℚ K
  have hR := isSymReals_symReals hL.1 H
  have h2 : ∀ i hi, IsImg (K.chkEmb.comp G.chkEmb) (G' i hi) (K.chkEmb (app g (G.chkEmb i))) :=
    fun i hi u => by
      rw [K.chkEmb.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (hg i hi w).1 hw
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨_, (hg i hi _).2 ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨H, hS.emb, _, hqH, hHK, hS.emb_chk, hR, fun r hr => ?_, fun r' hr' => ?_⟩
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
