module

public import Larson2012.Sharps.ChainExtensions
public import Larson2012.Sharps.SmallForcingWoodin
public import SetModel.Determinacy.DependentChoice
public import SetModel.SetTheory.RankAlgebra

/-!
# Reflection of the reals of a symmetric extension

Let `l` be a regular limit of Woodin cardinals. A property of the set of the reals of the symmetric
extension by `Col(ω, <l)` and of an ordinal that is absolute between a model and its end extensions
reflects to a smaller limit `l'` of Woodin cardinals (`AbsProp.reflect`).

The proof takes an elementary submodel `M` of the universe such that `M ∩ l = l' ∈ l` and
`V_{l'} ⊆ M` (`IsInacc.exists_elementary`). The collapse of `M` sends `l` to `l'` and does not move
the elements of `V_{l'}`. A generic filter for `Col(ω, <l')` is generic over the collapse of `M`,
and it gives the same symmetric reals over the collapse and over the universe, because the reals in
the extensions by `Col(ω, <α)`, `α < l'`, have names in `V_{l'}` (`exists_symReals_pull`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Elementary submodels with a transitive trace -/

/-- A finite subset of `V_C`, for a limit ordinal `C`, is a subset of `V_ξ` for some `ξ < C`. -/
theorem exists_subset_Vs_of_fins {V : Type u} [L.Structure V] [IsZF V] {C t : V} (hC : IsLim C)
    (ht : t ∈ fins (Vs C)) : ∃ ξ, ξ ∈ C ∧ t ⊆ Vs ξ := by
  refine fins_induction (P := fun t => ∃ ξ, ξ ∈ C ∧ t ⊆ Vs ξ) ?_ (fun s x _ hx ih => ?_) ht
  · obtain ⟨ξ, hξ⟩ := hC.2.1
    exact ⟨ξ, hξ, fun z hz => (notMem_empty z hz).elim⟩
  · obtain ⟨ξ, hξ, h⟩ := ih
    have hx := (mem_Vs hC.1).1 hx
    have hO := hC.1.union_mem hξ (hC.2.2 _ hx)
    refine ⟨_, hO, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact Vs_mono (hC.1.mem hξ) (hC.1.mem hO) (fun w hw => mem_union.2 (.inl hw)) z (h z hz)
    · obtain rfl : z = x := by simpa using hz
      exact (mem_Vs (hC.1.mem hO)).2 (mem_union.2 (.inr (mem_succ.2 (.inr rfl))))

/-- **Elementary submodels with a transitive trace.** For an inaccessible cardinal `δ` there is an
elementary submodel of the universe, whose elements form a set `m`, such that `m ∩ δ` is a limit
ordinal `C ∈ δ` and `V_C ⊆ m`. -/
theorem _root_.SetModel.IsInacc.exists_elementary {V : Type u} [L.Structure V] [IsZFC V]
    {δ Θ : V} (hδ : IsInacc δ) (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hδΘ : δ ∈ Θ) :
    ∃ (M : L.ElementarySubstructure V) (m C : V), (∀ x, x ∈ m ↔ x ∈ M) ∧ δ ∈ M ∧ IsLim C ∧
      C ∈ δ ∧ m ∩ δ = C ∧ Vs C ⊆ m := by
  have hs := hδ.smallCard
  have hδO := hs.isOrd
  have hδV : δ ∈ Vs Θ := ord_mem_Vs hΘ hδΘ
  obtain ⟨l, g, -, -, hB⟩ := exists_isAlg_mem (Vs Θ)
  have hVB : Vs Θ ⊆ Vs l := fun x hx => hB.trans _ hB.const_mem x hx
  have hVδ : ∀ {ξ}, ξ ∈ δ → Vs ξ ⊆ Vs Θ := fun {ξ} hξ =>
    Vs_mono (hδO.mem hξ) hΘ.1 (hΘ.1.1 _ (hΘ.1.trans hξ hδΘ))
  let X : V → V := fun ξ => Hull (Vs l) g (Vs Θ) (Vs ξ ∪ upair δ δ)
  have hS : upair δ δ ⊆ Vs l := fun z hz => by
    obtain rfl : z = δ := by simpa using hz
    exact hVB _ hδV
  have hS0 : ∃ y, y ∈ upair δ δ := ⟨δ, by simp⟩
  have hsub : ∀ {ξ}, ξ ∈ δ → Vs ξ ∪ upair δ δ ⊆ Vs l := fun hξ z hz =>
    (mem_union.1 hz).elim (fun h => hVB z (hVδ hξ z h)) (hS z)
  have h0 : ∀ x : V, ∃ y, y ∈ x ∪ upair δ δ := fun x => ⟨δ, by simp⟩
  -- a closure point of the traces of the hulls
  obtain ⟨C, hCδ, hC, hCX⟩ := hδ.exists_closed_lim (θ := fun ξ => bigU (X ξ ∩ δ) succ)
    (by prove_def) fun ξ hξ => hs.sup_mem (F := fun x => x) (SmallCard.subset
      (fun z hz => (mem_inter.1 hz).1) (sizeLt_Hull hs (hs.union (hδ.sizeLt_Vs hξ)
        (hs.singleton _)))) (by prove_def) fun x hx => (mem_inter.1 hx).2
  have hX := isElem_Hull hB (hsub hCδ) (h0 _)
  let M := (isElem_iff.1 hX).elementary hB .const hr
  have hXC : ∀ z, z ∈ Vs C → z ∈ X C := fun z hz => subset_Hull z (mem_union.2 (.inl hz))
  refine ⟨M, X C ∩ Vs Θ, C, fun x => mem_inter, ⟨subset_Hull δ (by simp), hδV⟩, hC, hCδ,
    SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩,
    fun z hz => mem_inter.2 ⟨hXC z hz, hVδ hCδ z hz⟩⟩
  · obtain ⟨hz, hzδ⟩ := mem_inter.1 hz
    have hCB : Vs C ⊆ Vs l := fun z hz => hVB z (hVδ hCδ z hz)
    obtain ⟨t, ht, hz⟩ := (mem_bigU).1 (Hull_finitary hB hCB hS hS0 z (mem_inter.1 hz).1)
    obtain ⟨ξ, hξ, htξ⟩ := exists_subset_Vs_of_fins hC ht
    have hz := Hull_mono hB (T := Vs ξ ∪ upair δ δ) (fun w hw => mem_union.2
      ((mem_union.1 hw).imp (htξ w) id)) (hsub (hδO.trans hξ hCδ)) (h0 _) z hz
    exact hC.1.1 _ (hCX ξ hξ) z ((mem_bigU (by prove_def)).2
      ⟨z, mem_inter.2 ⟨hz, hzδ⟩, mem_succ.2 (.inr rfl)⟩)
  · have hzV : z ∈ Vs C := (mem_Vs hC.1).2 (by rwa [rk_ord (hC.1.mem hz)])
    exact mem_inter.2 ⟨mem_inter.2 ⟨hXC z hzV, hVδ hCδ z hzV⟩, hδO.trans hz hCδ⟩

/-! ### Symmetric reals over a smaller model -/

/-- **The symmetric reals over a smaller model.** Let `i` be an end embedding of `M` whose range
contains `V_{i(d)}`, where `i(d)` is a limit of regular cardinals. A generic filter for
`Col(ω, <i(d))` gives a filter for `Col(ω, <d)` that is generic over `M`, and the two symmetric
extensions have the same reals. -/
theorem exists_symReals_pull {M W : Type u} [L.Structure M] [L.Structure W] [IsZFC M] [IsZFC W]
    (i : EndEmb M W) {d : M} (hd : IsLim (i d)) (hω : omega ∈ i d)
    (hreg : ∀ α, α ∈ i d → ∃ μ, μ ∈ i d ∧ α ∈ μ ∧ IsReg μ)
    (hfix : ∀ y, y ∈ Vs (i d) → ∃ a, i a = y) (H : Generic (levyCol (i d))) :
    ∃ (K : Generic (levyCol d)) (E : EndEmb K.Ext H.Ext), (∀ q, q ∈ K ↔ i q ∈ H) ∧
      (∀ a, E (K.chkEmb a) = H.chkEmb (i a)) ∧ E (symReals K) = symReals H := by
  have hle : ∀ {p q : M}, Le (colP (i d)) (colR (i d)) (i p) (i q) ↔ Le (colP d) (colR d) p q :=
    fun {p q} => by rw [le_colR, le_colR, ← i.map_colP, i.mem_iff, i.mem_iff, i.subset_iff]
  have hP : ∀ {q}, q ∈ H → ∃ p, p ∈ colP d ∧ i p = q := fun {q} hq => by
    have h := H.mem_P hq
    change q ∈ colP (i d) at h
    rw [← i.map_colP] at h
    obtain ⟨p, hp, rfl⟩ := i.mem_map.1 h
    exact ⟨p, hp, rfl⟩
  let K : Generic (levyCol d) :=
    { carrier := {q | i q ∈ H}
      mem_P := fun {p} hp => by
        have h := H.mem_P hp
        change i p ∈ colP (i d) at h
        rw [← i.map_colP] at h
        exact i.mem_iff.1 h
      up := fun hp h => H.up hp (hle.2 h)
      dir := fun {p q} hp hq => by
        obtain ⟨r, hr, h1, h2⟩ := H.dir hp hq
        obtain ⟨r, -, rfl⟩ := hP hr
        exact ⟨r, hr, hle.1 h1, hle.1 h2⟩
      meets := fun D hD => by
        obtain ⟨x, hx, hxH⟩ := H.meets (i D) fun p hp => by
          change p ∈ colP (i d) at hp
          rw [← i.map_colP] at hp
          obtain ⟨p, hp', rfl⟩ := i.mem_map.1 hp
          obtain ⟨x, hx, h⟩ := hD p hp'
          exact ⟨i x, i.mem_iff.2 hx, hle.2 h⟩
        obtain ⟨x, hx', rfl⟩ := i.mem_map.1 hx
        exact ⟨x, hx', hxH⟩ }
  have hK : IsImg (H.chkEmb.comp i) K H.gen := fun u => by
    rw [H.mem_gen]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, -, rfl⟩ := hP hq
      exact ⟨p, hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨i p, hp, rfl⟩
  have hdO : IsOrd d := i.isOrd_iff.1 hd.1
  refine ⟨K, hK.emb, fun _ => Iff.rfl, hK.emb_chk, SetModel.ext fun y => ?_⟩
  rw [mem_emb_symReals hdO hK.emb_chk, hK.emb_gen,
    show y ∈ symReals H ↔ _ from H.isImg_gen.mem_symR hd.1]
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · rintro ⟨α, hα, a, rfl⟩
    refine ⟨i α, i.mem_iff.2 hα, i a, ?_⟩
    rw [← i.map_colP]; rfl
  · rintro ⟨α, hα, a, rfl⟩
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hd.1 H.isImg_gen hα
    obtain ⟨μ, hμ, hαμ, hμr⟩ := hreg _ (hd.1.union_mem hα hω)
    have hμO := hμr.1.1
    have hαμ' : α ∈ μ := (hd.1.mem hα).mem_of_subset_of_mem hμO
      (fun z hz => mem_union.2 (.inl hz)) hαμ
    have hωμ : omega ∈ μ := isOrd_omega.mem_of_subset_of_mem hμO
      (fun z hz => mem_union.2 (.inr hz)) hαμ
    have h1 : k.val a ∈ Rl k.Ext := by
      rw [← hk.emb.mem_Rl_iff, hk.emb_val]; exact hy
    have h2 : k.val a ∈ Vs (k.chkEmb μ) := by
      refine Vs_mono (α := succ omega) isOrd_omega.succ (k.chkEmb.isOrd_iff.2 hμO) ?_ _
        (by rw [Vs_succ isOrd_omega]; exact mem_power.2 (Rl_subset_Vs_omega h1))
      rw [← k.chkEmb.map_omega, ← k.chkEmb.map_succ]
      exact k.chkEmb.subset_iff.2 (hμO.1 _ (hμr.1.2.2 _ hωμ))
    obtain ⟨c, hc, h3⟩ := k.exists_name_of_isReg hμr (colP_mem_Vs hμr.1 hωμ hαμ') h2
    obtain ⟨c, rfl⟩ := hfix c (Vs_mono hμO hd.1 (hd.1.1 _ hμ) c hc)
    obtain ⟨α, hα', rfl⟩ := i.mem_map.1 hα
    refine ⟨α, hα', c, ?_⟩
    rw [← hk.emb_val, h3, hk.emb_val, ← i.map_colP]; rfl

/-! ### Reflection -/

variable {Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop}

/-- **Reflection below a regular limit of Woodin cardinals.** If an absolute property holds for the
set of the reals of the symmetric extension by `Col(ω, <l)` and an ordinal, where `l` is a regular
limit of Woodin cardinals, then it holds for the reals of the symmetric extension by some
`Col(ω, <l')` and an ordinal, where `l' < l` is a limit of Woodin cardinals. -/
theorem AbsProp.reflect (hΦ : AbsProp Φ) {V : Type u} [L.Structure V] [IsZFC V] [Countable V]
    {l γ : V} (hl : IsLimWoodin l) (hreg : IsReg l) (hγ : IsOrd γ) (H : Generic (levyCol l))
    (h : Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb ∅) (H.chkEmb ∅) (H.chkEmb γ)) :
    ∃ l', l' ∈ l ∧ IsLimWoodin l' ∧ ∃ γ', IsOrd γ' ∧ ∃ H' : Generic (levyCol l'),
      Φ ⟨H'.Ext⟩ (symReals H') (H'.chkEmb ∅) (H'.chkEmb ∅) (H'.chkEmb γ') := by
  obtain ⟨F, hF, hF'⟩ := exists_forced hΦ.up
  -- the property of `l` that some condition forces an instance
  obtain ⟨Q, hQ, hQ'⟩ : ∃ Q : ∀ B : ZModel.{u}, B → Prop, (UP fun B (c : Fin 1 → B) => Q B (c 0)) ∧
      ∀ (B : ZModel.{u}) (l : B), Q B l ↔ ∃ q γ, IsOrd γ ∧ F B q l ∅ ∅ γ := by
    refine ⟨_, .ex (.ex (.and ?_ (hF.subst (t := ![fun _ c => c 1, fun _ c => c 0, fun _ _ => ∅,
      fun _ _ => ∅, fun _ c => c 2]) fun i => by fin_cases i <;> dsimp <;> prove_up))),
      fun B l => Iff.rfl⟩
    prove_up
  -- the reflected statement
  suffices hS : ∃ l', l' ∈ l ∧ IsLimWoodin l' ∧ Q ⟨V⟩ l' by
    obtain ⟨l', h1, h2, h3⟩ := hS
    obtain ⟨q, γ', h4, h5⟩ := (hQ' _ _).1 h3
    obtain ⟨H', hH'⟩ := exists_generic (levyCol l') (((hF' V l' ∅ ∅ γ').1 q h5))
    exact ⟨l', h1, h2, γ', h4, H', ((hF' V l' ∅ ∅ γ').2 H').2 ⟨q, hH', h5⟩⟩
  have hLW : UP.{u} fun B (c : Fin 1 → B) => IsLim (c 0) ∧
      ∀ α, α ∈ c 0 → ∃ δ, α ∈ δ ∧ δ ∈ c 0 ∧ IsWoodin δ := by unfold IsWoodin; prove_up
  have hS : UP.{u} fun B (c : Fin 1 → B) => ∃ l', l' ∈ c 0 ∧ (IsLim l' ∧
      ∀ α, α ∈ l' → ∃ δ, α ∈ δ ∧ δ ∈ l' ∧ IsWoodin δ) ∧ Q B l' :=
    .ex (.and (by prove_up) (.and
      (hLW.subst (t := ![fun _ c => c 1]) fun i => by fin_cases i; dsimp; prove_up)
      (hQ.subst (t := ![fun _ c => c 1]) fun i => by fin_cases i; dsimp; prove_up)))
  -- a level that reflects all formulas, in an elementary extension
  obtain ⟨W, _, _, _, e, Θ, hΘ, hlΘ, -, hr⟩ := exists_reflecting_extension hreg l
  have hWl : IsLimWoodin (e l) :=
    let h := (hLW.map_iff e ![l]).2 ⟨hl.isLim, hl.woodin⟩; ⟨h.1, h.2⟩
  have hWr : IsReg (e l) := (UP.map_iff (P := fun B (c : Fin 1 → B) => IsReg (c 0))
    (by unfold IsReg; prove_up) e ![l]).2 hreg
  have hWi : IsInacc (e l) := ⟨hWr, hWl.omega_mem, fun α hα => by
    have h1 := hWl.isLim.2.2 α hα
    refine .mono (leC_of_subset fun z hz => ?_) (hWl.sizeLt_Vs h1)
    rw [Vs_succ (hWl.isLim.1.mem hα)]
    exact mem_power.2 fun w hw => by
      have hw := mem_power.1 hz w hw
      rw [mem_Vs (hWl.isLim.1.mem hα), rk_ord ((hWl.isLim.1.mem hα).mem hw)]; exact hw⟩
  have hWQ : Q ⟨W⟩ (e l) := (hQ.map_iff e ![l]).2 ((hQ' _ _).2 (by
    obtain ⟨q, -, hq⟩ := ((hF' V l ∅ ∅ γ).2 H).1 h
    exact ⟨q, γ, hγ, hq⟩))
  suffices hW : ∃ l', l' ∈ e l ∧ IsLimWoodin l' ∧ Q ⟨W⟩ l' by
    obtain ⟨l', h1, h2, h3⟩ := (hS.map_iff e ![l]).1
      (let ⟨l', h1, h2, h3⟩ := hW; ⟨l', h1, ⟨h2.isLim, h2.woodin⟩, h3⟩)
    exact ⟨l', h1, ⟨h2.1, h2.2⟩, h3⟩
  -- an elementary submodel and its collapse
  have hlΘ' : e l ∈ Θ := by
    have h1 := (mem_Vs hΘ.1).1 hlΘ
    rwa [rk_ord hWl.isLim.1] at h1
  obtain ⟨M, m, C, hm, hlM, hC, hCl, hmC, hVC⟩ := hWi.exists_elementary hΘ hr hlΘ'
  let d : M := ⟨e l, hlM⟩
  let i := Sub.colEmb m hm
  have hCO := hC.1
  have hCV : ∀ {z}, z ∈ C → z ∈ Vs C := fun {z} hz => by
    rw [mem_Vs hCO, rk_ord (hCO.mem hz)]; exact hz
  have hself : ∀ y, y ⊆ Vs C → col m y = y := fun y hy => col_eq_self (isTrans_Vs hCO) hVC hy
  have hself' : ∀ y, y ∈ Vs C → col m y = y := fun y hy => hself y (isTrans_Vs hCO y hy)
  have hid : i d = C := SetModel.ext fun z => by
    change z ∈ col m (e l) ↔ z ∈ C
    rw [mem_col]
    constructor
    · rintro ⟨y, hy, hym, rfl⟩
      have h1 : y ∈ C := hmC ▸ mem_inter.2 ⟨hym, hy⟩
      rwa [hself' y (hCV h1)]
    · intro hz
      have h1 := mem_inter.1 (hmC.symm ▸ hz : z ∈ m ∩ e l)
      exact ⟨z, h1.2, h1.1, (hself' z (hCV hz)).symm⟩
  -- the ordinal `C` is a limit of Woodin cardinals
  have hCW : IsLimWoodin C := by
    refine ⟨hC, fun α hα => ?_⟩
    have h1 := mem_inter.1 (hmC.symm ▸ hα : α ∈ m ∩ e l)
    have hX : UP.{u} fun B (c : Fin 2 → B) => ∃ δ, c 0 ∈ δ ∧ δ ∈ c 1 ∧ IsWoodin δ := by
      unfold IsWoodin; prove_up
    obtain ⟨δ, h2, h3, h4⟩ := (hX.map_iff (Sub.inc M) ![⟨α, (hm α).1 h1.1⟩, d]).1
      (hWl.woodin α h1.2)
    refine ⟨δ, Sub.coe_mem.2 h2, hmC ▸ mem_inter.2 ⟨(hm _).2 δ.property, Sub.coe_mem.2 h3⟩, ?_⟩
    exact (UP.isWoodin.map_iff (Sub.inc M) ![δ]).2 h4
  -- the instance over the collapse
  have hMQ : Q ⟨M⟩ d := (hQ.map_iff (Sub.inc M) ![d]).1 hWQ
  obtain ⟨q, γ₁, hγ₁, hq⟩ := (hQ' _ _).1 hMQ
  have hqP : i q ∈ colP (i d) := by
    rw [← i.map_colP]; exact i.mem_iff.2 ((hF' M d ∅ ∅ γ₁).1 q hq)
  obtain ⟨H₁, hH₁⟩ := exists_generic (levyCol (i d)) hqP
  have hidW : IsLimWoodin (i d) := hid ▸ hCW
  obtain ⟨K, E, hKH, hE, hR⟩ := exists_symReals_pull i hidW.isLim hidW.omega_mem
    (fun _ => hidW.exists_isReg) (fun y hy => by
      rw [hid] at hy
      exact ⟨⟨y, (hm y).1 (hVC y hy)⟩, hself' y hy⟩) H₁
  have h1 := (hΦ.iff E _ _ _ _).2 (((hF' M d ∅ ∅ γ₁).2 K).2 ⟨q, (hKH q).2 hH₁, hq⟩)
  rw [hE, hE, hR, i.map_empty] at h1
  obtain ⟨q', -, h2⟩ := ((hF' W (i d) ∅ ∅ (i γ₁)).2 H₁).1 h1
  exact ⟨i d, hid ▸ hCl, hidW, (hQ' _ _).2 ⟨q', i γ₁, i.isOrd_iff.2 hγ₁, h2⟩⟩

/-- **Induction on limits of Woodin cardinals.** If an absolute property fails for the reals of the
symmetric extensions by `Col(ω, <l)` and all ordinals, for all singular limits `l` of Woodin
cardinals, then it fails for all limits `l` of Woodin cardinals: the least counterexample is not
singular by the assumption, and it is not regular by reflection. -/
theorem AbsProp.not_of_singular (hΦ : AbsProp Φ) {V : Type u} [L.Structure V] [IsZFC V]
    [Countable V] (hs : ∀ l γ : V, IsLimWoodin l → ¬ IsReg l → IsOrd γ →
      ∀ H : Generic (levyCol l),
        ¬ Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb ∅) (H.chkEmb ∅) (H.chkEmb γ))
    {l γ : V} (hl : IsLimWoodin l) (hγ : IsOrd γ) (H : Generic (levyCol l)) :
    ¬ Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb ∅) (H.chkEmb ∅) (H.chkEmb γ) := fun h => by
  obtain ⟨F, hF, hF'⟩ := exists_forced hΦ.up
  have hP : UP.{u} fun B (c : Fin 1 → B) => (IsLim (c 0) ∧
      ∀ α, α ∈ c 0 → ∃ δ, α ∈ δ ∧ δ ∈ c 0 ∧ IsWoodin δ) ∧ ∃ q γ, IsOrd γ ∧ F B q (c 0) ∅ ∅ γ :=
    .and (by unfold IsWoodin; prove_up) (.ex (.ex (.and (by prove_up)
      (hF.subst (t := ![fun _ c => c 1, fun _ c => c 0, fun _ _ => ∅, fun _ _ => ∅,
        fun _ c => c 2]) fun i => by fin_cases i <;> dsimp <;> prove_up))))
  obtain ⟨q, -, hq⟩ := ((hF' V l ∅ ∅ γ).2 H).1 h
  obtain ⟨l₀, -, ⟨⟨h1, h2⟩, q₀, γ₀, hγ₀, hq₀⟩, hmin⟩ := hl.isLim.1.exists_least
    (P := fun l => (IsLim l ∧ ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) ∧
      ∃ q γ, IsOrd γ ∧ F ⟨V⟩ q l ∅ ∅ γ) ⟨⟨hl.isLim, hl.woodin⟩, q, γ, hγ, hq⟩ (hP.dp ⟨V⟩)
  obtain ⟨H₀, hH₀⟩ := exists_generic (levyCol l₀) ((hF' V l₀ ∅ ∅ γ₀).1 q₀ hq₀)
  have h3 := ((hF' V l₀ ∅ ∅ γ₀).2 H₀).2 ⟨q₀, hH₀, hq₀⟩
  by_cases hreg : IsReg l₀
  · obtain ⟨l', hl', h4, γ', hγ', H', h5⟩ := hΦ.reflect ⟨h1, h2⟩ hreg hγ₀ H₀ h3
    obtain ⟨q', -, hq'⟩ := ((hF' V l' ∅ ∅ γ').2 H').1 h5
    exact hmin l' hl' ⟨⟨h4.isLim, h4.woodin⟩, q', γ', hγ', hq'⟩
  · exact hs l₀ γ₀ ⟨h1, h2⟩ hreg hγ₀ H₀ h3

end Larson2012
