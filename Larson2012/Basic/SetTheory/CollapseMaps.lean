module

public import Larson2012.Basic.SetTheory.DefinableCollapse

/-!
# The map between the collapses of two elementary submodels

Let `X ⊆ Y` be elementary submodels of `V_l`, with the transitive collapses `M` and `N`. The
inclusion of `X` in `Y` induces the map `colMap X Y : M → N`, which sends the collapse of `x ∈ X`
in `M` to the collapse of `x` in `N`.

* `isFunc_colMap`, `app_colMap`, `app_colMap_mem_iff`: the map preserves the membership relation in
  both directions.
* `IsElemSub.mem_Sat_colMap`: it is elementary.
* `IsElemSub.col_app`, `IsElemSub.col_sep`, `IsElemSub.isFn_col`, `IsElemSub.col_lam_const`: the
  collapse of `X` commutes with the values of functions, with the subsets defined by comparing two
  functions, and with constant functions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {l X Y : V}

/-- The map from the collapse of `X` to that of `Y` that is induced by the inclusion `X ⊆ Y`: the
set of the pairs of the collapses of `x` in both, for `x ∈ X`. -/
noncomputable def colMap (X Y : V) : V := repl X fun x => opair (col X x) (col Y x)

@[defn] protected theorem DT.colMap {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => colMap (f c) (g c) := by unfold SetModel.colMap; prove_def

theorem isFunc_colMap (hX : IsExt X) (hXY : X ⊆ Y) : IsFunc (colMap X Y) (clp X) (clp Y) := by
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hp
    exact opair_mem_prod.2 ⟨col_mem_clp hx, col_mem_clp (hXY x hx)⟩
  · obtain ⟨x, hx, rfl⟩ := mem_clp.1 ha
    refine ⟨col Y x, (mem_repl (by prove_def)).2 ⟨x, hx, rfl⟩, fun b hb => ?_⟩
    obtain ⟨y, hy, h⟩ := (mem_repl (by prove_def)).1 hb
    obtain ⟨h1, rfl⟩ := opair_inj.1 h
    rw [hX.col_inj hx hy h1]

theorem app_colMap (hX : IsExt X) (hXY : X ⊆ Y) {x : V} (hx : x ∈ X) :
    app (colMap X Y) (col X x) = col Y x :=
  (((isFunc_colMap hX hXY).opair_mem_iff (col_mem_clp hx)).1
    ((mem_repl (by prove_def)).2 ⟨x, hx, rfl⟩)).symm

theorem app_colMap_mem_iff (hX : IsExt X) (hY : IsExt Y) (hXY : X ⊆ Y) {a b : V} (ha : a ∈ clp X)
    (hb : b ∈ clp X) : app (colMap X Y) a ∈ app (colMap X Y) b ↔ a ∈ b := by
  obtain ⟨x, hx, rfl⟩ := mem_clp.1 ha
  obtain ⟨y, hy, rfl⟩ := mem_clp.1 hb
  rw [app_colMap hX hXY hx, app_colMap hX hXY hy, hY.col_mem_iff (hXY x hx), hX.col_mem_iff hx]

section Elem

variable (hl : IsLim l) (hX : IsElemSub X (Vs l))

include hl hX

/-- **The induced map is elementary.** -/
theorem _root_.Larson2012.IsElemSub.mem_Sat_colMap (hY : IsElemSub Y (Vs l)) (hXY : X ⊆ Y) {c t : V}
    (hc : c ∈ Vs (omega : V)) (ht : t ∈ FinSeq (clp X)) :
    cmp (colMap X Y) t ∈ Sat (clp Y) c ↔ t ∈ Sat (clp X) c := by
  have hE := hX.isExt_Vs hl
  obtain ⟨k, hk, htk⟩ := mem_FinSeq.1 ht
  -- the sequence of the preimages of the terms of `t`
  let s : V := lam k fun i => sUnion (sep X fun x => col X x = app t i)
  have hs : ∀ i, i ∈ k → app s i ∈ X ∧ col X (app s i) = app t i := fun i hi => by
    obtain ⟨x, hx, h1⟩ := mem_clp.1 (htk.app_mem hi)
    have h2 : sep X (fun x => col X x = app t i) = upair x x := ext fun z => by
      rw [mem_sep, mem_upair, or_self, h1]
      exact ⟨fun h => hE.col_inj h.1 hx h.2, fun h => by rw [h]; exact ⟨hx, rfl⟩⟩
    have h3 : app s i = x := by
      rw [show app s i = _ from app_lam hi, h2]
      exact ext fun z => by simp [mem_sUnion]
    exact h3 ▸ ⟨hx, h1.symm⟩
  have hsX : IsFunc s k X := (isFn_lam k).isFunc fun i hi => (hs i hi).1
  have hsY : IsFunc s k Y := (isFn_lam k).isFunc fun i hi => hXY _ (hs i hi).1
  have h1 : cmp (lam X (col X)) s = t := (isFn_cmp hsX).ext htk.isFn fun i hi => by
    rw [app_cmp hsX hi, app_lam (hs i hi).1, (hs i hi).2]
  have h2 : cmp (colMap X Y) t = cmp (lam Y (col Y)) s :=
    (isFn_cmp htk).ext (isFn_cmp hsY) fun i hi => by
      rw [app_cmp htk hi, app_cmp hsY hi, app_lam (hXY _ (hs i hi).1), ← (hs i hi).2,
        app_colMap hE hXY (hs i hi).1]
  have hs' := mem_FinSeq.2 ⟨k, hk, hsX⟩
  rw [h2, hY.mem_Sat_clp hl hc (mem_FinSeq.2 ⟨k, hk, hsY⟩), ← h1, hX.mem_Sat_clp hl hc hs']
  exact (hX.of_subset hY hXY).2.2 c hc s hs' |>.symm

/-- The collapse commutes with the values of functions. -/
theorem _root_.Larson2012.IsElemSub.col_app {f x : V} (hf : f ∈ X) (hx : x ∈ X) :
    col X (app f x) = app (col X f) (col X x) := by
  have hE := hX.isExt_Vs hl
  refine ext fun z => ?_
  rw [mem_col, mem_app]
  constructor
  · rintro ⟨w, hw, hwX, rfl⟩
    obtain ⟨y, hy, hwy⟩ := mem_app.1 hw
    obtain ⟨y, hyX, hy, hwy⟩ := hX.exists_mem (P := fun y => opair x y ∈ f ∧ w ∈ y) (by prove_in)
      ⟨y, (mem_Vs_of_opair_mem hl (hX.1 f hf) hy).2, hy, hwy⟩
    exact ⟨col X y, hX.col_opair hl hx hyX ▸ col_mem_col hy (hX.opair_mem hl hx hyX),
      col_mem_col hwy hwX⟩
  · rintro ⟨b, hb, hz⟩
    obtain ⟨p, hpf, hpX, h1⟩ := mem_col.1 hb
    have h2 : b ∈ clp X := by
      refine isTrans_clp X _ (isTrans_clp X _ (col_mem_clp hpX) (upair (col X x) b) ?_) _ ?_
      · rw [← h1, opair]; simp
      · simp
    obtain ⟨y, hy, rfl⟩ := mem_clp.1 h2
    rw [← hX.col_opair hl hx hy] at h1
    obtain rfl := hE.col_inj (hX.opair_mem hl hx hy) hpX h1
    obtain ⟨w, hwy, hwX, rfl⟩ := mem_col.1 hz
    exact ⟨w, mem_app.2 ⟨y, hpf, hwy⟩, hwX, rfl⟩

theorem _root_.Larson2012.IsElemSub.app_mem' {f x : V} (hf : f ∈ X) (hx : x ∈ X) : app f x ∈ X :=
  hX.app_mem_of_defF hl (F := fun x => app f x) (by prove_in) hx

/-- The collapse of a set that is defined by comparing the values of two functions. -/
theorem _root_.Larson2012.IsElemSub.col_sep {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hRX : ∀ x y, x ∈ X → y ∈ X → (R (col X x) (col X y) ↔ R x y)) {f g k : V} (hf : f ∈ X)
    (hg : g ∈ X) : col X (sep k fun ξ => R (app f ξ) (app g ξ)) =
      sep (col X k) fun ξ => R (app (col X f) ξ) (app (col X g) ξ) := by
  have h1 : ∀ f g : V, DP fun c : Fin 1 → V => R (app f (c 0)) (app g (c 0)) := fun f g =>
    hR.comp₂ (DT.app (.const f) (.var 0)) (DT.app (.const g) (.var 0))
  refine ext fun z => ?_
  rw [mem_col, mem_sep (h1 _ _), mem_col]
  constructor
  · rintro ⟨w, hw, hwX, rfl⟩
    obtain ⟨h2, h3⟩ := (mem_sep (h1 _ _)).1 hw
    refine ⟨⟨w, h2, hwX, rfl⟩, ?_⟩
    rw [← hX.col_app hl hf hwX, ← hX.col_app hl hg hwX]
    exact (hRX _ _ (hX.app_mem' hl hf hwX) (hX.app_mem' hl hg hwX)).2 h3
  · rintro ⟨⟨w, h2, hwX, rfl⟩, h3⟩
    rw [← hX.col_app hl hf hwX, ← hX.col_app hl hg hwX] at h3
    exact ⟨w, (mem_sep (h1 _ _)).2 ⟨h2, (hRX _ _ (hX.app_mem' hl hf hwX)
      (hX.app_mem' hl hg hwX)).1 h3⟩, hwX, rfl⟩

/-- The collapse of a function with the domain `k` is a function with the domain the collapse of
`k`. -/
theorem _root_.Larson2012.IsElemSub.isFn_col {f k : V} (hf : f ∈ X) (hfk : IsFn f k) :
    IsFn (col X f) (col X k) := by
  rw [show col X f = lam (col X k) (app (col X f)) from ext fun z => by
    rw [mem_col, mem_lam]
    constructor
    · rintro ⟨p, hp, hpX, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hfk.mem_iff.1 hp
      have haX : a ∈ X := by
        have h1 := hX.app_mem_of_defF hl (F := pfst) (by prove_in) hpX
        rwa [pfst_opair] at h1
      exact ⟨col X a, col_mem_col ha haX, by
        rw [hX.col_opair hl haX (hX.app_mem' hl hf haX), hX.col_app hl hf haX]⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, haX, rfl⟩ := mem_col.1 hb
      exact ⟨opair a (app f a), hfk.mem_iff.2 ⟨a, ha, rfl⟩, hX.opair_mem hl haX
        (hX.app_mem' hl hf haX), by
          rw [hX.col_opair hl haX (hX.app_mem' hl hf haX), hX.col_app hl hf haX]⟩]
  exact isFn_lam _

/-- An elementary submodel contains the constant functions on its elements with values in it, and
the collapse maps them to constant functions. -/
theorem _root_.Larson2012.IsElemSub.col_lam_const {k x : V} (hk : k ∈ X) (hx : x ∈ X) :
    lam k (fun _ => x) ∈ X ∧ col X (lam k fun _ => x) = lam (col X k) fun _ => col X x := by
  have h1 : lam k (fun _ => x) = prod k (upair x x) := ext fun z => by
    rw [mem_lam, mem_prod]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, x, ha, by simp, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain rfl : b = x := by simpa using hb
      exact ⟨a, ha, rfl⟩
  have h2 : lam k (fun _ => x) ∈ X := h1 ▸
    hX.app_mem_of_defF hl (F := fun x => prod k (upair x x)) (by prove_in) hx
  refine ⟨h2, (hX.isFn_col hl h2 (isFn_lam k)).ext (isFn_lam _) fun a ha => ?_⟩
  obtain ⟨b, hb, hbX, rfl⟩ := mem_col.1 ha
  rw [← hX.col_app hl h2 hbX, app_lam hb, app_lam ha]

end Elem

end SetModel
