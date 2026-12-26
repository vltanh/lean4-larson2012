module

public import Larson2012.Sharps.GenericIndiscernibles
public import Larson2012.Sharps.InnerModels
public import Larson2012.Sharps.MeasureIndiscernibles

/-!
# Sharps in generic extensions (Section 7)

Let `g` be generic over the models `L_β(A)` (`IsGenOver`), let `κ > |A|` be an inaccessible
cardinal, and let `I` be the set of the indiscernibles of the model `Γ(S, κ) = L_κ(A)`. Let `A'` be
a set of constants that is given by `g` and by an element of `A`, such that every element of `A'` is
the value of a name in `A`.

The elements of `I` are remarkable indiscernibles for `L_κ(A')` (`IsGenOver.Data.isRem`). The truth of a
formula in `L_ι(A')`, for `ι ∈ I`, is a property of the smaller indiscernibles and of `ι` that is
decided by the forcing theorem in the models `L_β(A)`, and there are `ι ∈ I` such that `L_ι(A')` is
an elementary submodel of `L_κ(A')`. So `A'` has a sharp in the extension
(`IsGenOver.Data.isEMTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Reflection on a club -/

/-- For an inaccessible `μ` and a club `C ⊆ μ` there are elements `α` of `C` above each ordinal
below `μ` such that `L_α(X)` and `L_μ(X)` satisfy the same formulas with parameters in `L_α(X)`. -/
theorem exists_reflect_club {V : Type u} [L.Structure V] [IsZFC V] {μ X C β₀ : V} (hμ : IsInacc μ)
    (hX : X ∈ Vs μ) (hC : IsClub μ C) (hβ₀ : β₀ ∈ μ) : ∃ α, α ∈ C ∧ β₀ ∈ α ∧ IsLim α ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X α) →
        (s ∈ Sat (Lv X α) c ↔ s ∈ Sat (Lv X μ) c) := by
  have hO := hμ.1.1.1
  have hS := hμ.smallCard
  have h1 : ∀ β, β ∈ μ → ∃ γ, γ ∈ μ ∧ β ∈ γ ∧ ∀ c, c ∈ Vs (omega : V) →
      ∀ s, s ∈ FinSeq (Lv X β) → (∃ y, y ∈ Lv X μ ∧ snoc s y ∉ Sat (Lv X μ) c) →
        ∃ y, y ∈ Lv X γ ∧ snoc s y ∉ Sat (Lv X μ) c := fun β hβ => by
    have hA : prod (Vs (omega : V)) (FinSeq (Lv X β)) ∈ Vs μ :=
      prod_mem_Vs hμ.1.1 (mem_Vs'.2 ⟨omega, hμ.2.1, Subset.refl _⟩) (mem_Vs'.2 (by
        obtain ⟨ξ, hξ, h⟩ := mem_Vs'.1 (power_mem_Vs hμ.1.1
          (prod_mem_Vs hμ.1.1 (ord_mem_Vs hμ.1.1 hμ.2.1) (hμ.Lv_mem_Vs hX hβ)))
        refine ⟨ξ, hξ, fun s hs => h s (mem_power.2 fun p hp => ?_)⟩
        obtain ⟨n, hn, h2⟩ := mem_FinSeq.1 hs
        obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (h2.1 p hp)
        exact opair_mem_prod.2 ⟨isOrd_omega.trans hi hn, hx⟩))
    obtain ⟨γ, hγ, h⟩ := hμ.exists_level (X := X) (hμ.sizeLt_of_mem hA)
      (P := fun p y => snoc (psnd p) y ∉ Sat (Lv X μ) (pfst p))
    refine ⟨γ ∪ succ β, hO.union_mem hγ (hS.succ_mem hβ), by simp, fun c hc s hs h3 => ?_⟩
    obtain ⟨y, hy, h4⟩ := h (opair c s) (opair_mem_prod.2 ⟨hc, hs⟩) (by simpa using h3)
    exact ⟨y, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hy, by simpa using h4⟩
  obtain ⟨f, hf, h2⟩ := exists_fn μ h1
  have h3 := hC.inter hS (isClub_closed hS (F := app f) (by prove_def) fun γ hγ => (h2 γ hγ).1)
  obtain ⟨α, hα, hβα⟩ := h3.2.1 β₀ hβ₀
  rw [mem_inter, mem_sep (by prove_def)] at hα
  obtain ⟨hαC, hαμ, h0, h4⟩ := hα
  have hαO := hO.mem hαμ
  have hL : IsLim α := ⟨hαO, h0, fun β hβ => by
    have hβμ := hO.trans hβ hαμ
    refine (hαO.mem hβ).succ.mem_of_subset_of_mem hαO (fun z hz => ?_) (h4 β hβ)
    rcases mem_succ.1 hz with hz | rfl
    exacts [(hO.mem (h2 β hβμ).1).trans hz (h2 β hβμ).2.1, (h2 _ hβμ).2.1]⟩
  refine ⟨α, hαC, hβα, hL, fun c hc s hs => ?_⟩
  refine mem_Sat_iff_of_witness (Lv_mono (hO.1 _ hαμ)) (fun c hc s hs h => ?_) c hc s hs
  obtain ⟨β, hβ, hs⟩ := exists_level_of_FinSeq hL hs
  obtain ⟨y, hy, h5⟩ := (h2 β (hO.trans hβ hαμ)).2.2 c hc s hs h
  exact ⟨y, Lv_mono (hαO.1 _ (h4 β hβ)) _ hy, h5⟩

/-! ### Values of finite sequences of names -/

section Values

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A A' g p k : V}

/-- The sequence of the values of a finite sequence of names. The natural numbers stand for
themselves. -/
noncomputable def valSeq (g p : V) : V := lam (dom p) fun k =>
  cases (app p k ∈ (omega : V)) (app p k) (ev g (app p k))

@[defn] protected theorem DT.valSeq {f h : (Fin n → V) → V} (hf : DT f) (hh : DT h) :
    DT fun c => valSeq (f c) (h c) := by unfold Larson2012.valSeq; prove_def

@[defnu] protected theorem UT.valSeq {f h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hh : UT h) : UT fun A c => valSeq (f A c) (h A c) := by unfold Larson2012.valSeq; prove_up

theorem _root_.SetModel.EndEmb.map_valSeq {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (g p : W) : e (valSeq g p) = valSeq (e g) (e p) := by
  unfold valSeq
  refine (e.map_lam (F' := fun k => cases (app (e p) k ∈ (omega : U)) (app (e p) k)
    (ev (e g) (app (e p) k))) fun k _ => ?_).trans (by rw [e.map_dom])
  rw [e.map_cases, e.map_app, e.map_ev, e.map_app, ← e.map_app, ← e.map_omega, e.mem_iff]

theorem app_valSeq (hk : k ∈ dom p) : app (valSeq g p) k =
    cases (app p k ∈ (omega : V)) (app p k) (ev g (app p k)) := by rw [valSeq, app_lam hk]

/-- If every element of `A'` is the value of a name in `A`, then a finite sequence of elements of
`A' ∪ ω` is the sequence of the values of a finite sequence from `A ∪ ω`. -/
theorem exists_valSeq_eq (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (h : ∀ y, y ∈ A' → ∃ τ, τ ∈ A ∧ y = ev g τ) (hp : p ∈ FinSeq (A' ∪ omega)) :
    ∃ q, q ∈ FinSeq (A ∪ omega) ∧ valSeq g q = p := by
  obtain ⟨hd, hp⟩ := mem_FinSeq_dom hp
  obtain ⟨q, hq, h1⟩ := exists_fn_of_mem_omega (R := fun k t => t ∈ A ∪ omega ∧
    cases (t ∈ (omega : V)) t (ev g t) = app p k) hd fun k hk => by
      rcases mem_union.1 (hp.app_mem hk) with h1 | h1
      · obtain ⟨τ, hτ, h2⟩ := h _ h1
        exact ⟨τ, mem_union.2 (.inl hτ), by rw [cases_neg (hA τ hτ), h2]⟩
      · exact ⟨_, mem_union.2 (.inr h1), cases_pos h1 _ _⟩
  refine ⟨q, mem_FinSeq_of_isFunc hd (hq.isFunc fun k hk => (h1 k hk).1), ?_⟩
  have h2 : IsFn (valSeq g q) (dom p) := by
    have h3 : IsFn (valSeq g q) (dom q) := isFn_lam _
    rwa [hq.dom_eq] at h3
  refine h2.ext hp.isFn fun k hk => ?_
  rw [app_valSeq (hq.dom_eq.symm ▸ hk), (h1 k hk).2]

/-- The last value of a finite sequence that is not empty. -/
noncomputable def lastV (e : V) : V := app e (sUnion (dom e))

@[defn] protected theorem DT.lastV {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => lastV (f c) := by unfold Larson2012.lastV; prove_def

@[defnu] protected theorem UT.lastV {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => lastV (f A c) := by unfold Larson2012.lastV; prove_up

theorem _root_.SetModel.EndEmb.map_lastV {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (f : W) : e (lastV f) = lastV (e f) := by
  unfold lastV; rw [e.map_app, e.map_sUnion, e.map_dom]

theorem lastV_snoc {N S e ι : V} (hN : N ∈ (omega : V)) (he : IsFunc e N S) (hι : ι ∈ S) :
    lastV (snoc e ι) = ι := by
  rw [lastV, (isFunc_snoc he hι).dom_eq, sUnion_succ (isOrd_of_mem_omega hN).1,
    app_snoc_last he hι]

end Values

/-! ### The truth in the levels of the extension -/

/-- The uniformly definable function `r` commutes with the embeddings of a model in its end
extensions. -/
structure UnifFn (r : ∀ B : ZModel.{u}, B → B → B) : Prop where
  ut : UT fun B (c : Fin 2 → B) => r B (c 0) (c 1)
  map : ∀ {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A] [IsZF N] (e : EndEmb A N)
    (g w : A), e (r ⟨A⟩ g w) = r ⟨N⟩ (e g) (e w)

theorem UnifFn.term {r : ∀ B : ZModel.{u}, B → B → B} (hr : UnifFn r) {n : ℕ}
    {f h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hh : UT h) :
    UT fun B c => r B (f B c) (h B c) :=
  hr.ut.subst (t := ![f, h]) fun i => by fin_cases i <;> [exact hf; exact hh]

/-- Definability in a transitive set is absolute. -/
theorem _root_.SetModel.EndEmb.defBy_iff {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) {M d s x : W} : DefBy (e M) (e d) (e s) (e x) ↔ DefBy M d s x := by
  unfold DefBy
  rw [e.mem_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [← e.map_snoc, ← e.map_Sat, e.mem_iff, e.eq_iff]

/-- The formula and the sequence of names in `y` give a sentence that is true in the level of
`L(r(g, w))` with the last value of `e` as its height, for the other values of `e` as
indiscernibles. -/
def TruthAt (r : ∀ B : ZModel.{u}, B → B → B) (B : ZModel.{u}) (g w y e : B) : Prop :=
  interp e (valSeq g (psnd y)) ∈ Sat (Lv (r B g w) (lastV e)) (pfst y)

/-- The formula in `y` defines the second coordinate of `z` in the level whose height is the last
value of the first coordinate. -/
def DefAt (r : ∀ B : ZModel.{u}, B → B → B) (B : ZModel.{u}) (g w y z : B) : Prop :=
  DefBy (Lv (r B g w) (lastV (pfst z))) (pfst y) (interp (pfst z) (valSeq g (psnd y))) (psnd z)

variable {r : ∀ B : ZModel.{u}, B → B → B}

theorem absProp_truthAt (hr : UnifFn r) : AbsProp (TruthAt r) where
  up := UP.mem (by prove_up) (UT.Sat (UT.Lv (hr.term (.var 0) (.var 1)) (by prove_up))
    (by prove_up))
  iff e g w y f := by
    unfold TruthAt
    rw [← e.map_pfst, ← e.map_psnd, ← e.map_valSeq, ← e.map_interp, ← hr.map, ← e.map_lastV,
      ← e.map_Lv, ← e.map_Sat, e.mem_iff]

theorem absProp_defAt (hr : UnifFn r) : AbsProp (DefAt r) where
  up := by
    unfold DefAt DefBy
    have h1 : UT fun B (c : Fin 4 → B) => Lv (r B (c 0) (c 1)) (lastV (pfst (c 3))) :=
      UT.Lv (hr.term (.var 0) (.var 1)) (by prove_up)
    refine UP.and (UP.mem (by prove_up) h1) (UP.all (UP.imp (UP.mem (by prove_up) h1.comp_init)
      (UP.iff (UP.mem (by prove_up) (UT.Sat h1.comp_init (by prove_up))) (by prove_up))))
  iff e g w y f := by
    unfold DefAt
    rw [← e.map_pfst, ← e.map_pfst, ← e.map_psnd, ← e.map_psnd, ← e.map_valSeq, ← e.map_interp,
      ← hr.map, ← e.map_lastV, ← e.map_Lv, e.defBy_iff]

/-! ### Remarkable indiscernibles in the extension -/

namespace IsGenOver

variable {V : Type u} [L.Structure V] [IsZFC V]
  {A A' v P R g w S κ I β' I' N e e' c p : V}

/-- The data for a set `A'` of constants in the extension by `g`: the set `A'` is given by `g` and
by `w ∈ A ∪ ω`, and its elements are the values of names in `A`. The cardinal `κ` is inaccessible,
and `I` is the set of the indiscernibles of the model `L_κ(A)` of the theory `S`. -/
structure Data (r : ∀ B : ZModel.{u}, B → B → B) (A A' v P R g w S κ I : V) : Prop where
  gen : IsGenOver A v P R g
  fn : UnifFn r
  param : w ∈ A ∪ omega
  eq : r ⟨V⟩ g w = A'
  names : ∀ y, y ∈ A' → ∃ τ, τ ∈ A ∧ y = ev g τ
  base : IsBase A'
  inacc : IsInacc κ
  mem_Vs : A ∈ Vs κ
  mem_Vs' : A' ∈ Vs κ
  model : IsEM A S κ I
  ot_eq : ot I = κ

namespace Data

variable (h : Data r A A' v P R g w S κ I)
include h

theorem isOrd : IsOrd κ := h.inacc.1.1.1

theorem isLim_ot : IsLim (ot I) := h.ot_eq ▸ h.inacc.1.1

omit h in
theorem subset_Lv {α : V} : A' ⊆ Lv A' α := isTrans_Lv A' α _ (self_mem_Lv A' α)

theorem interp_mem_Lv {α X : V} (hα : IsOrd α) (hX : X ⊆ α) (hN : N ∈ (omega : V))
    (he : IsIncr e N X) (hp : p ∈ FinSeq (A' ∪ N)) : interp e p ∈ FinSeq (Lv A' α) :=
  FinSeq_mono (fun z hz => (mem_union.1 hz).elim (subset_Lv z) fun h1 =>
    ord_subset_Lv A' hα _ (hX _ h1)) _ (interp_mem h.base.notMem hN he.1 hp)

/-- An indiscernible `ι` above given values such that `L_ι(A')` is an elementary submodel. -/
theorem exists_reflect {ξ : V} (hξ : ξ ∈ κ) : ∃ α, α ∈ I ∧ ξ ∈ α ∧ IsLim α ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv A' α) →
      (s ∈ Sat (Lv A' α) c ↔ s ∈ Sat (Lv A' κ) c) :=
  exists_reflect_club h.inacc h.mem_Vs' (h.model.isClub h.gen.base.notMem h.isLim_ot) hξ

/-- **The truth in `L_κ(A')`** of a formula with increasing indiscernibles does not depend on the
sequence of the indiscernibles, and it is the truth in a level `L_ι(A')` for all models `Γ(S, α)`
with an indiscernible `ι` above the sequence. -/
theorem interp_mem_Sat_iff (hN : N ∈ (omega : V)) (he : IsIncr e N I) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ omega)) (hpN : valSeq g p ∈ FinSeq (A' ∪ N)) (hE' : IsEM A S β' I')
    (he' : IsIncr e' (succ N) I') : interp e (valSeq g p) ∈ Sat (Lv A' κ) c ↔
      TruthAt r ⟨V⟩ g w (opair c p) e' := by
  obtain ⟨ζ, hζ, h1⟩ := he.exists_above h.model.isOrd_mem h.isLim_ot hN
  obtain ⟨α, hα, hζα, -, h2⟩ := h.exists_reflect (h.model.subset _ hζ)
  have hαO := h.model.isOrd_mem α hα
  have heα : ∀ i, i ∈ N → app e i ∈ α := fun i hi => hαO.1 _ hζα _ (h1 i hi)
  have he1 := he.snoc_of hN hα heα
  rw [← (h.gen.iff_of_isIncr (absProp_truthAt h.fn) h.model hE' h.param hc hp (succ_mem_omega hN)
    he1 he')]
  unfold TruthAt
  rw [pfst_opair, psnd_opair, lastV_snoc hN he.1 hα, interp_congr hN h.base.notMem hpN
    fun i hi => app_snoc_of_mem he.1 hα hi]
  rw [h.eq, h2 c hc _ (h.interp_mem_Lv hαO (Subset.refl α) hN
    ⟨he.1.isFn.isFunc heα, he.2⟩ hpN)]

/-- An ordinal below `e(m)` that a formula defines in `L_κ(A')` from the values of `e` is defined by
the same formula from the values of `e'`, if `e` and `e'` agree below `m`. -/
theorem remarkable {m x x' : V} (hN : N ∈ (omega : V)) (hm : m ∈ N) (he : IsIncr e N I)
    (he' : IsIncr e' N I) (hee : ∀ i, i ∈ m → app e i = app e' i) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ omega)) (hpN : valSeq g p ∈ FinSeq (A' ∪ N))
    (hx : DefBy (Lv A' κ) c (interp e (valSeq g p)) x)
    (hx' : DefBy (Lv A' κ) c (interp e' (valSeq g p)) x') (hxm : x ∈ app e m) : x = x' := by
  have hκ := h.isOrd
  have hZ := h.model.isZF
  have := hZ.isZF
  have hN' := succ_mem_omega hN
  -- a common level
  obtain ⟨β₀, hβ₀, hxβ⟩ : ∃ β, β ∈ κ ∧ x' ∈ Lv A' β := by
    have h1 := hx'.1
    rwa [Lv_lim h.inacc.1.1, mem_bigU (by prove_def)] at h1
  have hxκ : x ∈ κ := hκ.1 _ (h.model.subset _ (he.1.app_mem hm)) _ hxm
  obtain ⟨ζ, hζ, h1⟩ := he.exists_above h.model.isOrd_mem h.isLim_ot hN
  obtain ⟨ζ', hζ', h1'⟩ := he'.exists_above h.model.isOrd_mem h.isLim_ot hN
  obtain ⟨α, hα, h2, -, hr⟩ := h.exists_reflect (hκ.union_mem (hκ.union_mem hβ₀ hxκ)
    (hκ.union_mem (h.model.subset _ hζ) (h.model.subset _ hζ')))
  have hαO := h.model.isOrd_mem α hα
  have h3 : ∀ z, z ∈ β₀ ∪ x ∪ (ζ ∪ ζ') → z ∈ α := hαO.1 _ h2
  have hβα : β₀ ⊆ α := fun z hz => h3 z (mem_union.2 (.inl (mem_union.2 (.inl hz))))
  have hle : ∀ {ξ i : V}, ξ ∈ I → ξ ⊆ β₀ ∪ x ∪ (ζ ∪ ζ') → i ∈ ξ → i ∈ α := fun _ h4 h5 =>
    h3 _ (h4 _ h5)
  have heα : ∀ i, i ∈ N → app e i ∈ α := fun i hi =>
    hle hζ (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) (h1 i hi)
  have heα' : ∀ i, i ∈ N → app e' i ∈ α := fun i hi =>
    hle hζ' (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) (h1' i hi)
  have hE := he.snoc_of hN hα heα
  have hE' := he'.snoc_of hN hα heα'
  have hxα : x ∈ α := hαO.1 _ (heα m hm) _ hxm
  have hxL : x ∈ Lv A' α := ord_subset_Lv A' hαO _ hxα
  -- the two definitions in `L_α(A')`
  have hrd : ∀ {f z : V}, IsIncr f N I → (∀ i, i ∈ N → app f i ∈ α) → z ∈ Lv A' α →
      DefBy (Lv A' κ) c (interp f (valSeq g p)) z → DefAt r ⟨V⟩ g w (opair c p)
        (opair (snoc f α) z) := fun {f z} hf hfα hz hd => by
    unfold DefAt
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair, lastV_snoc hN hf.1 hα, h.eq,
      interp_congr hN h.base.notMem hpN fun i hi => app_snoc_of_mem hf.1 hα hi]
    have h4 := h.interp_mem_Lv hαO (Subset.refl α) hN ⟨hf.1.isFn.isFunc hfα, hf.2⟩ hpN
    exact ⟨hz, fun y hy => by
      rw [hr c hc _ (snoc_mem_FinSeq h4 hy)]
      exact hd.2 y (Lv_mono (hκ.1 _ (h.model.subset _ hα)) _ hy)⟩
  have h4 := hrd he heα hxL hx
  have h4' := hrd he' heα' (Lv_mono hβα _ hxβ) hx'
  -- a condition that forces the first definition
  obtain ⟨F, hF, hF'⟩ := exists_forces_params (absProp_defAt h.fn).up
  have hC := h.model.cor h.model h.gen.base.notMem (seqPairs_subset hE hE')
    (presMem_seqPairs (isOrd_of_mem_omega hN') hE hE')
  have hAρ : idR A ⊆ idR A ∪ seqPairs (succ N) (snoc e α) (snoc e' α) := fun z hz =>
    mem_union.2 (.inl hz)
  have hfix : ∀ y, y ∈ A ∪ omega → opair y y ∈
      corCl (Lv A κ) (Lv A κ) (idR A ∪ seqPairs (succ N) (snoc e α) (snoc e' α)) := fun y hy =>
    IsPowBase.diag_mem hC hZ hZ hAρ hy
  have h5 := opair_opair_mem_corCl hC hZ hZ (diag_mem_corCl hC hZ hZ hc)
    (IsPowBase.diag_mem_FinSeq hC hZ hZ hAρ hp)
  have h6 := opair_mem_corCl_of_seqs hC hZ hZ hN' hE.1.isFn hE'.1.isFn fun k hk =>
    hC.subset_corCl _ (mem_union.2 (.inr (opair_mem_seqPairs hk)))
  have hxM : x ∈ Lv A κ := ord_subset_Lv A hκ _ hxκ
  have hfst : ∀ {a b : V}, opair a b ∈ corCl (Lv A κ) (Lv A κ)
      (idR A ∪ seqPairs (succ N) (snoc e α) (snoc e' α)) → a ∈ Lv A κ := hC.corCl.fst_mem
  have hsnd : ∀ {a b : V}, opair a b ∈ corCl (Lv A κ) (Lv A κ)
      (idR A ∪ seqPairs (succ N) (snoc e α) (snoc e' α)) → b ∈ Lv A κ := hC.corCl.snd_mem
  have hforce : ∀ {f z : V} (hf : f ∈ Lv A κ) (hz : z ∈ Lv A κ),
      DefAt r ⟨V⟩ g w (opair c p) (opair f z) ↔ ∃ q : setSub (Lv A κ), (q : V) ∈ g ∧
        F ⟨setSub (Lv A κ)⟩ ![⟨P, mem_Lv hZ h.gen.memP⟩, ⟨R, mem_Lv hZ h.gen.memR⟩, q,
          ⟨w, mem_Lv hZ h.param⟩, ⟨opair c p, hfst h5⟩, opair ⟨f, hf⟩ ⟨z, hz⟩] :=
    fun {f z} hf hz => by
      rw [← h.gen.iff_exists_forces (absProp_defAt h.fn) hF' hκ hZ]
      rw [show ((opair ⟨f, hf⟩ ⟨z, hz⟩ : setSub (Lv A κ)) : V) = opair f z from
        (setEmb hZ.1).map_opair _ _]
  obtain ⟨q, hq, h7⟩ := (hforce (hfst h6) hxM).1 h4
  have hqq := hfix q (h.gen.base.isTrans _ h.gen.memP _ (h.gen.sub q hq))
  -- the image of `x`
  have hu : ∀ {f z : V}, DefAt r ⟨V⟩ g w (opair c p) (opair f z) → ∀ {z' : V},
      DefAt r ⟨V⟩ g w (opair c p) (opair f z') → z = z' := fun {f z} h8 {z'} h9 => by
    unfold DefAt at h8 h9
    simp only [pfst_opair, psnd_opair] at h8 h9
    exact h8.unique h9
  have hP : UP fun B (v : Fin 7 → B) => F B ![v 0, v 1, v 2, v 3, v 4, opair (v 5) (v 6)] :=
    (hF.subst (t := ![fun _ v => v 0, fun _ v => v 1, fun _ v => v 2, fun _ v => v 3,
      fun _ v => v 4, fun _ v => opair (v 5) (v 6)]) fun i => by
        fin_cases i <;> dsimp <;> prove_up).congr fun B c => iff_of_eq (congrArg _ (funext
          fun i => by fin_cases i <;> rfl))
  obtain ⟨x₂, h8⟩ := exists_image_of_up hC hZ hP
    (v := ![P, R, q, w, opair c p, snoc e α]) (v' := ![P, R, q, w, opair c p, snoc e' α])
    (fun i => by
      fin_cases i
      exacts [hfix P h.gen.memP, hfix R h.gen.memR, hqq, hfix w h.param, h5, h6])
    (fun i => by
      fin_cases i
      exacts [mem_Lv hZ h.gen.memP, mem_Lv hZ h.gen.memR, q.2, mem_Lv hZ h.param, hfst h5,
        hfst h6]) (x := ⟨x, hxM⟩) fun z => by
      constructor
      · intro h9
        exact Subtype.ext (hu ((hforce (hfst h6) z.2).2 ⟨q, hq, h9⟩) h4)
      · rintro rfl; exact h7
  obtain ⟨d, q₀, hd, hq₀, h9, h10⟩ := opair_mem_corCl.1 h8
  obtain ⟨p₂, hp₂, h11, h12⟩ := exists_interp_of_seqPairs h.gen.base.notMem hN' hq₀
  obtain ⟨hl, hL⟩ := h.model.exists_limit_index h.inacc.1.isCard h.inacc.2.1 h.ot_eq
  obtain rfl : x = x₂ := (h.model.isRem h.gen.base.notMem hl hL).remarkable (succ N) m (snoc e α)
    (snoc e' α) d p₂ x x₂ hN' (mem_succ.2 (.inl hm)) hE hE' (fun i hi => by
      have hiN := (isOrd_of_mem_omega hN).1 _ hm _ hi
      rw [app_snoc_of_mem he.1 hα hiN, app_snoc_of_mem he'.1 hα hiN, hee i hi]) hd hp₂
    (h11 ▸ h9) (h12 ▸ h10) (by rwa [app_snoc_of_mem he.1 hα hm])
  -- the condition forces the second definition
  refine hu ((hforce (hsnd h6) hxM).2 ⟨q, hq, ?_⟩) h4'
  refine (hC.corCl.up_iff hF fun i => ?_).1 h7
  fin_cases i
  exacts [hfix P h.gen.memP, hfix R h.gen.memR, hqq, hfix w h.param, h5, by
    have h13 := opair_opair_mem_corCl hC hZ hZ h6 h8
    rwa [← show ((opair ⟨snoc e α, hfst h6⟩ ⟨x, hxM⟩ : setSub (Lv A κ)) : V) =
      opair (snoc e α) x from (setEmb hZ.1).map_opair _ _,
      ← show ((opair ⟨snoc e' α, hsnd h6⟩ ⟨x, hxM⟩ : setSub (Lv A κ)) : V) =
      opair (snoc e' α) x from (setEmb hZ.1).map_opair _ _] at h13]

/-- A finite sequence of elements of `A'` and natural numbers below `N` is given by names. -/
theorem exists_names (hN : N ∈ (omega : V)) (hp : p ∈ FinSeq (A' ∪ N)) :
    ∃ q, q ∈ FinSeq (A ∪ omega) ∧ valSeq g q = p :=
  exists_valSeq_eq h.gen.base.notMem h.names (FinSeq_mono (fun z hz => mem_union.2
    ((mem_union.1 hz).imp id (mem_omega_subset hN z))) _ hp)

/-- The indiscernibles for `L_κ(A)` are remarkable indiscernibles for `L_κ(A')`. -/
theorem isRem : IsRem A' κ I where
  subset := h.model.subset
  unbounded := h.model.unbounded h.isLim_ot
  indisc N e e' c p hN he he' hc hp := by
    obtain ⟨q, hq, rfl⟩ := h.exists_names hN hp
    obtain ⟨ζ, hζ, h1⟩ := he.exists_above h.model.isOrd_mem h.isLim_ot hN
    have h2 := he.snoc_of hN hζ h1
    rw [h.interp_mem_Sat_iff hN he hc hq hp h.model h2,
      h.interp_mem_Sat_iff hN he' hc hq hp h.model h2]
  remarkable N m e e' c p x x' hN hm he he' hee hc hp hx hx' hxm := by
    obtain ⟨q, hq, rfl⟩ := h.exists_names hN hp
    exact h.remarkable hN hm he he' hee hc hq hp hx hx' hxm

/-- **The sharp of `A'` in the extension** exists: it is the theory of the indiscernibles for
`L_κ(A)` in `L_κ(A')`. -/
theorem isEMTheory : IsEMTheory A' (emTh A' κ I) :=
  h.isRem.isEMTheory h.isOrd (dc_of_choice V) h.base (h.inacc.isZFs_Lv h.mem_Vs') fun _ hδ hδ' =>
    h.ot_eq ▸ subset_of_leC_omega h.inacc.1.isCard h.inacc.2.1 hδ hδ'

/-- The sentences of the sharp of `A'` are those that are true in a level of `L(A')` for some
increasing sequence of indiscernibles of a model `Γ(S, α)`. -/
theorem mem_emTh_iff (hN : N ∈ (omega : V)) (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ omega))
    (hpN : valSeq g p ∈ FinSeq (A' ∪ N)) (hE' : IsEM A S β' I') (he' : IsIncr e' (succ N) I') :
    opair c (valSeq g p) ∈ emTh A' κ I ↔ TruthAt r ⟨V⟩ g w (opair c p) e' := by
  obtain ⟨e, he, -⟩ := exists_isIncr h.model.isOrd_mem (isOrd_of_mem_omega hN)
    (h.ot_eq ▸ h.isOrd.1 _ (h.isOrd.1 _ h.inacc.2.1 _ hN))
  rw [h.isRem.mem_emTh_iff h.base.notMem hN he hc hpN, h.interp_mem_Sat_iff hN he hc hp hpN hE' he']

end Data

end IsGenOver

end Larson2012
