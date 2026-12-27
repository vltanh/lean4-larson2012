module

public import Larson2012.Basic.SetTheory.DefinableHulls
public import Larson2012.Sharps.ModelIndiscernibles

/-!
# The theory of a model satisfies the conditions on terms (Section 7)

Let the transitive set `M` with the assignment `σ` be a model of the theory `B` (`IsTermMod`). Then
the relations between terms that are defined from `B` satisfy the conditions of `IsThy` that do not
concern the reals and the indiscernibles. Each condition is a statement about the values of the
terms in `M` (`IsTermMod.exists_vals_of_top`).

* The relation `Tr` is a truth definition, and separation and collection hold if `M` is a model
  of ZF.
* `IsTermMod.const_iff`, `IsTermMod.defn_iff`: the conditions on constants and on definitions.
* `IsTermMod.ax_mem`: the axioms belong to `B` if `M` is a model of ZF and `V = L(ℝ)`.
* `IsTermMod.exists_hfTerm`: every hereditarily finite set has a term.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {B C C' F F' K M X a b c c' d e i j k q q' r s s' t v w x y z σ : V}

/-- The finite functions `C`, `F` and the sequence `q` represent a finite sequence of terms. -/
theorem exists_rep_of_isTup (hq : q ∈ FinSeq X)
    (h : IsTup C F (dom q)) : ∃ w, w ∈ FinSeq (prod (Vs omega) (FinSeq X)) ∧ Rep C F q w ∧
      ∀ i, i ∈ dom C → app w i = opair (app C i) (assign q (app F i)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = lam (dom C) fun i => opair (app C i) (assign q (app F i)) := ⟨_, rfl⟩
  have h1 : IsFn w (dom C) := hw ▸ isFn_lam _
  have h2 : ∀ i, i ∈ dom C → app w i = opair (app C i) (assign q (app F i)) :=
    fun i hi => hw ▸ app_lam hi
  obtain ⟨hd, Y, hY, h3, h4, h5⟩ := h
  have h6 : ∀ i, i ∈ dom C → assign q (app F i) ∈ FinSeq X := fun i hi =>
    mem_FinSeq_of_isFunc (h5 i hi).1 ((isFn_assign q _).isFunc fun j hj => by
      rw [app_assign hj]; exact (mem_FinSeq_dom hq).2.app_mem ((h5 i hi).2.app_mem hj))
  have h7 : ∀ i, i ∈ dom C → app C i ∈ Vs (omega : V) := fun i hi =>
    isTrans_Vs isOrd_omega _ hY _ (h3.app_mem hi)
  refine ⟨w, mem_FinSeq_of_isFunc hd (h1.isFunc fun i hi => ?_), ⟨h1.dom_eq.symm,
    ⟨hd, Y, hY, h3, h4, h5⟩, fun i hi => ?_⟩, h2⟩
  · rw [h2 i hi]; exact opair_mem_prod.2 ⟨h7 i hi, h6 i hi⟩
  · rw [h1.dom_eq] at hi
    rw [h2 i hi, pfst_opair, psnd_opair]
    exact (isTm_iff (h6 i hi) hq ⟨hd, Y, hY, h3, h4, h5⟩ hi).2 ⟨rfl, rfl⟩

/-- The formula with the code `cEmp` defines the empty set in a transitive set. -/
theorem defBy_cEmp (hM : IsTrans M) (h' : ∅ ∈ M) : DefBy M cEmp ∅ x ↔ x = ∅ := by
  have h0 := empty_mem_FinSeq M
  have key : ∀ z, z ∈ M → (snoc ∅ z ∈ Sat M cEmp ↔ z = ∅) := fun z hz => by
    have h1 := snoc_mem_FinSeq h0 hz
    rw [cEmp, mem_Sat_cAll h1]
    constructor
    · intro h2
      refine eq_empty_iff.2 fun y hy => ?_
      obtain ⟨h4, h5, h6⟩ := IsTermMod.app_snoc_snoc hz (hM _ hz y hy)
      have h3 := h2 y (hM _ hz y hy)
      rw [mem_Sat_cNot h4, mem_Sat_cMem h4, h5, h6] at h3
      exact h3 hy
    · rintro rfl y hy
      obtain ⟨h4, h5, h6⟩ := IsTermMod.app_snoc_snoc hz hy
      rw [mem_Sat_cNot h4, mem_Sat_cMem h4, h5, h6]
      exact notMem_empty y
  constructor
  · rintro ⟨h1, h2⟩
    exact (key x h1).1 ((h2 x h1).2 rfl)
  · rintro rfl
    exact ⟨h', key⟩

namespace IsTermMod

variable (h : IsTermMod X B M σ)
include h

theorem tr_iff_of_rep (hq : q ∈ FinSeq X) (hw : w ∈ FinSeq (prod (Vs omega) (FinSeq X)))
    (hR : Rep C F q w) (hv : Vals M σ w v) (hd : d ∈ Vs (omega : V)) :
    Tr B d C F q ↔ v ∈ Sat M d := by
  rw [h.tr_iff hq hw hR hd]
  exact ⟨fun ⟨v', h1, h2⟩ => h1.unique hv ▸ h2, fun h1 => ⟨v, hv, h1⟩⟩

omit h in
theorem mem_Sat_cTop (hv : v ∈ FinSeq M) : v ∈ Sat M cTop := by rw [cTop, mem_Sat_cEq hv]

/-- **The values of the terms.** If the terms that `C`, `F` and `q` represent define elements, then
truth for these terms is truth in `M` for the sequence `v` of the elements. -/
theorem exists_vals_of_top (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V))
    (hq : q ∈ FinSeq X) (h1 : Tr B cTop C F q) : ∃ v, v ∈ FinSeq M ∧ dom v = dom C ∧
      (∀ i, i ∈ dom C → DefBy M (app C i) (assign σ (assign q (app F i))) (app v i)) ∧
      (∀ d, d ∈ Vs (omega : V) → (Tr B d C F q ↔ v ∈ Sat M d)) ∧
      ∀ d c s x, d ∈ Vs (omega : V) → c ∈ Vs (omega : V) → s ∈ FinSeq X →
        DefBy M c (assign σ s) x → (TrE (FinSeq X) B d C F q c s ↔ snoc v x ∈ Sat M d) := by
  have hT : IsTup C F (dom q) := by obtain ⟨K, -, rfl, h2, -⟩ := h1; exact h2
  obtain ⟨w, hw, hR, h2⟩ := exists_rep_of_isTup hq hT
  obtain ⟨v, hv, -⟩ := (h.tr_iff hq hw hR cTop_mem).1 h1
  refine ⟨v, hv.1, hv.2.1.trans hR.1.symm, fun i hi => ?_,
    fun d hd => h.tr_iff_of_rep hq hw hR hv hd, fun d c s x hd hc hs hx => ?_⟩
  · have h3 := hv.2.2 i (hR.1 ▸ hi)
    rwa [h2 i hi, pfst_opair, psnd_opair] at h3
  · rw [h.trE_iff hC hF hq hw hR hd hc hs]
    exact ⟨fun ⟨v', y, h3, h4, h5⟩ => by rwa [hv.unique h3, hx.unique h4],
      fun h3 => ⟨v, x, hv, hx, h3⟩⟩

/-! ### The conditions on the truth definition -/

/-- Truth depends only on the terms and not on their representation. -/
theorem tr_congr (hq : q ∈ FinSeq X) (hq' : q' ∈ FinSeq X) (hC : dom C' = dom C)
    (hT : IsTup C' F' (dom q')) (hE : ∀ i, i ∈ dom C → app C' i = app C i ∧
      dom (app F' i) = dom (app F i) ∧
        ∀ j, j ∈ dom (app F i) → app q' (app (app F' i) j) = app q (app (app F i) j))
    (hd : d ∈ Vs (omega : V)) (h1 : Tr B d C F q) : Tr B d C' F' q' := by
  obtain ⟨w, hw, hR, h2⟩ := exists_rep_of_isTup hq
    (by obtain ⟨K, -, rfl, h2, -⟩ := h1; exact h2)
  refine (h.tr_iff hq' hw ⟨hC.trans hR.1, hT, fun i hi => ?_⟩ hd).2 ((h.tr_iff hq hw hR hd).1 h1)
  have hi' : i ∈ dom C := hR.1 ▸ hi
  obtain ⟨h3, h4, h5⟩ := hE i hi'
  rw [h2 i hi', pfst_opair, psnd_opair]
  exact ⟨h3, by rw [dom_assign, h4], fun j hj => by
    rw [h4] at hj; rw [h5 j hj, app_assign hj]⟩

/-- Finitely many terms define elements if each of them does. -/
theorem tr_top_iff (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X) :
    Tr B cTop C F q ↔ (∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ IsTup C F K) ∧
      ∀ i, i ∈ dom C → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X →
        IsTm C F q i c s → Gd (FinSeq X) B c s := by
  constructor
  · intro h1
    have h1' := h1
    obtain ⟨K, hK, hqK, hT, -⟩ := h1'
    refine ⟨⟨K, hK, hqK, hT⟩, fun i hi c hc s hs h2 => ?_⟩
    obtain ⟨v, -, -, h3, -, -⟩ := h.exists_vals_of_top hC hF hq h1
    obtain ⟨rfl, rfl⟩ := (isTm_iff hs hq (hqK ▸ hT) hi).1 h2
    exact (h.gd_iff hc hs).2 ⟨_, h3 i hi⟩
  · rintro ⟨⟨K, -, rfl, hT⟩, h1⟩
    obtain ⟨w, hw, hR, h2⟩ := exists_rep_of_isTup hq hT
    have hwd := mem_FinSeq_dom hw
    obtain ⟨v, hv, h3⟩ := exists_fn_of_mem_omega (R := fun i x =>
      DefBy M (pfst (app w i)) (assign σ (psnd (app w i))) x) hwd.1 fun i hi => by
        obtain ⟨c, s, hc, hs, h4⟩ := mem_prod.1 (hwd.2.app_mem hi)
        have h5 := hR.2.2 i hi
        rw [h4, pfst_opair, psnd_opair] at h5 ⊢
        exact (h.gd_iff hc hs).1 (h1 i (hR.1 ▸ hi) c hc s hs h5)
    have hvM : v ∈ FinSeq M := mem_FinSeq_of_isFunc hwd.1 (hv.isFunc fun i hi => (h3 i hi).1)
    exact (h.tr_iff hq hw hR cTop_mem).2 ⟨v, ⟨hvM, hv.dom_eq, h3⟩, mem_Sat_cTop hvM⟩

section Top

variable (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X)
include hC hF hq

omit hC hF in
theorem tr_top (hd : d ∈ Vs (omega : V)) (h1 : Tr B d C F q) : Tr B cTop C F q := by
  obtain ⟨w, hw, hR, -⟩ := exists_rep_of_isTup hq (by obtain ⟨K, -, rfl, h2, -⟩ := h1; exact h2)
  obtain ⟨v, hv, -⟩ := (h.tr_iff hq hw hR hd).1 h1
  exact (h.tr_iff hq hw hR cTop_mem).2 ⟨v, hv, mem_Sat_cTop hv.1⟩

theorem tr_shape (hd : d ∈ Vs (omega : V)) (h1 : Tr B d C F q) : IsShape d := by
  obtain ⟨v, -, -, -, h2, -⟩ := h.exists_vals_of_top hC hF hq (h.tr_top hq hd h1)
  by_contra h3
  exact not_mem_Sat_of_not_isShape hd h3 ((h2 d hd).1 h1)

variable (h1 : Tr B cTop C F q)
include h1

theorem tr_imp (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    Tr B (cImp a b) C F q ↔ (Tr B a C F q → Tr B b C F q) := by
  obtain ⟨v, hv, -, -, h2, -⟩ := h.exists_vals_of_top hC hF hq h1
  rw [h2 _ (cImp_mem ha hb), h2 _ ha, h2 _ hb, mem_Sat_cImp hv]

theorem tr_all (ha : a ∈ Vs (omega : V)) : Tr B (cAll a) C F q ↔ ∀ c, c ∈ Vs (omega : V) →
    ∀ s, s ∈ FinSeq X → Gd (FinSeq X) B c s → TrE (FinSeq X) B a C F q c s := by
  obtain ⟨v, hv, -, -, h2, h3⟩ := h.exists_vals_of_top hC hF hq h1
  rw [h2 _ (cAll_mem ha), mem_Sat_cAll hv]
  refine ⟨fun h4 c hc s hs h5 => ?_, fun h4 x hx => ?_⟩
  · obtain ⟨x, hx⟩ := (h.gd_iff hc hs).1 h5
    exact (h3 a c s x ha hc hs hx).2 (h4 x hx.1)
  · obtain ⟨c, s, hc, hs, h5⟩ := h.onto x hx
    exact (h3 a c s x ha hc hs h5).1 (h4 c hc s hs ((h.gd_iff hc hs).2 ⟨x, h5⟩))

/-- Every variable has a term for its value. -/
theorem exists_sel (h0 : ∅ ∈ M) : ∃ v, v ∈ FinSeq M ∧
    (∀ d, d ∈ Vs (omega : V) → (Tr B d C F q ↔ v ∈ Sat M d)) ∧
    (∀ i c s, s ∈ FinSeq X → Sel C F q i c s → DefBy M c (assign σ s) (app v i)) ∧
    ∀ i, ∃ c s, c ∈ Vs (omega : V) ∧ s ∈ FinSeq X ∧ Sel C F q i c s := by
  obtain ⟨v, hv, hvd, h2, h3, -⟩ := h.exists_vals_of_top hC hF hq h1
  have hT : IsTup C F (dom q) := by obtain ⟨K, -, rfl, h2, -⟩ := h1; exact h2
  refine ⟨v, hv, h3, fun i c s hs h4 => ?_, fun i => ?_⟩
  · rcases h4 with ⟨hi, h4⟩ | ⟨hi, rfl, h4⟩
    · obtain ⟨rfl, rfl⟩ := (isTm_iff hs hq hT hi).1 h4
      exact h2 i hi
    · obtain rfl := eq_empty_of_dom hs h4
      rw [app_eq_empty_of_notMem (hvd.symm ▸ hi), eq_empty_of_dom (assign_mem h.app_mem hs)
        (by rw [dom_assign, h4])]
      exact (defBy_cEmp h.trans h0).2 rfl
  · by_cases hi : i ∈ dom C
    · obtain ⟨w, hw, hR, h4⟩ := exists_rep_of_isTup hq hT
      obtain ⟨c, s, hc, hs, h5⟩ := mem_prod.1 ((mem_FinSeq_dom hw).2.app_mem (hR.1 ▸ hi))
      have h6 := hR.2.2 i (hR.1 ▸ hi)
      rw [h5, pfst_opair, psnd_opair] at h6
      exact ⟨c, s, hc, hs, .inl ⟨hi, h6⟩⟩
    · exact ⟨cEmp, ∅, cEmp_mem, empty_mem_FinSeq _, .inr ⟨hi, rfl, dom_empty_eq⟩⟩

theorem tr_mem (h0 : ∅ ∈ M) (hi : i ∈ Vs (omega : V)) (hj : j ∈ Vs (omega : V)) :
    Tr B (cMem i j) C F q ↔ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq X ∧
      ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ FinSeq X ∧
        Sel C F q i c s ∧ Sel C F q j c' s' ∧ Mem (FinSeq X) B c s c' s' := by
  obtain ⟨v, hv, h2, h3, h4⟩ := h.exists_sel hC hF hq h1 h0
  rw [h2 _ (cMem_mem hi hj), mem_Sat_cMem hv]
  constructor
  · intro h5
    obtain ⟨c, s, hc, hs, h6⟩ := h4 i
    obtain ⟨c', s', hc', hs', h7⟩ := h4 j
    exact ⟨c, hc, s, hs, c', hc', s', hs', h6, h7,
      (h.mem_iff_mem hc hs hc' hs' (h3 i c s hs h6) (h3 j c' s' hs' h7)).2 h5⟩
  · rintro ⟨c, hc, s, hs, c', hc', s', hs', h6, h7, h8⟩
    exact (h.mem_iff_mem hc hs hc' hs' (h3 i c s hs h6) (h3 j c' s' hs' h7)).1 h8

theorem tr_eq (h0 : ∅ ∈ M) (hi : i ∈ Vs (omega : V)) (hj : j ∈ Vs (omega : V)) :
    Tr B (cEq i j) C F q ↔ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq X ∧
      ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ FinSeq X ∧
        Sel C F q i c s ∧ Sel C F q j c' s' ∧ Eqv (FinSeq X) B c s c' s' := by
  obtain ⟨v, hv, h2, h3, h4⟩ := h.exists_sel hC hF hq h1 h0
  rw [h2 _ (cEq_mem hi hj), mem_Sat_cEq hv]
  constructor
  · intro h5
    obtain ⟨c, s, hc, hs, h6⟩ := h4 i
    obtain ⟨c', s', hc', hs', h7⟩ := h4 j
    exact ⟨c, hc, s, hs, c', hc', s', hs', h6, h7,
      (h.eqv_iff_eq hc hs hc' hs' (h3 i c s hs h6) (h3 j c' s' hs' h7)).2 h5⟩
  · rintro ⟨c, hc, s, hs, c', hc', s', hs', h6, h7, h8⟩
    exact (h.eqv_iff_eq hc hs hc' hs' (h3 i c s hs h6) (h3 j c' s' hs' h7)).1 h8

/-! ### Separation and collection -/

/-- The subset of an element of `M` that a formula defines from the values of the terms. -/
theorem tr_separation (hZ : IsZFs M) (hd : d ∈ Vs (omega : V)) (ha : a ∈ Vs (omega : V))
    (hr : r ∈ FinSeq X) (h2 : Gd (FinSeq X) B a r) :
    ∃ b, b ∈ Vs (omega : V) ∧ ∃ t, t ∈ FinSeq X ∧ Gd (FinSeq X) B b t ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → Gd (FinSeq X) B c s →
        (Mem (FinSeq X) B c s b t ↔ Mem (FinSeq X) B c s a r ∧ TrE (FinSeq X) B d C F q c s) := by
  obtain ⟨v, hv, -, -, -, h3⟩ := h.exists_vals_of_top hC hF hq h1
  obtain ⟨x, hx⟩ := (h.gd_iff ha hr).1 h2
  obtain ⟨D, hD⟩ : ∃ D, ∀ z, z ∈ D ↔ z ∈ M ∧ snoc v z ∈ Sat M d :=
    ⟨sep M fun z => snoc v z ∈ Sat M d, fun z => mem_sep (by prove_def)⟩
  have hDM : D ∈ PDef M := mem_PDef.2 ⟨fun z hz => ((hD z).1 hz).1, d, hd, v, hv, fun z hz =>
    (hD z).trans (and_iff_right hz)⟩
  obtain ⟨b, t, hb, ht, h4⟩ := h.onto _ ((hZ.2.2.2.2.2 D hDM).1 x hx.1)
  refine ⟨b, hb, t, ht, (h.gd_iff hb ht).2 ⟨_, h4⟩, fun c hc s hs h5 => ?_⟩
  obtain ⟨z, hz⟩ := (h.gd_iff hc hs).1 h5
  rw [h.mem_iff_mem hc hs hb ht hz h4, h.mem_iff_mem hc hs ha hr hz hx, h3 d c s z hd hc hs hz,
    mem_inter, hD, and_iff_right hz.1]

theorem tr_collection (hZ : IsZFs M) (hd : d ∈ Vs (omega : V)) (ha : a ∈ Vs (omega : V))
    (hr : r ∈ FinSeq X) (h2 : Gd (FinSeq X) B a r)
    (h3 : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → Mem (FinSeq X) B c s a r →
      ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ FinSeq X ∧ ∃ e, e ∈ Vs (omega : V) ∧
        ∃ t, t ∈ FinSeq X ∧ Tr₃ (FinSeq X) B (code opairF.{u}) e t c s c' s' ∧
          TrE (FinSeq X) B d C F q e t) :
    ∃ b, b ∈ Vs (omega : V) ∧ ∃ v, v ∈ FinSeq X ∧ Gd (FinSeq X) B b v ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → Mem (FinSeq X) B c s a r →
        ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ FinSeq X ∧ Mem (FinSeq X) B c' s' b v ∧
          ∃ e, e ∈ Vs (omega : V) ∧ ∃ t, t ∈ FinSeq X ∧
            Tr₃ (FinSeq X) B (code opairF.{u}) e t c s c' s' ∧ TrE (FinSeq X) B d C F q e t := by
  obtain ⟨v, hv, -, -, -, h4⟩ := h.exists_vals_of_top hC hF hq h1
  obtain ⟨x, hx⟩ := (h.gd_iff ha hr).1 h2
  obtain ⟨D, hD⟩ : ∃ D, ∀ z, z ∈ D ↔ z ∈ M ∧ snoc v z ∈ Sat M d :=
    ⟨sep M fun z => snoc v z ∈ Sat M d, fun z => mem_sep (by prove_def)⟩
  have hDM : D ∈ PDef M := mem_PDef.2 ⟨fun z hz => ((hD z).1 hz).1, d, hd, v, hv, fun z hz =>
    (hD z).trans (and_iff_right hz)⟩
  obtain ⟨y, hy, h5⟩ := (hZ.2.2.2.2.2 D hDM).2 x hx.1 fun z hz => by
    obtain ⟨c, s, hc, hs, h5⟩ := h.onto z (h.trans _ hx.1 z hz)
    obtain ⟨c', hc', s', hs', e, he, t, ht, h6, h7⟩ := h3 c hc s hs
      ((h.mem_iff_mem hc hs ha hr h5 hx).2 hz)
    obtain ⟨p, z', w, h8, h9, h10, -⟩ := (h.tr₃_code_iff _ he ht hc hs hc' hs').1 h6
    obtain rfl := (h.opair_iff_eq he ht hc hs hc' hs' h8 h5 h10).1 h6
    exact ⟨w, h10.1, (hD _).2 ⟨h8.1, (h4 d e t _ hd he ht h8).1 h7⟩⟩
  obtain ⟨b, t, hb, ht, h6⟩ := h.onto y hy
  refine ⟨b, hb, t, ht, (h.gd_iff hb ht).2 ⟨_, h6⟩, fun c hc s hs h7 => ?_⟩
  obtain ⟨z, x', h8, h9, h10⟩ := (h.mem_iff hc hs ha hr).1 h7
  obtain ⟨w, hw, h11⟩ := h5 z (hx.unique h9 ▸ h10)
  obtain ⟨h12, h13⟩ := (hD _).1 h11
  obtain ⟨c', s', hc', hs', h14⟩ := h.onto w (h.trans _ hy w hw)
  obtain ⟨e, t', he, ht', h15⟩ := h.onto _ h12
  exact ⟨c', hc', s', hs', (h.mem_iff_mem hc' hs' hb ht h14 h6).2 hw, e, he, t', ht',
    (h.opair_iff_eq he ht' hc hs hc' hs' h15 h8 h14).2 rfl, (h4 d e t' _ hd he ht' h15).2 h13⟩

end Top

/-! ### Equality, membership and constants -/

theorem eqv_mem_left (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (h1 : Eqv (FinSeq X) B c s c' s') : ∀ b, b ∈ Vs (omega : V) →
      ∀ r, r ∈ FinSeq X → (Mem (FinSeq X) B b r c s ↔ Mem (FinSeq X) B b r c' s') ∧
        (Mem (FinSeq X) B c s b r ↔ Mem (FinSeq X) B c' s' b r) := by
  intro b hb r hr
  obtain ⟨x, hx, hx'⟩ := (h.eqv_iff hc hs hc' hs').1 h1
  have key : ∀ {y}, DefBy M c (assign σ s) y ↔ DefBy M c' (assign σ s') y := fun {y} =>
    ⟨fun h2 => hx.unique h2 ▸ hx', fun h2 => hx'.unique h2 ▸ hx⟩
  simp only [h.mem_iff hb hr hc hs, h.mem_iff hb hr hc' hs', h.mem_iff hc hs hb hr,
    h.mem_iff hc' hs' hb hr, key, and_self]

theorem eqv_of_forall (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (h1 : Gd (FinSeq X) B c s) (h2 : Gd (FinSeq X) B c' s')
    (h3 : ∀ b, b ∈ Vs (omega : V) → ∀ r, r ∈ FinSeq X → Gd (FinSeq X) B b r →
      (Mem (FinSeq X) B b r c s ↔ Mem (FinSeq X) B b r c' s')) : Eqv (FinSeq X) B c s c' s' := by
  obtain ⟨x, hx⟩ := (h.gd_iff hc hs).1 h1
  obtain ⟨y, hy⟩ := (h.gd_iff hc' hs').1 h2
  have key : ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y) := fun z hz => by
    obtain ⟨b, r, hb, hr, h4⟩ := h.onto z hz
    rw [← h.mem_iff_mem hb hr hc hs h4 hx, ← h.mem_iff_mem hb hr hc' hs' h4 hy]
    exact h3 b hb r hr ((h.gd_iff hb hr).2 ⟨z, h4⟩)
  exact (h.eqv_iff_eq hc hs hc' hs' hx hy).2 (SetModel.ext fun z =>
    ⟨fun hz => (key z (h.trans _ hx.1 z hz)).1 hz, fun hz => (key z (h.trans _ hy.1 z hz)).2 hz⟩)

/-- The terms for the entries of `q` have the values `σ(q(i))`. -/
theorem defBy_term_const (hq : q ∈ FinSeq X) (hi : i ∈ dom q) (hc : c = cVar)
    (hs : dom s = num 1) (h1 : app s ∅ = i) :
    DefBy M c (assign σ (assign q s)) y ↔ y = app σ (app q i) := by
  have h2 := (mem_FinSeq_dom hq).2.app_mem hi
  have h3 : assign q s = snoc ∅ (app q i) := by
    obtain ⟨h4, h5, h6⟩ := singleton_seq h2
    refine (isFn_assign q s).ext (hs.symm ▸ h5 ▸ (mem_FinSeq_dom h4).2.isFn) fun j hj => ?_
    rw [app_assign hj]
    rw [hs] at hj
    rcases mem_succ.1 hj with hj | rfl
    · exact (notMem_empty j hj).elim
    · change app q (app s ∅) = app (snoc ∅ (app q i)) ∅
      rw [h1, h6]
  rw [hc, h3]
  exact h.defBy_const h2

/-! ### Constants, definitions and axioms -/

/-- The sentences in the theory are those that hold of the constants. -/
theorem const_iff (hq : q ∈ FinSeq X) (hC : dom q = dom C) (hT : IsTup C F (dom q))
    (h1 : ∀ i, i ∈ dom C → app C i = cVar ∧ app F i = snoc ∅ i) (hd : d ∈ Vs (omega : V)) :
    opair d q ∈ B ↔ Tr B d C F q := by
  obtain ⟨w, hw, hR, h2⟩ := exists_rep_of_isTup hq hT
  have hv : Vals M σ w (assign σ q) := by
    refine ⟨assign_mem h.app_mem hq, by rw [dom_assign, hC, hR.1], fun i hi => ?_⟩
    have hi' : i ∈ dom C := hR.1 ▸ hi
    have hiq : i ∈ dom q := hC ▸ hi'
    obtain ⟨h3, h4⟩ := h1 i hi'
    obtain ⟨-, h5, h6⟩ := singleton_seq hiq
    rw [h2 i hi', pfst_opair, psnd_opair, app_assign hiq]
    exact (h.defBy_term_const hq hiq h3 (h4 ▸ h5) (h4 ▸ h6)).2 rfl
  rw [h.tr_iff_of_rep hq hw hR hv hd]
  exact h.truth d q hd hq

/-- A term is the element that its formula defines. -/
theorem defn_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (h1 : Gd (FinSeq X) B c s) (h1' : Gd (FinSeq X) B c' s')
    (hq : q ∈ FinSeq X) (hC : dom C = succ (dom s)) (hT : IsTup C F (dom q))
    (h2 : ∀ i, i ∈ dom s → app C i = cVar ∧ dom (app F i) = num 1 ∧
      app q (app (app F i) ∅) = app s i) (h3 : IsTm C F q (dom s) c' s') :
    Tr B c C F q ↔ Eqv (FinSeq X) B c' s' c s := by
  obtain ⟨x, hx⟩ := (h.gd_iff hc hs).1 h1
  obtain ⟨y, hy⟩ := (h.gd_iff hc' hs').1 h1'
  obtain ⟨w, hw, hR, h4⟩ := exists_rep_of_isTup hq hT
  have hsσ := assign_mem h.app_mem hs
  have hv : Vals M σ w (snoc (assign σ s) y) := by
    have hd : dom (snoc (assign σ s) y) = succ (dom s) := by rw [dom_snoc hsσ hy.1, dom_assign]
    refine ⟨snoc_mem_FinSeq hsσ hy.1, by rw [hd, ← hC, hR.1], fun i hi => ?_⟩
    have hi' : i ∈ dom C := hR.1 ▸ hi
    rw [h4 i hi', pfst_opair, psnd_opair]
    rw [hC] at hi'
    rcases mem_succ.1 hi' with hi' | rfl
    · obtain ⟨h5, h6, h7⟩ := h2 i hi'
      have h8 : app (app F i) ∅ ∈ dom q := by
        obtain ⟨-, -, -, -, -, h9⟩ := hT
        exact (h9 i (hC ▸ mem_succ.2 (.inl hi'))).2.app_mem (h6 ▸ mem_succ.2 (.inr rfl))
      rw [app_snoc hsσ hy.1 (by rwa [dom_assign]), app_assign hi']
      exact (h.defBy_term_const hq h8 h5 h6 rfl).2 (by rw [h7])
    · obtain ⟨h5, h6⟩ := (isTm_iff hs' hq hT (hC ▸ mem_succ.2 (.inr rfl))).1 h3
      have h7 := app_snoc_dom hsσ hy.1
      rw [dom_assign] at h7
      rw [h7, ← h5, ← h6]
      exact hy
  rw [h.tr_iff_of_rep hq hw hR hv hc, h.eqv_iff_eq hc' hs' hc hs hy hx]
  exact hx.2 y hy.1

theorem empty_term (h0 : ∅ ∈ M) : Gd (FinSeq X) B cEmp ∅ ∧ ∀ c, c ∈ Vs (omega : V) →
    ∀ s, s ∈ FinSeq X → ¬ Mem (FinSeq X) B c s cEmp ∅ := by
  have h1 := empty_mem_FinSeq X
  have h2 : assign σ ∅ = (∅ : V) := eq_empty_of_dom (assign_mem h.app_mem h1)
    (by rw [dom_assign, dom_empty_eq])
  refine ⟨(h.gd_iff cEmp_mem h1).2 ⟨∅, h2.symm ▸ (defBy_cEmp h.trans h0).2 rfl⟩,
    fun c hc s hs h3 => ?_⟩
  obtain ⟨x, y, -, h4, h5⟩ := (h.mem_iff hc hs cEmp_mem h1).1 h3
  rw [h2, defBy_cEmp h.trans h0] at h4
  exact notMem_empty x (h4 ▸ h5)

/-- The axioms are true in a model of ZF and `V = L(ℝ)`. -/
theorem ax_mem (hZ : IsZFs M) [IsZF (setSub M)]
    (hL : ∀ x : setSub M, InL (Rl (setSub M)) x) : opair (code axF.{u}) ∅ ∈ B := by
  have h1 := empty_mem_FinSeq X
  have h2 : assign σ ∅ = (∅ : V) := eq_empty_of_dom (assign_mem h.app_mem h1)
    (by rw [dom_assign, dom_empty_eq])
  refine (h.truth _ _ (code_mem_Vs _) h1).2 ?_
  rw [h2]
  refine (sq_mem_Sat axF.{u} (c := ![]) fun i => i.elim0).2 ?_
  have h3 := rIn_iff axF.{u} (![] : Fin 0 → setSub M)
  rw [show (fun i => ((![] : Fin 0 → setSub M) i : V)) = ![] from funext fun i => i.elim0] at h3
  rw [h3]
  simp only [axF, BoundedFormula.realize_inf, BoundedFormula.realize_all]
  refine ⟨fun x y => hZ.realize_pairF _, fun x => hZ.realize_unionF _,
    fun x => hZ.realize_powerF _, ?_, ?_, (up_inLReals.{u}.choose_spec ⟨setSub M⟩ ![]).1 hL⟩
  · suffices ∃ w : setSub M, (∃ z : setSub M, z ∈ w ∧ ∀ t : setSub M, t ∉ z) ∧
        ∀ x : setSub M, x ∈ w → ∃ y : setSub M, y ∈ w ∧ ∀ z : setSub M, z ∈ y ↔ z ∈ x ∨ z = x by
      simpa [infF, Fin.snoc] using this
    exact ⟨omega, ⟨∅, empty_mem_omega, notMem_empty⟩, fun x hx =>
      ⟨succ x, succ_mem_omega hx, fun z => mem_succ⟩⟩
  · have h4 : (setSub M) ⊨ axFound :=
      (models_ZF : (setSub M) ⊨ ZF).realize_of_mem _ (by simp [ZF])
    simpa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Fin 0 → _) ![],
      Subsingleton.elim (default : Empty → setSub M) Empty.elim] using h4

/-! ### Terms for the hereditarily finite sets -/

/-- **Every hereditarily finite set has a term.** -/
theorem exists_hfTerm (hZ : IsZFs M) (hw : w ∈ Vs (omega : V)) :
    ∃ c, c ∈ Vs (omega : V) ∧ HFTerm (FinSeq X) B w c := by
  have h0 := empty_mem_FinSeq X
  have hσ0 : assign σ ∅ = (∅ : V) := eq_empty_of_dom (assign_mem h.app_mem h0)
    (by rw [dom_assign, dom_empty_eq])
  -- a level `V_k` with `w ∈ V_k`
  have hrk := (mem_Vs isOrd_omega).1 hw
  obtain ⟨k, hk, hwk⟩ : ∃ k, k ∈ (omega : V) ∧ w ∈ Vs k :=
    ⟨_, succ_mem_omega hrk, (mem_Vs (isOrd_rk w).succ).2 (mem_succ.2 (.inr rfl))⟩
  have hkT := isTrans_Vs (isOrd_of_mem_omega hk)
  have hkV : Vs k ⊆ Vs (omega : V) := fins_subset (Vs_mem_fins hk)
  have h1 : ∀ x, x ∈ Vs k → ∃ c, c ∈ Vs (omega : V) ∧ DefBy M c ∅ x := fun x hx => by
    obtain ⟨c, s, hc, hs, h2⟩ := mem_dhull.1 (Vs_omega_subset_dhull hZ
      (S := ∅) (fun _ h => (notMem_empty _ h).elim) x (hkV x hx))
    obtain rfl := eq_empty_of_dom hs (eq_empty_iff.2 fun i hi =>
      notMem_empty _ ((mem_FinSeq_dom hs).2.app_mem hi))
    exact ⟨c, hc, h2⟩
  -- a finite choice of terms
  obtain ⟨m, hm, f, hf, hfr⟩ := exists_fin_enum (Vs_mem_fins hk)
  obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun i c => app f i ∈ Vs k →
    c ∈ Vs (omega : V) ∧ DefBy M c ∅ (app f i)) hm fun i _ => by
      by_cases h2 : app f i ∈ Vs k
      · obtain ⟨c, h3⟩ := h1 _ h2; exact ⟨c, fun _ => h3⟩
      · exact ⟨∅, fun h3 => (h2 h3).elim⟩
  obtain ⟨G, hG⟩ : ∃ G : V → V, G = fun x => app g (lst fun i => i ∈ m ∧ app f i = x) := ⟨_, rfl⟩
  have hGd : DT fun c : Fin 1 → V => G (c 0) := by subst hG; prove_def
  have hG1 : ∀ x, x ∈ Vs k → G x ∈ Vs (omega : V) ∧ DefBy M (G x) ∅ x := fun x hx => by
    obtain ⟨i, h2⟩ := mem_ran.1 (hfr.symm ▸ hx)
    have hi := (opair_mem_prod.1 (hf.1 _ h2)).1
    have h2 := ((hf.opair_mem_iff hi).1 h2).symm
    have h3 := (lst_spec (P := fun i => i ∈ m ∧ app f i = x) (isOrd_of_mem_omega
      (mem_omega_subset hm _ hi)) ⟨hi, h2⟩).2.1
    have h4 := hg _ h3.1 (h3.2.symm ▸ hx)
    rw [h3.2] at h4
    rw [hG]; exact h4
  obtain ⟨Z, hZ1⟩ : ∃ Z, Z = lam (Vs k) G := ⟨_, rfl⟩
  have hZf : IsFn Z (Vs k) := hZ1 ▸ isFn_lam _ hGd
  have hZa : ∀ x, x ∈ Vs k → app Z x = G x := fun x hx => hZ1 ▸ app_lam hx hGd
  have hZd := hZf.dom_eq
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hGd.subst (t := fun _ => _) fun _ => hf
  refine ⟨G w, (hG1 w hwk).1, Z, ?_, ⟨repl (Vs k) G, mem_Vs_omega_of_fins (repl_mem_fins
    (Vs_mem_fins hk) (fun x hx => (hG1 x hx).1) hGd), ?_⟩, hZd.symm ▸ hwk, hZa w hwk,
      fun x hx => ?_⟩
  · rw [hZ1, lam]
    exact mem_Vs_omega_of_fins (repl_mem_fins (Vs_mem_fins hk) (fun x hx =>
      opair_mem_Vs_omega (hkV x hx) (hG1 x hx).1) (by prove_def))
  · rw [hZd]
    exact hZf.isFunc fun x hx => by rw [hZa x hx]; exact (mem_repl hGd).2 ⟨x, hx, rfl⟩
  · rw [hZd] at hx ⊢
    refine ⟨hkT x hx, fun e he hed => ?_⟩
    obtain rfl := eq_empty_of_dom he hed
    have key : ∀ y, y ∈ Vs k → app Z y ∈ Vs (omega : V) ∧ DefBy M (app Z y) (assign σ ∅) y :=
      fun y hy => by rw [hZa y hy, hσ0]; exact hG1 y hy
    obtain ⟨h2, h3⟩ := key x hx
    refine ⟨(h.gd_iff h2 h0).2 ⟨x, h3⟩, fun c hc s hs h4 => ?_⟩
    obtain ⟨z, hz⟩ := (h.gd_iff hc hs).1 h4
    rw [h.mem_iff_mem hc hs h2 h0 hz h3]
    refine ⟨fun h5 => ?_, fun ⟨y, hy, h5⟩ => ?_⟩
    · obtain ⟨h6, h7⟩ := key z (hkT x hx z h5)
      exact ⟨z, h5, (h.eqv_iff_eq hc hs h6 h0 hz h7).2 rfl⟩
    · obtain ⟨h6, h7⟩ := key y (hkT x hx y hy)
      rwa [(h.eqv_iff_eq hc hs h6 h0 hz h7).1 h5]

end IsTermMod

end Larson2012
