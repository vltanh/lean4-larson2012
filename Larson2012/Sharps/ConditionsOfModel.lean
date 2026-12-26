module

public import Larson2012.Sharps.ModelIndiscernibles

/-!
# The theory of a term model satisfies the conditions on the truth definition (Section 7)

Let the transitive set `M` with the assignment `σ` be a model of the theory `B` (`IsTermMod`). Then
the relations between terms that are defined from `B` satisfy the conditions of `IsThy` that make
them a truth definition, and also separation and collection if `M` is a model of ZF. Each condition
is a statement about the values of the terms in `M` (`IsTermMod.exists_vals_of_top`).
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

theorem cTop_mem : (cTop : V) ∈ Vs (omega : V) :=
  cEq_mem (omega_subset_Vs_omega _ empty_mem_omega) (omega_subset_Vs_omega _ empty_mem_omega)

theorem cEmp_mem : (cEmp : V) ∈ Vs (omega : V) := cAll_mem (cNot_mem (cMem_mem
  (omega_subset_Vs_omega _ (num_mem_omega 1)) (omega_subset_Vs_omega _ empty_mem_omega)))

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

end IsTermMod

end Larson2012
