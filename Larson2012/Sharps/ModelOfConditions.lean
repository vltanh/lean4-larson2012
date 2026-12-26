module

public import Larson2012.Basic.SetTheory.TermModels
public import Larson2012.Sharps.TermMembership
public import Larson2012.Sharps.TheoryConditions

/-!
# The model of a theory with the conditions of `A^#` (Section 7)

Let `B` satisfy the conditions `IsThy S B` for the set `S` of the finite sequences from `X`, and let
the relation `Mem S B` between terms be well-founded. Then the collapse of the terms is a transitive
set `M` with an assignment `σ : X → M`, so that `B` consists of the sentences that hold in `M` under
this assignment, and every element of `M` is the value of a term (`IsThy.exists_isTermMod`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B C C' F F' M S X c c' d e f i k q q' r s s' t t' w x y α σ : V}

/-- The transitive set `M` with the assignment `σ` of the constants in `X` satisfies the theory `B`,
and every element of `M` is definable from the values of constants. -/
structure IsTermMod (X B M σ : V) : Prop where
  trans : IsTrans M
  func : IsFunc σ X M
  truth : ∀ d q, d ∈ Vs (omega : V) → q ∈ FinSeq X → (opair d q ∈ B ↔ assign σ q ∈ Sat M d)
  onto : ∀ x, x ∈ M → ∃ c s, c ∈ Vs (omega : V) ∧ s ∈ FinSeq X ∧ DefBy M c (assign σ s) x

/-! ### Representations of sequences of terms -/

/-- The terms in the finite sequence `w` are given by `C`, `F` and `q`. -/
def Rep (C F q w : V) : Prop := dom C = dom w ∧ IsTup C F (dom q) ∧
  ∀ i, i ∈ dom w → IsTm C F q i (pfst (app w i)) (psnd (app w i))

@[defn] protected theorem DP.rep {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => Rep (f c) (g c) (h c) (k c) := by unfold Rep; prove_def

theorem rep_empty : Rep (∅ : V) ∅ ∅ ∅ := by
  have h : ∀ i, i ∉ dom (∅ : V) := fun i hi => notMem_empty i (dom_empty_eq (V := V) ▸ hi)
  have h1 : IsFunc (∅ : V) (dom ∅) ∅ :=
    ⟨fun _ h1 => (notMem_empty _ h1).elim, fun _ h1 => (h _ h1).elim⟩
  exact ⟨rfl, ⟨by rw [dom_empty_eq]; exact empty_mem_omega, ∅,
    omega_subset_Vs_omega _ empty_mem_omega, h1, h1, fun i hi => (h i hi).elim⟩,
    fun i hi => (h i hi).elim⟩

/-- A representation is extended by one term. -/
theorem Rep.ext {G : V} (h : Rep C F q w) (hE : Ext C F q c s C' F' q') (hT : IsTup C' F' (dom q'))
    (hw : w ∈ FinSeq G) (hx : opair c s ∈ G) : Rep C' F' q' (snoc w (opair c s)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := hE
  have hd := dom_snoc hw hx
  refine ⟨by rw [h4, h1, hd], hT, fun i hi => ?_⟩
  rw [hd] at hi
  rcases mem_succ.1 hi with hi | rfl
  · obtain ⟨k1, k2, k3⟩ := h5 i (h1 ▸ hi)
    obtain ⟨l1, l2, l3⟩ := h3 i hi
    rw [app_snoc hw hx hi]
    exact ⟨k1.trans l1, l2.trans k2.symm, fun j hj => (k3 j (k2 ▸ hj)).trans (l3 j (k2 ▸ hj))⟩
  · rw [app_snoc_dom hw hx, pfst_opair, psnd_opair, ← h1]; exact h6

/-- Every finite sequence of terms has a representation. -/
theorem exists_rep (hw : w ∈ FinSeq (prod (Vs omega) (FinSeq X))) :
    ∃ C F q, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧ q ∈ FinSeq X ∧ Rep C F q w := by
  have h0 := omega_subset_Vs_omega (V := V) _ empty_mem_omega
  refine FinSeq_induction_mem (Q := fun w => ∃ C F q, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧
    q ∈ FinSeq X ∧ Rep C F q w) ⟨∅, ∅, ∅, h0, h0, empty_mem_FinSeq _, rep_empty⟩
      (fun w x hw hx ⟨C, F, q, hC, hF, hq, h⟩ => ?_) hw
  obtain ⟨c, s, hc, hs, rfl⟩ := mem_prod.1 hx
  obtain ⟨C', F', q', hC', hF', hq', h1, h2⟩ := exists_ext hC hF hq h.2.1 hc hs
  exact ⟨C', F', q', hC', hF', hq', h.ext h1 h2 hw hx⟩

/-- The terms for the constants in the sequence `q`. -/
theorem exists_rep_const (hq : q ∈ FinSeq X) : ∃ C F, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧
    IsTup C F (dom q) ∧ dom C = dom q ∧ ∀ i, i ∈ dom q → app C i = cVar ∧ app F i = snoc ∅ i := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hq
  have hcH : (cVar : V) ∈ Vs (omega : V) := cEq_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))
  have hsn : ∀ i, i ∈ dom q → snoc ∅ i ∈ FinSeq (dom q) := fun i hi =>
    snoc_mem_FinSeq (empty_mem_FinSeq _) hi
  have hsub : ∀ z, z ∈ dom q → z ∈ Vs (omega : V) := fun z hz =>
    omega_subset_Vs_omega _ (mem_omega_subset hd _ hz)
  obtain ⟨C, hC, hC1⟩ : ∃ C, IsFn C (dom q) ∧ ∀ i, i ∈ dom q → app C i = cVar :=
    ⟨lam (dom q) fun _ => cVar, isFn_lam _, fun i hi => app_lam hi⟩
  obtain ⟨F, hF, hF1⟩ : ∃ F, IsFn F (dom q) ∧ ∀ i, i ∈ dom q → app F i = snoc ∅ i :=
    ⟨lam (dom q) fun i => snoc ∅ i, isFn_lam _, fun i hi => app_lam hi⟩
  -- a hereditarily finite set that contains the values
  obtain ⟨Y, hY⟩ : ∃ Y, Y = repl (dom q) (fun i => snoc ∅ i) ∪ upair cVar cVar := ⟨_, rfl⟩
  have hYH : Y ∈ Vs (omega : V) := by
    have h1 : F ∈ Vs (omega : V) := (hF.isFunc fun i hi => by
      rw [hF1 i hi]
      exact FinSeq_subset_Vs_omega (FinSeq_mono hsub _ (hsn i hi))).mem_Vs_omega hd (Subset.refl _)
    refine hY ▸ union_mem_Vs isLim_omega (isTrans_mem_Vs isLim_omega (fun z hz => ?_)
      (sUnion_mem_Vs isLim_omega (sUnion_mem_Vs isLim_omega h1))) (singleton_mem_Vs_omega hcH)
    obtain ⟨i, hi, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact mem_sUnion.2 ⟨upair i (snoc ∅ i), mem_sUnion.2 ⟨opair i (snoc ∅ i),
      hF1 i hi ▸ hF.opair_app_mem hi, mem_upair.2 (.inr rfl)⟩, mem_upair.2 (.inr rfl)⟩
  have hC' : IsFunc C (dom q) Y := hC.isFunc fun i hi => by
    rw [hC1 i hi, hY]; exact mem_union.2 (.inr (by simp))
  have hF' : IsFunc F (dom q) Y := hF.isFunc fun i hi => by
    rw [hF1 i hi, hY]; exact mem_union.2 (.inl ((mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩))
  have hYsub : Y ⊆ Vs (omega : V) := isTrans_Vs isOrd_omega _ hYH
  refine ⟨C, F, hC'.mem_Vs_omega hd hYsub, hF'.mem_Vs_omega hd hYsub, ⟨hC'.dom_eq ▸ hd, Y, hYH,
    hC'.dom_eq ▸ hC', hC'.dom_eq ▸ hF', fun i hi => ?_⟩, hC'.dom_eq, fun i hi =>
      ⟨hC1 i hi, hF1 i hi⟩⟩
  rw [hC'.dom_eq] at hi
  rw [hF1 i hi]
  exact mem_FinSeq_dom (hsn i hi)

/-! ### The truth definition on sequences of terms -/

/-- The theory `B` says that the formula with the code `d` holds of the terms in the finite sequence
`w`. -/
def TrW (S B d w : V) : Prop := ∃ C F q, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧ q ∈ S ∧
  Rep C F q w ∧ Tr B d C F q

@[defn] protected theorem DP.trW {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => TrW (f c) (g c) (h c) (k c) := by unfold TrW; prove_def

theorem Tr₁.gd (h : IsThy S B) (hd : d ∈ Vs (omega : V)) (h1 : Tr₁ S B d c s) : Gd S B c s := by
  obtain ⟨C, hC, F, hF, q, hq, h2, h3, h4⟩ := h1
  exact ⟨C, hC, F, hF, q, hq, h2, h3, h.top C hC F hF q hq d hd h4⟩

namespace IsThy

variable (h : IsThy (FinSeq X) B)
include h

theorem trW_iff (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X)
    (hR : Rep C F q w) (hd : d ∈ Vs (omega : V)) : TrW (FinSeq X) B d w ↔ Tr B d C F q := by
  refine ⟨fun ⟨C₁, F₁, q₁, hC₁, hF₁, hq₁, hR₁, h1⟩ => ?_, fun h1 =>
    ⟨C, F, q, hC, hF, hq, hR, h1⟩⟩
  refine h.congr C₁ hC₁ F₁ hF₁ q₁ hq₁ C hC F hF q hq (hR.1.trans hR₁.1.symm)
    ⟨_, omega_subset_Vs_omega _ (mem_FinSeq_dom hq).1, rfl, hR.2.1⟩ (fun i hi => ?_) d hd h1
  rw [hR₁.1] at hi
  obtain ⟨k1, k2, k3⟩ := hR.2.2 i hi
  obtain ⟨l1, l2, l3⟩ := hR₁.2.2 i hi
  exact ⟨k1.trans l1.symm, k2.symm.trans l2, fun j hj =>
    (k3 j (k2 ▸ l2 ▸ hj)).trans (l3 j hj).symm⟩

/-- Terms that define elements are represented by good functions. -/
theorem top_of_good {G : V} (hG : ∀ x, x ∈ G → Gd (FinSeq X) B (pfst x) (psnd x))
    (hGS : G ⊆ prod (Vs omega) (FinSeq X)) (hw : w ∈ FinSeq G) (hC : C ∈ Vs (omega : V))
    (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X) (hR : Rep C F q w) : Tr B cTop C F q := by
  refine (h.good C hC F hF q hq).2 ⟨⟨_, omega_subset_Vs_omega _ (mem_FinSeq_dom hq).1, rfl,
    hR.2.1⟩, fun i hi c hc s hs h1 => ?_⟩
  rw [hR.1] at hi
  have h2 := (mem_FinSeq_dom hw).2.app_mem hi
  obtain ⟨c', s', -, hs', h3⟩ := mem_prod.1 (hGS _ h2)
  have h4 := hR.2.2 i hi
  rw [h3, pfst_opair, psnd_opair] at h4
  obtain ⟨rfl, rfl⟩ := h1.unique h4 hs hs'
  have h5 := hG _ h2
  rwa [h3, pfst_opair, psnd_opair] at h5

/-- **The collapse of the terms.** For the terms with the numbers in `w`, the relation `Tr` is truth
in the collapse. -/
theorem exists_collapse (hwf : ∀ T, T ⊆ prod (Vs omega) (FinSeq X) → (∃ x, x ∈ T) →
      ∃ x, x ∈ T ∧ ∀ y, y ∈ T → ¬ Mem (FinSeq X) B (pfst y) (psnd y) (pfst x) (psnd x)) :
    ∃ M π, IsTrans M ∧
      (∀ c s, c ∈ Vs (omega : V) → s ∈ FinSeq X → Gd (FinSeq X) B c s → app π (opair c s) ∈ M) ∧
      (∀ y, y ∈ M → ∃ c s, c ∈ Vs (omega : V) ∧ s ∈ FinSeq X ∧ Gd (FinSeq X) B c s ∧
        app π (opair c s) = y) ∧
      (∀ c s c' s', c ∈ Vs (omega : V) → s ∈ FinSeq X → c' ∈ Vs (omega : V) → s' ∈ FinSeq X →
        Gd (FinSeq X) B c s → Gd (FinSeq X) B c' s' →
          (app π (opair c s) = app π (opair c' s') ↔ Eqv (FinSeq X) B c s c' s')) ∧
      ∀ d C F q w, d ∈ Vs (omega : V) → C ∈ Vs (omega : V) → F ∈ Vs (omega : V) → q ∈ FinSeq X →
        w ∈ FinSeq (sep (prod (Vs omega) (FinSeq X)) fun x =>
          Gd (FinSeq X) B (pfst x) (psnd x)) →
          Rep C F q w → (assign π w ∈ Sat M d ↔ Tr B d C F q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = sep (prod (Vs omega) (FinSeq X)) fun x =>
    Gd (FinSeq X) B (pfst x) (psnd x) := ⟨_, rfl⟩
  have hm : ∀ {c s}, opair c s ∈ G ↔ (c ∈ Vs (omega : V) ∧ s ∈ FinSeq X) ∧
      Gd (FinSeq X) B c s := fun {c s} => by
    rw [hG, mem_sep (by prove_def), pfst_opair, psnd_opair, opair_mem_prod]
  have hGS : G ⊆ prod (Vs omega) (FinSeq X) := fun x hx => by
    rw [hG, mem_sep (by prove_def)] at hx; exact hx.1
  have hGg : ∀ x, x ∈ G → Gd (FinSeq X) B (pfst x) (psnd x) := fun x hx => by
    rw [hG, mem_sep (by prove_def)] at hx; exact hx.2
  have hGe : ∀ x, x ∈ G → ∃ c s, c ∈ Vs (omega : V) ∧ s ∈ FinSeq X ∧ x = opair c s ∧
      Gd (FinSeq X) B c s := fun x hx => by
    obtain ⟨c, s, hc, hs, rfl⟩ := mem_prod.1 (hGS x hx)
    exact ⟨c, s, hc, hs, rfl, (hm.1 hx).2⟩
  have h0 : dom (∅ : V) = ∅ := dom_empty_eq
  have hEmp : (cEmp : V) ∈ Vs (omega : V) := by
    have h1 := omega_subset_Vs_omega (V := V) _ empty_mem_omega
    exact cAll_mem (cNot_mem (cMem_mem (omega_subset_Vs_omega _ (num_mem_omega 1)) h1))
  have ho : opair cEmp ∅ ∈ G :=
    hm.2 ⟨⟨hEmp, empty_mem_FinSeq _⟩, (h.empty ∅ (empty_mem_FinSeq _) h0).1⟩
  have hrep : ∀ {w}, w ∈ FinSeq G → ∃ C F q, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧
      q ∈ FinSeq X ∧ Rep C F q w := fun hw => exists_rep (FinSeq_mono hGS _ hw)
  -- the values of the variables
  have hsel : ∀ {C F q w i x}, w ∈ FinSeq G → Rep C F q w → VarAt (opair cEmp ∅) w i x →
      x ∈ G ∧ ∀ c s, s ∈ FinSeq X → (Sel C F q i c s ↔ x = opair c s) := by
    rintro C F q w i x hw hR (⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · have h1 := (mem_FinSeq_dom hw).2.app_mem hi
      refine ⟨h1, fun c s hs => ?_⟩
      obtain ⟨c', s', -, hs', h2⟩ := mem_prod.1 (hGS _ h1)
      have h3 := hR.2.2 i hi
      rw [h2, pfst_opair, psnd_opair] at h3
      rw [h2, opair_inj]
      constructor
      · rintro (⟨-, h4⟩ | ⟨h4, -⟩)
        · obtain ⟨rfl, rfl⟩ := h4.unique h3 hs hs'; exact ⟨rfl, rfl⟩
        · exact (h4 (hR.1 ▸ hi)).elim
      · rintro ⟨rfl, rfl⟩; exact .inl ⟨hR.1 ▸ hi, h3⟩
    · refine ⟨ho, fun c s hs => ?_⟩
      rw [opair_inj]
      constructor
      · rintro (⟨h4, -⟩ | ⟨-, rfl, h4⟩)
        · exact (hi (hR.1 ▸ h4)).elim
        · exact ⟨rfl, (eq_empty_of_dom hs h4).symm⟩
      · rintro ⟨rfl, rfl⟩; exact .inr ⟨hR.1 ▸ hi, rfl, h0⟩
  obtain ⟨M, π, h1, h2, h3, -, h5, h6⟩ := exists_termModel (G := G) (o := opair cEmp ∅)
    (E := fun x y => Mem (FinSeq X) B (pfst x) (psnd x) (pfst y) (psnd y))
    (Q := fun x y => Eqv (FinSeq X) B (pfst x) (psnd x) (pfst y) (psnd y))
    (W := TrW (FinSeq X) B) (by prove_def) (by prove_def) (by prove_def) ho
    (fun T hT => hwf T (Subset.trans hT hGS))
    (fun x y hx hy => by
      obtain ⟨c, s, hc, hs, rfl, -⟩ := hGe x hx
      obtain ⟨c', s', hc', hs', rfl, -⟩ := hGe y hy
      simp only [pfst_opair, psnd_opair]
      exact h.symm c hc s hs c' hc' s' hs')
    (fun x y z hx hy hz => by
      obtain ⟨c, s, hc, hs, rfl, -⟩ := hGe x hx
      obtain ⟨c', s', hc', hs', rfl, -⟩ := hGe y hy
      obtain ⟨b, r, hb, hr, rfl, -⟩ := hGe z hz
      simp only [pfst_opair, psnd_opair]
      exact fun k => h.mem_eqv c hc s hs c' hc' s' hs' k b hb r hr)
    (fun x y z hx hy hz => by
      obtain ⟨c, s, hc, hs, rfl, -⟩ := hGe x hx
      obtain ⟨c', s', hc', hs', rfl, -⟩ := hGe y hy
      obtain ⟨b, r, hb, hr, rfl, -⟩ := hGe z hz
      simp only [pfst_opair, psnd_opair]
      exact fun k => h.eqv_mem c hc s hs c' hc' s' hs' k b hb r hr)
    (fun x y hx hy => by
      obtain ⟨c, s, hc, hs, rfl, k⟩ := hGe x hx
      obtain ⟨c', s', hc', hs', rfl, k'⟩ := hGe y hy
      simp only [pfst_opair, psnd_opair]
      intro l
      refine h.ext c hc s hs c' hc' s' hs' k k' fun b hb r hr k'' => ?_
      simpa only [pfst_opair, psnd_opair] using l _ (hm.2 ⟨⟨hb, hr⟩, k''⟩))
    (fun z hz => by
      obtain ⟨b, r, hb, hr, rfl, -⟩ := hGe z hz
      simp only [pfst_opair, psnd_opair]
      exact (h.empty ∅ (empty_mem_FinSeq _) h0).2 b hb r hr)
    (fun d w hd hw ⟨C, F, q, hC, hF, hq, _, k⟩ => h.shape C hC F hF q hq d hd k)
    (fun a b w ha hb hw => by
      obtain ⟨C, F, q, hC, hF, hq, hR⟩ := hrep hw
      rw [h.trW_iff hC hF hq hR (cImp_mem ha hb), h.trW_iff hC hF hq hR ha,
        h.trW_iff hC hF hq hR hb]
      exact h.imp C hC F hF q hq (h.top_of_good hGg hGS hw hC hF hq hR) a ha b hb)
    (fun a w ha hw => by
      obtain ⟨C, F, q, hC, hF, hq, hR⟩ := hrep hw
      rw [h.trW_iff hC hF hq hR (cAll_mem ha),
        h.all C hC F hF q hq (h.top_of_good hGg hGS hw hC hF hq hR) a ha]
      constructor
      · intro k x hx
        obtain ⟨c, s, hc, hs, rfl, k1⟩ := hGe x hx
        obtain ⟨C', hC', F', hF', q', hq', k2, k3⟩ := k c hc s hs k1
        have k4 : IsTup C' F' (dom q') := by obtain ⟨K, -, k5, k6, -⟩ := k3; exact k5 ▸ k6
        exact ⟨C', F', q', hC', hF', hq', hR.ext k2 k4 hw hx, k3⟩
      · intro k c hc s hs k1
        have hx := hm.2 ⟨⟨hc, hs⟩, k1⟩
        obtain ⟨C', F', q', hC', hF', hq', k2, k3⟩ := exists_ext hC hF hq hR.2.1 hc hs
        exact ⟨C', hC', F', hF', q', hq', k2,
          (h.trW_iff hC' hF' hq' (hR.ext k2 k3 hw hx) ha).1 (k _ hx)⟩)
    (fun i j w x y hi hj hw hx hy => by
      obtain ⟨C, F, q, hC, hF, hq, hR⟩ := hrep hw
      obtain ⟨k1, k2⟩ := hsel hw hR hx
      obtain ⟨l1, l2⟩ := hsel hw hR hy
      obtain ⟨c, s, hc, hs, rfl, -⟩ := hGe x k1
      obtain ⟨c', s', hc', hs', rfl, -⟩ := hGe y l1
      rw [h.trW_iff hC hF hq hR (cMem_mem hi hj),
        h.atom_mem C hC F hF q hq (h.top_of_good hGg hGS hw hC hF hq hR) i hi j hj]
      simp only [pfst_opair, psnd_opair]
      constructor
      · rintro ⟨b, -, r, hr, b', -, r', hr', m1, m2, m3⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 ((k2 b r hr).1 m1)
        obtain ⟨rfl, rfl⟩ := opair_inj.1 ((l2 b' r' hr').1 m2)
        exact m3
      · exact fun m => ⟨c, hc, s, hs, c', hc', s', hs', (k2 c s hs).2 rfl, (l2 c' s' hs').2 rfl, m⟩)
    (fun i j w x y hi hj hw hx hy => by
      obtain ⟨C, F, q, hC, hF, hq, hR⟩ := hrep hw
      obtain ⟨k1, k2⟩ := hsel hw hR hx
      obtain ⟨l1, l2⟩ := hsel hw hR hy
      obtain ⟨c, s, hc, hs, rfl, -⟩ := hGe x k1
      obtain ⟨c', s', hc', hs', rfl, -⟩ := hGe y l1
      rw [h.trW_iff hC hF hq hR (cEq_mem hi hj),
        h.atom_eq C hC F hF q hq (h.top_of_good hGg hGS hw hC hF hq hR) i hi j hj]
      simp only [pfst_opair, psnd_opair]
      constructor
      · rintro ⟨b, -, r, hr, b', -, r', hr', m1, m2, m3⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 ((k2 b r hr).1 m1)
        obtain ⟨rfl, rfl⟩ := opair_inj.1 ((l2 b' r' hr').1 m2)
        exact m3
      · exact fun m => ⟨c, hc, s, hs, c', hc', s', hs', (k2 c s hs).2 rfl, (l2 c' s' hs').2 rfl, m⟩)
  refine ⟨M, π, h1, fun c s hc hs k => h2.app_mem (hm.2 ⟨⟨hc, hs⟩, k⟩), fun y hy => ?_,
    fun c s c' s' hc hs hc' hs' k k' => ?_, fun d C F q w hd hC hF hq hw hR => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h3 y hy
    obtain ⟨c, s, hc, hs, rfl, k⟩ := hGe x hx
    exact ⟨c, s, hc, hs, k, rfl⟩
  · simpa only [pfst_opair, psnd_opair] using
      h5 _ _ (hm.2 ⟨⟨hc, hs⟩, k⟩) (hm.2 ⟨⟨hc', hs'⟩, k'⟩)
  · rw [h6 d w hd (hG ▸ hw), h.trW_iff hC hF hq hR hd]

/-- The constants define elements. -/
theorem gd_const (hx : x ∈ X) : Gd (FinSeq X) B cVar (snoc ∅ x) := by
  have h0 := empty_mem_FinSeq X
  have hr := snoc_mem_FinSeq h0 hx
  have hd : dom (snoc ∅ x) = num 1 := by rw [dom_snoc h0 hx, dom_empty_eq]; rfl
  by_cases h1 : app (snoc ∅ x) ∅ ∈ Vs (omega : V)
  · exact Tr₁.gd h (code_mem_Vs _) (h.ord _ hr hd h1)
  · exact Tr₁.gd h (code_mem_Vs _) (h.real _ hr hd h1).1

/-- **The model of the theory.** The set `M` is the collapse of the terms, and `σ(x)` is the value
of the term for the constant `x`. -/
theorem exists_isTermMod (hwf : ∀ T, T ⊆ prod (Vs omega) (FinSeq X) → (∃ x, x ∈ T) →
      ∃ x, x ∈ T ∧ ∀ y, y ∈ T → ¬ Mem (FinSeq X) B (pfst y) (psnd y) (pfst x) (psnd x)) :
    ∃ M σ, IsTermMod X B M σ := by
  obtain ⟨M, π, h1, h2, h3, h4, h5⟩ := h.exists_collapse hwf
  obtain ⟨G, hG⟩ : ∃ G, G = SetModel.sep (prod (Vs omega) (FinSeq X)) fun x =>
    Gd (FinSeq X) B (pfst x) (psnd x) := ⟨_, rfl⟩
  rw [← hG] at h5
  have hm : ∀ {c s}, opair c s ∈ G ↔ (c ∈ Vs (omega : V) ∧ s ∈ FinSeq X) ∧
      Gd (FinSeq X) B c s := fun {c s} => by
    rw [hG, mem_sep (by prove_def), pfst_opair, psnd_opair, opair_mem_prod]
  have hcH : (cVar : V) ∈ Vs (omega : V) := cEq_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))
  have h0 : ∀ Y : V, ∅ ∈ FinSeq Y := empty_mem_FinSeq
  have hcG : ∀ {x}, x ∈ X → opair cVar (snoc ∅ x) ∈ G := fun hx =>
    hm.2 ⟨⟨hcH, snoc_mem_FinSeq (h0 X) hx⟩, h.gd_const hx⟩
  have hπG : ∀ x, x ∈ G → app π x ∈ M := fun x hx => by
    have k := hx
    rw [hG, mem_sep (by prove_def)] at k
    obtain ⟨c, s, hc, hs, rfl⟩ := mem_prod.1 k.1
    exact h2 c s hc hs (hm.1 hx).2
  obtain ⟨σ, hσ, hσ1⟩ : ∃ σ, IsFn σ X ∧ ∀ x, x ∈ X → app σ x = app π (opair cVar (snoc ∅ x)) :=
    ⟨lam X fun x => app π (opair cVar (snoc ∅ x)), isFn_lam X, fun x hx => app_lam hx⟩
  have hσF : IsFunc σ X M := hσ.isFunc fun x hx => hσ1 x hx ▸ hπG _ (hcG hx)
  -- the sequence of the terms for the constants
  have key : ∀ q, q ∈ FinSeq X → ∃ w, w ∈ FinSeq G ∧ dom w = dom q ∧ assign π w = assign σ q ∧
      ∀ i, i ∈ dom q → app w i = opair cVar (snoc ∅ (app q i)) := fun q hq => by
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hq
    obtain ⟨w, hw, hw1⟩ : ∃ w, IsFn w (dom q) ∧
        ∀ i, i ∈ dom q → app w i = opair cVar (snoc ∅ (app q i)) :=
      ⟨lam (dom q) fun i => opair cVar (snoc ∅ (app q i)), isFn_lam _, fun i hi => app_lam hi⟩
    have hwG : IsFunc w (dom q) G := hw.isFunc fun i hi => hw1 i hi ▸ hcG (hf.app_mem hi)
    refine ⟨w, mem_FinSeq_of_isFunc hd hwG, hw.dom_eq, ?_, hw1⟩
    refine (hw.dom_eq ▸ isFn_assign π w).ext (isFn_assign σ q) fun i hi => ?_
    rw [app_assign (hw.dom_eq.symm ▸ hi), app_assign hi, hw1 i hi, hσ1 _ (hf.app_mem hi)]
  have hrep : ∀ {C F q w}, q ∈ FinSeq X → IsTup C F (dom q) → dom C = dom q →
      (∀ i, i ∈ dom q → app C i = cVar ∧ app F i = snoc ∅ i) → dom w = dom q →
        (∀ i, i ∈ dom q → app w i = opair cVar (snoc ∅ (app q i))) → Rep C F q w := by
    intro C F q w hq hT hC hCF hw hw1
    refine ⟨hC.trans hw.symm, hT, fun i hi => ?_⟩
    rw [hw] at hi
    have hqi := (mem_FinSeq_dom hq).2.app_mem hi
    obtain ⟨k1, k2⟩ := hCF i hi
    rw [hw1 i hi, pfst_opair, psnd_opair]
    refine ⟨k1, by rw [k2, dom_snoc (h0 X) hqi, dom_snoc (h0 _) hi], fun j hj => ?_⟩
    rw [k2, dom_snoc (h0 _) hi, dom_empty_eq] at hj
    obtain rfl : j = ∅ := (mem_succ.1 hj).resolve_left (notMem_empty j)
    rw [k2, app_snoc_empty hi, app_snoc_empty hqi]
  refine ⟨M, σ, h1, hσF, fun d q hd hq => ?_, fun y hy => ?_⟩
  · -- the theory
    obtain ⟨C, F, hC, hF, hT, hCd, hCF⟩ := exists_rep_const hq
    obtain ⟨w, hw, hwd, hw1, hw2⟩ := key q hq
    rw [h.const C hC F hF q hq hCd.symm ⟨_, omega_subset_Vs_omega _ (mem_FinSeq_dom hq).1, rfl, hT⟩
      (fun i hi => hCF i (hCd ▸ hi)) d hd, ← hw1,
      h5 d C F q w hd hC hF hq hw (hrep hq hT hCd hCF hwd hw2)]
  · -- a term is defined by its formula
    obtain ⟨c, s, hc, hs, hcs, rfl⟩ := h3 y hy
    refine ⟨c, s, hc, hs, hy, fun z hz => ?_⟩
    obtain ⟨c', s', hc', hs', hcs', rfl⟩ := h3 z hz
    obtain ⟨C, F, hC, hF, hT, hCd, hCF⟩ := exists_rep_const hs
    obtain ⟨w, hw, hwd, hw1, hw2⟩ := key s hs
    obtain ⟨C', F', q', hC', hF', hq', k1, k2⟩ := exists_ext hC hF hs hT hc' hs'
    have hx := hm.2 ⟨⟨hc', hs'⟩, hcs'⟩
    have hR := (hrep hs hT hCd hCF hwd hw2).ext k1 k2 hw hx
    rw [← hw1, ← assign_snoc hπG hw hx, h5 c C' F' q' _ hc hC' hF' hq' (snoc_mem_FinSeq hw hx) hR,
      h4 c' s' c s hc' hs' hc hs hcs' hcs]
    refine h.defn c hc s hs c' hc' s' hs' hcs hcs' C' hC' F' hF' q' hq' (dom s)
      (omega_subset_Vs_omega _ (mem_FinSeq_dom hs).1) rfl (k1.1.trans (hCd ▸ rfl))
      ⟨_, omega_subset_Vs_omega _ (mem_FinSeq_dom hq').1, rfl, k2⟩ (fun i hi => ?_) (hCd ▸ k1.2.2)
    obtain ⟨l1, l2, l3⟩ := k1.2.1 i (hCd ▸ hi)
    obtain ⟨m1, m2⟩ := hCF i hi
    have hd : dom (snoc ∅ i) = succ ∅ := by rw [dom_snoc (h0 _) hi, dom_empty_eq]
    refine ⟨l1.trans m1, by rw [l2, m2, hd]; rfl, ?_⟩
    rw [l3 ∅ (by rw [m2, hd]; exact mem_succ.2 (.inr rfl)), m2, app_snoc_empty hi]

end IsThy

end Larson2012
