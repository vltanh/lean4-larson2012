module

public import Larson2012.Sharps.ModelOfConditions

/-!
# The relations between terms in a model (Section 7)

Let the transitive set `M` with the assignment `σ` be a model of the theory `B` (`IsTermMod`). The
relations between terms that are defined from `B` are the relations in `M` between the elements that
the terms define: `IsTermMod.tr₁_iff`, `tr₂_iff`, `tr₃_iff` for given terms,
`IsTermMod.tr_iff` for the terms in a finite sequence, and `gd_iff`, `eqv_iff`, `mem_iff`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B C C' F F' M S X c c' c'' d e f i k q q' r s s' s'' t t' v w x y z α σ : V}

/-- The finite sequence `v` consists of the elements of `M` that the terms in `t` define. -/
def Vals (M σ t v : V) : Prop := v ∈ FinSeq M ∧ dom v = dom t ∧
  ∀ i, i ∈ dom t → DefBy M (pfst (app t i)) (assign σ (psnd (app t i))) (app v i)

theorem vals_empty : Vals M σ ∅ v ↔ v = ∅ := by
  constructor
  · exact fun h => eq_empty_of_dom h.1 (h.2.1.trans dom_empty_eq)
  · rintro rfl
    exact ⟨empty_mem_FinSeq _, rfl, fun i hi => (notMem_empty i (dom_empty_eq (V := V) ▸ hi)).elim⟩

theorem vals_snoc {G : V} (ht : t ∈ FinSeq G) (hx : opair c s ∈ G) :
    Vals M σ (snoc t (opair c s)) v ↔
      ∃ v' x, Vals M σ t v' ∧ DefBy M c (assign σ s) x ∧ v = snoc v' x := by
  have hd := dom_snoc ht hx
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v', x, h4, h5, h6, rfl⟩ := exists_eq_snoc h1 (h2.trans hd)
    refine ⟨v', x, ⟨h4, h6, fun i hi => ?_⟩, ?_, rfl⟩
    · have h7 := h3 i (hd ▸ mem_succ.2 (.inl hi))
      rwa [app_snoc ht hx hi, app_snoc h4 h5 (h6 ▸ hi)] at h7
    · have h7 := h3 (dom t) (hd ▸ mem_succ.2 (.inr rfl))
      rwa [app_snoc_dom ht hx, pfst_opair, psnd_opair, ← h6, app_snoc_dom h4 h5] at h7
  · rintro ⟨v', x, ⟨h1, h2, h3⟩, h4, rfl⟩
    refine ⟨snoc_mem_FinSeq h1 h4.1, by rw [dom_snoc h1 h4.1, hd, h2], fun i hi => ?_⟩
    rw [hd] at hi
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc ht hx hi, app_snoc h1 h4.1 (h2 ▸ hi)]; exact h3 i hi
    · rw [app_snoc_dom ht hx, pfst_opair, psnd_opair, ← h2, app_snoc_dom h1 h4.1]; exact h4

theorem Vals.unique (h : Vals M σ t v) (h' : Vals M σ t w) : v = w :=
  finSeq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi =>
    (h.2.2 i (h.2.1 ▸ hi)).unique (h'.2.2 i (h.2.1 ▸ hi))

/-- **The meaning of the sentence for finitely many terms.** For every assignment of the constants
to elements of a set `M`, the sentence that `Snt` gives is true if and only if the terms define
elements of `M` that satisfy the formula. -/
theorem snt_iff_vals (hσ : ∀ x, x ∈ X → app σ x ∈ M) (hq : q ∈ FinSeq X)
    (ht : t ∈ FinSeq (prod (Vs omega) (FinSeq X))) (hR : Rep C F q t)
    (hS : Snt (dom q) d C F y) : assign σ q ∈ Sat M y ↔ ∃ v, Vals M σ t v ∧ v ∈ Sat M d := by
  obtain ⟨hqd, hqf⟩ := mem_FinSeq_dom hq
  have hs := assign_mem hσ hq
  obtain ⟨h1, h2, h3⟩ := hR
  -- the values of the terms
  have h4 : ∀ i, i ∈ dom C → ∀ y, DefBy M (app C i) (assign (assign σ q) (app F i)) y ↔
      DefBy M (pfst (app t i)) (assign σ (psnd (app t i))) y := fun i hi y => by
    obtain ⟨c, s, -, hs', h5⟩ := mem_prod.1 ((mem_FinSeq_dom ht).2.app_mem (h1 ▸ hi))
    have h6 := h3 i (h1 ▸ hi)
    rw [h5, pfst_opair, psnd_opair, isTm_iff hs' hq h2 hi] at h6
    obtain ⟨-, -, -, -, -, h7⟩ := h2
    rw [h5, pfst_opair, psnd_opair, h6.1, h6.2,
      assign_assign fun j hj => (h7 i hi).2.app_mem hj]
  rw [hS.iff hqd h2 hs (dom_assign σ q)]
  refine exists_congr fun v => ?_
  unfold Vals
  rw [← h1]
  constructor
  · exact fun ⟨a, b, c, e⟩ => ⟨⟨a, b, fun i hi => (h4 i hi _).1 (c i hi)⟩, e⟩
  · exact fun ⟨⟨a, b, c⟩, e⟩ => ⟨a, b, fun i hi => (h4 i hi _).2 (c i hi), e⟩

namespace IsTermMod

variable (h : IsTermMod X B M σ)
include h

theorem app_mem : ∀ x, x ∈ X → app σ x ∈ M := fun _ hx => h.func.app_mem hx

/-- **Truth of a formula for finitely many terms.** -/
theorem tr_iff (hq : q ∈ FinSeq X) (ht : t ∈ FinSeq (prod (Vs omega) (FinSeq X)))
    (hR : Rep C F q t) (hd : d ∈ Vs (omega : V)) :
    Tr B d C F q ↔ ∃ v, Vals M σ t v ∧ v ∈ Sat M d := by
  have hqd := (mem_FinSeq_dom hq).1
  constructor
  · rintro ⟨K, -, rfl, -, y, hy, h6, h7⟩
    exact (snt_iff_vals h.app_mem hq ht hR h6).1 ((h.truth y q hy hq).1 h7)
  · intro h8
    obtain ⟨y, hy, h6⟩ := exists_snt hd hqd hR.2.1
    exact ⟨_, omega_subset_Vs_omega _ hqd, rfl, hR.2.1, y, hy, h6,
      (h.truth y q hy hq).2 ((snt_iff_vals h.app_mem hq ht hR h6).2 h8)⟩

theorem trE_iff (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X)
    (ht : t ∈ FinSeq (prod (Vs omega) (FinSeq X))) (hR : Rep C F q t) (hd : d ∈ Vs (omega : V))
    (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) : TrE (FinSeq X) B d C F q c s ↔
      ∃ v x, Vals M σ t v ∧ DefBy M c (assign σ s) x ∧ snoc v x ∈ Sat M d := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have key : ∀ {C' F' q'}, q' ∈ FinSeq X → Ext C F q c s C' F' q' → IsTup C' F' (dom q') →
      (Tr B d C' F' q' ↔ ∃ v x, Vals M σ t v ∧ DefBy M c (assign σ s) x ∧ snoc v x ∈ Sat M d) := by
    intro C' F' q' hq' h1 h2
    rw [h.tr_iff hq' (snoc_mem_FinSeq ht hx) (hR.ext h1 h2 ht hx) hd]
    simp only [vals_snoc ht hx]
    constructor
    · rintro ⟨_, ⟨v, x, h3, h4, rfl⟩, h5⟩; exact ⟨v, x, h3, h4, h5⟩
    · rintro ⟨v, x, h3, h4, h5⟩; exact ⟨_, ⟨v, x, h3, h4, rfl⟩, h5⟩
  constructor
  · rintro ⟨C', -, F', -, q', hq', h1, h2⟩
    exact (key hq' h1 (by obtain ⟨K, -, rfl, h3, -⟩ := h2; exact h3)).1 h2
  · intro h1
    obtain ⟨C', F', q', hC', hF', hq', h2, h3⟩ := exists_ext hC hF hq hR.2.1 hc hs
    exact ⟨C', hC', F', hF', q', hq', h2, (key hq' h2 h3).2 h1⟩

/-- Truth of a formula for a finite sequence of terms that is given by its entries. -/
theorem exists_tr_iff (ht : t ∈ FinSeq (prod (Vs omega) (FinSeq X))) (he : e ∈ Vs (omega : V)) :
    (∃ C, C ∈ Vs (omega : V) ∧ ∃ F, F ∈ Vs (omega : V) ∧ ∃ q, q ∈ FinSeq X ∧ dom C = dom t ∧
      (∀ i, i ∈ dom t → IsTm C F q i (pfst (app t i)) (psnd (app t i))) ∧ Tr B e C F q) ↔
        ∃ v, Vals M σ t v ∧ v ∈ Sat M e := by
  constructor
  · rintro ⟨C, -, F, -, q, hq, h2, h3, h4⟩
    exact (h.tr_iff hq ht ⟨h2, by obtain ⟨K, -, rfl, h5, -⟩ := h4; exact h5, h3⟩ he).1 h4
  · intro h2
    obtain ⟨C, F, q, hC, hF, hq, hR⟩ := exists_rep ht
    exact ⟨C, hC, F, hF, q, hq, hR.1, hR.2.2, (h.tr_iff hq ht hR he).2 h2⟩

omit h in
/-- The entries of a finite sequence of one, two or three terms. -/
theorem forall_isTm_snoc {G : V} (ht : t ∈ FinSeq G) (hx : opair c s ∈ G) :
    (∀ i, i ∈ dom (snoc t (opair c s)) →
      IsTm C F q i (pfst (app (snoc t (opair c s)) i)) (psnd (app (snoc t (opair c s)) i))) ↔
      (∀ i, i ∈ dom t → IsTm C F q i (pfst (app t i)) (psnd (app t i))) ∧
        IsTm C F q (dom t) c s := by
  rw [dom_snoc ht hx]
  constructor
  · refine fun h1 => ⟨fun i hi => ?_, ?_⟩
    · have h2 := h1 i (mem_succ.2 (.inl hi))
      rwa [app_snoc ht hx hi] at h2
    · have h2 := h1 _ (mem_succ.2 (.inr rfl))
      rwa [app_snoc_dom ht hx, pfst_opair, psnd_opair] at h2
  · rintro ⟨h1, h2⟩ i hi
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc ht hx hi]; exact h1 i hi
    · rwa [app_snoc_dom ht hx, pfst_opair, psnd_opair]

theorem tr₁_iff (he : e ∈ Vs (omega : V)) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) :
    Tr₁ (FinSeq X) B e c s ↔ ∃ x, DefBy M c (assign σ s) x ∧ snoc ∅ x ∈ Sat M e := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have h0 := empty_mem_FinSeq (prod (Vs omega) (FinSeq X))
  have hd : dom (snoc ∅ (opair c s)) = num 1 := by rw [dom_snoc h0 hx, dom_empty_eq]; rfl
  have h1 := h.exists_tr_iff (snoc_mem_FinSeq h0 hx) he
  simp only [vals_snoc h0 hx, vals_empty, forall_isTm_snoc h0 hx] at h1
  simp only [hd, dom_empty_eq] at h1
  refine Iff.trans ?_ (h1.trans ⟨?_, ?_⟩)
  · unfold Tr₁
    refine exists_congr fun C => and_congr_right fun _ => exists_congr fun F => and_congr_right
      fun _ => exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact and_congr_left fun _ => ⟨fun h2 => ⟨fun i hi => (notMem_empty i hi).elim, h2⟩,
      fun h2 => h2.2⟩
  · rintro ⟨_, ⟨_, x, rfl, h1, rfl⟩, h2⟩; exact ⟨x, h1, h2⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨_, ⟨_, x, rfl, h1, rfl⟩, h2⟩

theorem tr₂_iff (he : e ∈ Vs (omega : V)) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq X) : Tr₂ (FinSeq X) B e c s c' s' ↔
      ∃ x y, DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y ∧
        snoc (snoc ∅ x) y ∈ Sat M e := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have hy : opair c' s' ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc', hs'⟩
  have h0 := empty_mem_FinSeq (prod (Vs omega) (FinSeq X))
  have k1 := snoc_mem_FinSeq h0 hx
  have hd : dom (snoc ∅ (opair c s)) = num 1 := by rw [dom_snoc h0 hx, dom_empty_eq]; rfl
  have hd' : dom (snoc (snoc ∅ (opair c s)) (opair c' s')) = num 2 := by
    rw [dom_snoc k1 hy, hd]; rfl
  have h1 := h.exists_tr_iff (snoc_mem_FinSeq k1 hy) he
  simp only [vals_snoc k1 hy, vals_snoc h0 hx, vals_empty, forall_isTm_snoc k1 hy,
    forall_isTm_snoc h0 hx] at h1
  simp only [hd, hd', dom_empty_eq] at h1
  refine Iff.trans ?_ (h1.trans ⟨?_, ?_⟩)
  · unfold Tr₂
    refine exists_congr fun C => and_congr_right fun _ => exists_congr fun F => and_congr_right
      fun _ => exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨h2, h3, h4⟩ => ⟨⟨⟨fun i hi => (notMem_empty i hi).elim, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨h2, h3⟩, h4⟩ => ⟨h2.2, h3, h4⟩⟩
  · rintro ⟨_, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, h3⟩; exact ⟨x, y, h1, h2, h3⟩
  · rintro ⟨x, y, h1, h2, h3⟩; exact ⟨_, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, h3⟩

theorem tr₃_iff (he : e ∈ Vs (omega : V)) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq X) (hc'' : c'' ∈ Vs (omega : V))
    (hs'' : s'' ∈ FinSeq X) : Tr₃ (FinSeq X) B e c s c' s' c'' s'' ↔
      ∃ x y z, DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y ∧
        DefBy M c'' (assign σ s'') z ∧ snoc (snoc (snoc ∅ x) y) z ∈ Sat M e := by
  have hx : opair c s ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc, hs⟩
  have hy : opair c' s' ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc', hs'⟩
  have hz : opair c'' s'' ∈ prod (Vs omega) (FinSeq X) := opair_mem_prod.2 ⟨hc'', hs''⟩
  have h0 := empty_mem_FinSeq (prod (Vs omega) (FinSeq X))
  have k1 := snoc_mem_FinSeq h0 hx
  have k2 := snoc_mem_FinSeq k1 hy
  have hd : dom (snoc ∅ (opair c s)) = num 1 := by rw [dom_snoc h0 hx, dom_empty_eq]; rfl
  have hd' : dom (snoc (snoc ∅ (opair c s)) (opair c' s')) = num 2 := by
    rw [dom_snoc k1 hy, hd]; rfl
  have hd'' : dom (snoc (snoc (snoc ∅ (opair c s)) (opair c' s')) (opair c'' s'')) = num 3 := by
    rw [dom_snoc k2 hz, hd']; rfl
  have h1 := h.exists_tr_iff (snoc_mem_FinSeq k2 hz) he
  simp only [vals_snoc k2 hz, vals_snoc k1 hy, vals_snoc h0 hx, vals_empty,
    forall_isTm_snoc k2 hz, forall_isTm_snoc k1 hy, forall_isTm_snoc h0 hx] at h1
  simp only [hd, hd', hd'', dom_empty_eq] at h1
  refine Iff.trans ?_ (h1.trans ⟨?_, ?_⟩)
  · unfold Tr₃
    refine exists_congr fun C => and_congr_right fun _ => exists_congr fun F => and_congr_right
      fun _ => exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨h2, h3, h4, h5⟩ => ⟨⟨⟨⟨fun i hi => (notMem_empty i hi).elim, h2⟩, h3⟩, h4⟩, h5⟩,
      fun ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ => ⟨h2.2, h3, h4, h5⟩⟩
  · rintro ⟨_, ⟨_, z, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, h3, rfl⟩, h4⟩
    exact ⟨x, y, z, h1, h2, h3, h4⟩
  · rintro ⟨x, y, z, h1, h2, h3, h4⟩
    exact ⟨_, ⟨_, z, ⟨_, y, ⟨_, x, rfl, h1, rfl⟩, h2, rfl⟩, h3, rfl⟩, h4⟩

/-! ### Formulas of set theory, equality and membership -/

theorem tr₁_code_iff (φ : L.BoundedFormula Empty 1) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) :
    Tr₁ (FinSeq X) B (code φ) c s ↔ ∃ x, DefBy M c (assign σ s) x ∧ RIn M φ ![x] := by
  rw [h.tr₁_iff (code_mem_Vs φ) hc hs]
  refine exists_congr fun x => and_congr_right fun h1 => ?_
  rw [← sq_mem_Sat φ (c := ![x]) (fun i => by fin_cases i; exact h1.1)]
  exact Iff.rfl

theorem tr₃_code_iff (φ : L.BoundedFormula Empty 3) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hc' : c' ∈ Vs (omega : V)) (hs' : s' ∈ FinSeq X) (hc'' : c'' ∈ Vs (omega : V))
    (hs'' : s'' ∈ FinSeq X) : Tr₃ (FinSeq X) B (code φ) c s c' s' c'' s'' ↔
      ∃ x y z, DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y ∧
        DefBy M c'' (assign σ s'') z ∧ RIn M φ ![x, y, z] := by
  rw [h.tr₃_iff (code_mem_Vs φ) hc hs hc' hs' hc'' hs'']
  refine exists_congr fun x => exists_congr fun y => exists_congr fun z =>
    and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 => ?_
  rw [← sq_mem_Sat φ (c := ![x, y, z]) (fun i => by
    fin_cases i; exacts [h1.1, h2.1, h3.1])]
  exact Iff.rfl

theorem gd_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) :
    Gd (FinSeq X) B c s ↔ ∃ x, DefBy M c (assign σ s) x := by
  have h0 := omega_subset_Vs_omega (V := V) _ empty_mem_omega
  rw [Gd, h.tr₁_iff (show cTop ∈ Vs (omega : V) from cEq_mem h0 h0) hc hs]
  refine exists_congr fun x => ⟨fun h1 => h1.1, fun h1 => ⟨h1, ?_⟩⟩
  rw [cTop, mem_Sat_cEq (snoc_mem_FinSeq (empty_mem_FinSeq M) h1.1)]

omit h in
theorem app_snoc_snoc (hx : x ∈ M) (hy : y ∈ M) :
    snoc (snoc ∅ x) y ∈ FinSeq M ∧ app (snoc (snoc ∅ x) y) ∅ = x ∧
      app (snoc (snoc ∅ x) y) (num 1) = y := by
  have h1 := snoc_mem_FinSeq (empty_mem_FinSeq M) hx
  have h2 : dom (snoc ∅ x) = succ ∅ := by rw [dom_snoc (empty_mem_FinSeq M) hx, dom_empty_eq]
  refine ⟨snoc_mem_FinSeq h1 hy, ?_, ?_⟩
  · rw [app_snoc h1 hy (h2 ▸ mem_succ.2 (.inr rfl)), app_snoc_empty hx]
  · have h3 := app_snoc_dom h1 hy
    rwa [h2] at h3

theorem eqv_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) : Eqv (FinSeq X) B c s c' s' ↔
      ∃ x, DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') x := by
  rw [Eqv, h.tr₂_iff (cEq_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))) hc hs hc' hs']
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := app_snoc_snoc h1.1 h2.1
    rw [mem_Sat_cEq h4, h5, h6] at h3
    exact ⟨x, h1, h3 ▸ h2⟩
  · rintro ⟨x, h1, h2⟩
    obtain ⟨h4, h5, h6⟩ := app_snoc_snoc h1.1 h2.1
    exact ⟨x, x, h1, h2, by rw [mem_Sat_cEq h4, h5, h6]⟩

theorem mem_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) : Mem (FinSeq X) B c s c' s' ↔
      ∃ x y, DefBy M c (assign σ s) x ∧ DefBy M c' (assign σ s') y ∧ x ∈ y := by
  rw [Mem, h.tr₂_iff (cMem_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))) hc hs hc' hs']
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun h1 =>
    and_congr_right fun h2 => ?_
  obtain ⟨h4, h5, h6⟩ := app_snoc_snoc h1.1 h2.1
  rw [mem_Sat_cMem h4, h5, h6]

/-- The term for a constant defines the value of the constant. -/
theorem defBy_const (hx : x ∈ X) : DefBy M cVar (assign σ (snoc ∅ x)) y ↔ y = app σ x := by
  have h0 := empty_mem_FinSeq X
  have h1 : assign σ (snoc ∅ x) = snoc ∅ (app σ x) := by
    rw [assign_snoc h.app_mem h0 hx, eq_empty_of_dom (assign_mem h.app_mem h0) (by
      rw [dom_assign, dom_empty_eq])]
  have h2 : DefBy M cVar (assign σ (snoc ∅ x)) (app σ x) := by
    refine ⟨h.app_mem x hx, fun z hz => ?_⟩
    obtain ⟨h4, h5, h6⟩ := app_snoc_snoc (h.app_mem x hx) hz
    rw [h1, cVar, mem_Sat_cEq h4, h5, h6]
    exact eq_comm
  exact ⟨fun h3 => h3.unique h2, fun h3 => h3 ▸ h2⟩

end IsTermMod

end Larson2012
