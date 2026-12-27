module

public import Larson2012.Sharps.TermModelRelations

/-!
# The model of a theory with the conditions of the sharp satisfies ZF and `V = L(ℝ)` (Section 7)

Let the transitive set `M` with the assignment `σ` be a model of the theory `B` (`IsTermMod`), and
let `B` satisfy the conditions `IsThy`. Every finite sequence of elements of `M` consists of the
values of finitely many terms (`IsTermMod.exists_params`), so the conditions on terms are statements
about the elements of `M`: the set `M` is a model of ZF (`IsTermMod.isZFs`), and every element of
`M` is constructible in `M` from the reals of `M` (`IsTermMod.inL_reals`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B C C' F F' M S X a c c' c'' d e f i k q q' r s s' s'' t t' v w x y z α σ : V}

namespace IsTermMod

variable (h : IsTermMod X B M σ)
include h

/-! ### Terms with given values -/

theorem eqv_iff_eq (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (hx : DefBy M c (assign σ s) x) (hy : DefBy M c' (assign σ s') y) :
    Eqv (FinSeq X) B c s c' s' ↔ x = y := by
  rw [h.eqv_iff hc hs hc' hs']
  exact ⟨fun ⟨z, h1, h2⟩ => (hx.unique h1).trans (h2.unique hy), fun h1 => ⟨x, hx, h1 ▸ hy⟩⟩

theorem mem_iff_mem (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (hx : DefBy M c (assign σ s) x) (hy : DefBy M c' (assign σ s') y) :
    Mem (FinSeq X) B c s c' s' ↔ x ∈ y := by
  rw [h.mem_iff hc hs hc' hs']
  exact ⟨fun ⟨x', y', h1, h2, h3⟩ => by rwa [hx.unique h1, hy.unique h2],
    fun h1 => ⟨x, y, hx, hy, h1⟩⟩

theorem opair_iff_eq (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hc' : c' ∈ Vs (omega : V))
    (hs' : s' ∈ FinSeq X) (hc'' : c'' ∈ Vs (omega : V)) (hs'' : s'' ∈ FinSeq X)
    (hx : DefBy M c (assign σ s) x) (hy : DefBy M c' (assign σ s') y)
    (hz : DefBy M c'' (assign σ s'') z) :
    Tr₃ (FinSeq X) B (code opairF.{u}) c s c' s' c'' s'' ↔ x = opair y z := by
  have h1 : RIn M opairF.{u} ![x, y, z] ↔ x = opair y z :=
    (rIn_iff_of_delta0 h.trans d0_isPair.{u}.choose_spec.1 (by
      simp only [Fin.forall_fin_succ]; exact ⟨hx.1, hy.1, hz.1, fun i => i.elim0⟩)).trans
        (d0_isPair.{u}.choose_spec.2 ⟨V⟩ ![x, y, z]).symm
  rw [h.tr₃_code_iff _ hc hs hc' hs' hc'' hs'', ← h1]
  exact ⟨fun ⟨x', y', z', h2, h3, h4, h5⟩ => by
    rwa [hx.unique h2, hy.unique h3, hz.unique h4], fun h2 => ⟨x, y, z, hx, hy, hz, h2⟩⟩

/-- A finite sequence of elements of `M` consists of the values of finitely many terms. -/
theorem exists_vals (hs : s ∈ FinSeq M) :
    ∃ t, t ∈ FinSeq (prod (Vs omega) (FinSeq X)) ∧ Vals M σ t s := by
  refine FinSeq_induction_mem (Q := fun s => ∃ t, t ∈ FinSeq (prod (Vs omega) (FinSeq X)) ∧
    Vals M σ t s) ⟨∅, empty_mem_FinSeq _, vals_empty.2 rfl⟩ (fun s x _ hx ⟨t, ht, h1⟩ => ?_) hs
  obtain ⟨c, r, hc, hr, h2⟩ := h.onto x hx
  have h3 := opair_mem_prod.2 ⟨hc, hr⟩
  exact ⟨_, snoc_mem_FinSeq ht h3, (vals_snoc ht h3).2 ⟨s, x, h1, h2, rfl⟩⟩

/-- **Parameters.** Every finite sequence of elements of `M` is represented by terms, so that the
truth of a formula for these terms and one more term is its truth in `M`. -/
theorem exists_params (hs : s ∈ FinSeq M) : ∃ C F q, C ∈ Vs (omega : V) ∧ F ∈ Vs (omega : V) ∧
    q ∈ FinSeq X ∧ Tr B cTop C F q ∧ ∀ d c r x, d ∈ Vs (omega : V) → c ∈ Vs (omega : V) →
      r ∈ FinSeq X → DefBy M c (assign σ r) x →
        (TrE (FinSeq X) B d C F q c r ↔ snoc s x ∈ Sat M d) := by
  have h0 := omega_subset_Vs_omega (V := V) _ empty_mem_omega
  obtain ⟨t, ht, h1⟩ := h.exists_vals hs
  obtain ⟨C, F, q, hC, hF, hq, hR⟩ := exists_rep ht
  refine ⟨C, F, q, hC, hF, hq, (h.tr_iff hq ht hR (cEq_mem h0 h0)).2 ⟨s, h1, ?_⟩,
    fun d c r x hd hc hr h2 => ?_⟩
  · rw [mem_Sat_cEq hs]
  · rw [h.trE_iff hC hF hq ht hR hd hc hr]
    exact ⟨fun ⟨v, y, h3, h4, h5⟩ => by rwa [h1.unique h3, h2.unique h4],
      fun h3 => ⟨s, x, h1, h2, h3⟩⟩

/-- A formula without free variables in the theory is true in `M`. -/
theorem realize_of_mem (φ : L.BoundedFormula Empty 0) (h1 : opair (code φ) ∅ ∈ B)
    (c : Fin 0 → setSub M) : φ.Realize Empty.elim c := by
  have h2 := (h.truth _ _ (code_mem_Vs φ) (empty_mem_FinSeq _)).1 h1
  have h3 := assign_mem h.app_mem (empty_mem_FinSeq X)
  rw [eq_empty_of_dom h3 (by rw [dom_assign, dom_empty_eq])] at h2
  rw [← rIn_iff, ← sq_mem_Sat φ fun i => i.elim0]
  exact h2

variable (hT : IsThy (FinSeq X) B)
include hT

/-! ### The axioms -/

theorem realize_axF (c : Fin 0 → setSub M) : (axF.{u}).Realize Empty.elim c :=
  h.realize_of_mem _ (hT.ax ∅ (empty_mem_FinSeq _) dom_empty_eq) c

/-- **The model of a theory with the conditions of the sharp is a model of ZF.** -/
theorem isZFs : IsZFs M := by
  have h1 := h.realize_axF hT ![]
  simp only [axF, BoundedFormula.realize_inf, BoundedFormula.realize_all] at h1
  obtain ⟨h1, h2, h3, h4, -⟩ := h1
  have e1 : ∀ c : Fin 1 → setSub M, Fin.snoc ![] (c 0) = c := fun c =>
    funext fun i => by fin_cases i; rfl
  have e2 : ∀ c : Fin 2 → setSub M, Fin.snoc (Fin.snoc ![] (c 0)) (c 1) = c := fun c =>
    funext fun i => by fin_cases i <;> rfl
  refine ⟨h.trans, ?_, fun x y => upair_mem_of_realize h.trans fun c => e2 c ▸ h1 (c 0) (c 1),
    fun x => sUnion_mem_of_realize h.trans fun c => e1 c ▸ h2 (c 0),
    fun x => sep_subset_mem_of_realize h.trans fun c => e1 c ▸ h3 (c 0), fun D hD => ?_⟩
  · -- an inductive set
    have h5 : ∃ w : setSub M, (∃ z : setSub M, z ∈ w ∧ ∀ t : setSub M, t ∉ z) ∧
        ∀ x : setSub M, x ∈ w → ∃ y : setSub M, y ∈ w ∧ ∀ z : setSub M, z ∈ y ↔ z ∈ x ∨ z = x := by
      simpa [infF, Fin.snoc] using h4
    obtain ⟨w, ⟨z, hz, h6⟩, h7⟩ := h5
    refine ⟨w, w.2, ?_, fun x hx => ?_⟩
    · rw [show (∅ : V) = z from (eq_empty_iff.2 fun t ht => h6 ⟨t, h.trans _ z.2 t ht⟩
        (SetModel.coe_mem_coe.1 ht)).symm]
      exact SetModel.coe_mem_coe.2 hz
    · obtain ⟨y, hy, h8⟩ := h7 ⟨x, h.trans _ w.2 x hx⟩ (SetModel.coe_mem_coe.1 hx)
      rw [show succ x = y from SetModel.ext fun t => ?_]
      · exact SetModel.coe_mem_coe.2 hy
      · rw [mem_succ]
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have htM : t ∈ M := ht.elim (h.trans _ (h.trans _ w.2 x hx) t)
            (· ▸ h.trans _ w.2 x hx)
          exact SetModel.coe_mem_coe.2 ((h8 ⟨t, htM⟩).2 (ht.imp SetModel.coe_mem_coe.1 Subtype.ext))
        · exact ((h8 ⟨t, h.trans _ y.2 t ht⟩).1 (SetModel.coe_mem_coe.1 ht)).imp
            SetModel.coe_mem_coe.2 (congrArg Subtype.val)
  · obtain ⟨-, d, hd, s, hs, h5⟩ := mem_PDef.1 hD
    obtain ⟨C, F, q, hC, hF, hq, h6, h7⟩ := h.exists_params hs
    refine ⟨fun a ha => ?_, fun a ha h8 => ?_⟩
    · -- separation
      obtain ⟨c, r, hc, hr, h8⟩ := h.onto a ha
      obtain ⟨b, hb, t, ht, h9, h10⟩ := hT.separation C hC F hF q hq h6 d hd c hc r hr
        ((h.gd_iff hc hr).2 ⟨a, h8⟩)
      obtain ⟨y, hy⟩ := (h.gd_iff hb ht).1 h9
      rw [show a ∩ D = y from SetModel.ext fun z => ?_]
      · exact hy.1
      · have key : z ∈ M → (z ∈ y ↔ z ∈ a ∧ z ∈ D) := fun hz => by
          obtain ⟨c', r', hc', hr', h11⟩ := h.onto z hz
          have h12 := h10 c' hc' r' hr' ((h.gd_iff hc' hr').2 ⟨z, h11⟩)
          rwa [h.mem_iff_mem hc' hr' hb ht h11 hy, h.mem_iff_mem hc' hr' hc hr h11 h8,
            h7 d c' r' z hd hc' hr' h11, ← h5 z hz] at h12
        rw [mem_inter]
        exact ⟨fun hz => (key (h.trans _ ha z hz.1)).2 hz,
          fun hz => (key (h.trans _ hy.1 z hz)).1 hz⟩
    · -- collection
      obtain ⟨c, r, hc, hr, h9⟩ := h.onto a ha
      obtain ⟨b, hb, t, ht, h10, h11⟩ := hT.collection C hC F hF q hq h6 d hd c hc r hr
        ((h.gd_iff hc hr).2 ⟨a, h9⟩) fun c' hc' r' hr' h10 => by
          obtain ⟨x, a', hx, ha', h11⟩ := (h.mem_iff hc' hr' hc hr).1 h10
          obtain ⟨y, hy, h12⟩ := h8 x (h9.unique ha' ▸ h11)
          have hp := (mem_PDef.1 hD).1 _ h12
          obtain ⟨c₁, r₁, hc₁, hr₁, k₁⟩ := h.onto y hy
          obtain ⟨c₂, r₂, hc₂, hr₂, k₂⟩ := h.onto _ hp
          exact ⟨c₁, hc₁, r₁, hr₁, c₂, hc₂, r₂, hr₂,
            (h.opair_iff_eq hc₂ hr₂ hc' hr' hc₁ hr₁ k₂ hx k₁).2 rfl,
            (h7 d c₂ r₂ _ hd hc₂ hr₂ k₂).2 ((h5 _ hp).1 h12)⟩
      obtain ⟨y, hy⟩ := (h.gd_iff hb ht).1 h10
      refine ⟨y, hy.1, fun x hx => ?_⟩
      obtain ⟨c', r', hc', hr', h12⟩ := h.onto x (h.trans _ ha x hx)
      obtain ⟨c₁, hc₁, r₁, hr₁, h13, c₂, hc₂, r₂, hr₂, h14, h15⟩ := h11 c' hc' r' hr'
        ((h.mem_iff_mem hc' hr' hc hr h12 h9).2 hx)
      obtain ⟨z, y', k₁, hy', h16⟩ := (h.mem_iff hc₁ hr₁ hb ht).1 h13
      obtain ⟨p, -, -, k₂, -⟩ := (h.tr₃_code_iff _ hc₂ hr₂ hc' hr' hc₁ hr₁).1 h14
      obtain rfl := (h.opair_iff_eq hc₂ hr₂ hc' hr' hc₁ hr₁ k₂ h12 k₁).1 h14
      exact ⟨z, hy.unique hy' ▸ h16, (h5 _ k₂.1).2 ((h7 d c₂ r₂ _ hd hc₂ hr₂ k₂).1 h15)⟩

/-- Every element of the model is constructible in the model from its reals. -/
theorem inL_reals [IsZF (setSub M)] (x : setSub M) : InL (Rl (setSub M)) x := by
  have h1 := h.realize_axF hT ![]
  simp only [axF, BoundedFormula.realize_inf] at h1
  exact (up_inLReals.{u}.choose_spec ⟨setSub M⟩ ![]).2 h1.2.2.2.2.2 x

end IsTermMod

end Larson2012
