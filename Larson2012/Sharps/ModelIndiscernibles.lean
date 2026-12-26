module

public import Larson2012.Sharps.ModelAxioms
public import Larson2012.Sharps.UnboundedIndiscernibles

/-!
# The model of a theory with the conditions of the sharp is a level of `L(A)` (Section 7)

Let `A` be the set of the reals of `L(A)`, and let the transitive set `M` with the assignment `σ` be
a model of a theory `B` that satisfies the conditions `IsThy` for the constants in `A ∪ ω`.

* `IsTermMod.defBy_of_hfTerm`: the terms for hereditarily finite sets define these sets.
* `IsTermMod.app_real`: every constant for a real of `A` denotes this real, and `A` is the set of
  the reals of `M` (`IsTermMod.coe_reals`).
* `IsTermMod.eq_Lv`: the set `M` is a level `L_β(A)`.
* `IsTermMod.isRem`: the values of the constants `i_n` form an unbounded set of remarkable
  indiscernibles for `L_β(A)`, and `B` is the theory of these indiscernibles
  (`IsTermMod.emTh_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B I M N X a c e e' f f' i k m n' p r s w x x' β σ : V}

/-- A real is not hereditarily finite. -/
theorem notMem_Vs_omega_of_mem_Rl (hx : x ∈ Rl V) : x ∉ Vs (omega : V) := fun h => by
  have h1 := (mem_Vs isOrd_omega).1 h
  have h2 := rk_mem_of_mem_tc (y := rk x) (isTrans_tc _ _ (subset_tc _ _
    (by simp [opair] : upair (rk x) (rk x) ∈ opair (rk x) (app x (rk x)))) _ (by simp))
  rw [rk_ord (isOrd_rk x)] at h2
  exact mem_asymm h2 (rk_mem ((mem_Rl.1 hx).opair_app_mem h1))

theorem cVar_mem : (cVar : V) ∈ Vs (omega : V) := cEq_mem
  (omega_subset_Vs_omega _ empty_mem_omega) (omega_subset_Vs_omega _ (num_mem_omega 1))

/-- The assignment of the constant `i_n` to the number `n`. -/
theorem interp_id (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V))
    (hf : ∀ i, i ∈ N → app f i = i) (hp : p ∈ FinSeq (A ∪ N)) : interp f p = p := by
  refine (isFn_interp f p).ext (mem_FinSeq_dom hp).2.isFn fun i hi => ?_
  rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h1 | h1
  · exact app_interp_real hi (hA _ h1)
  · rw [app_interp_omega hi (mem_omega_subset hN _ h1), hf _ h1]

/-- The first `N` numbers form an increasing sequence. It gives every constant `i_n` with `n < N`
the value `n`. -/
theorem exists_isIncr_id (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V)) :
    ∃ f, IsIncr f N omega ∧ (∀ i, i ∈ N → app f i = i) ∧
      ∀ p, p ∈ FinSeq (A ∪ N) → interp f p = p := by
  obtain ⟨f, hf⟩ : ∃ f, f = lam N fun i => i := ⟨_, rfl⟩
  have h1 : ∀ i, i ∈ N → app f i = i := fun i hi => hf ▸ app_lam hi
  refine ⟨f, ⟨(hf ▸ isFn_lam _ : IsFn f N).isFunc fun i hi => ?_, fun i j hj hij => ?_⟩, h1,
    fun p hp => interp_id hA hN h1 hp⟩
  · rw [h1 i hi]; exact mem_omega_subset hN _ hi
  · rwa [h1 j hj, h1 i ((isOrd_of_mem_omega hN).1 _ hj _ hij)]

/-- The sequence with the only entry `x`. -/
theorem singleton_seq (hx : x ∈ X) : snoc ∅ x ∈ FinSeq X ∧ dom (snoc ∅ x) = num 1 ∧
    app (snoc ∅ x) ∅ = x := by
  have h0 := empty_mem_FinSeq X
  exact ⟨snoc_mem_FinSeq h0 hx, by rw [dom_snoc h0 hx, dom_empty_eq]; rfl, app_snoc_empty hx⟩

theorem eq_singleton_seq (hr : r ∈ FinSeq X) (hd : dom r = num 1) :
    app r ∅ ∈ X ∧ r = snoc ∅ (app r ∅) := by
  have h1 : (∅ : V) ∈ dom r := hd ▸ mem_succ.2 (.inr rfl)
  have h2 := (mem_FinSeq_dom hr).2.app_mem h1
  obtain ⟨h3, h4, h5⟩ := singleton_seq h2
  refine ⟨h2, finSeq_ext hr h3 (hd.trans h4.symm) fun i hi => ?_⟩
  rw [hd] at hi
  rcases mem_succ.1 hi with hi | rfl
  · exact (notMem_empty i hi).elim
  · exact h5.symm

namespace IsTermMod

section Base

variable (h : IsTermMod X B M σ)
include h

/-- A term for a hereditarily finite set defines this set. -/
theorem defBy_of_hfTerm (hw : HFTerm (FinSeq X) B w c) : DefBy M c (assign σ ∅) w := by
  obtain ⟨Z, hZ, ⟨Y, hY, hf⟩, hwd, rfl, h1⟩ := hw
  have h0 := empty_mem_FinSeq X
  have hYH : ∀ y, y ∈ Y → y ∈ Vs (omega : V) := isTrans_Vs isOrd_omega _ hY
  refine mem_induction (P := fun x => x ∈ dom Z → DefBy M (app Z x) (assign σ ∅) x)
    (by prove_def) (fun x ih hx => ?_) w hwd
  obtain ⟨h2, h3⟩ := h1 x hx
  obtain ⟨h4, h5⟩ := h3 ∅ h0 dom_empty_eq
  have hZx := hYH _ (hf.app_mem hx)
  obtain ⟨v, hv⟩ := (h.gd_iff hZx h0).1 h4
  suffices x = v by rwa [← this] at hv
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have h6 := ih z hz (h2 z hz)
    have hZz := hYH _ (hf.app_mem (h2 z hz))
    exact (h.mem_iff_mem hZz h0 hZx h0 h6 hv).1 ((h5 _ hZz ∅ h0 ((h.gd_iff hZz h0).2 ⟨z, h6⟩)).2
      ⟨z, hz, (h.eqv_iff_eq hZz h0 hZz h0 h6 h6).2 rfl⟩)
  · obtain ⟨c, s, hc, hs, h6⟩ := h.onto z (h.trans _ hv.1 z hz)
    obtain ⟨y, hy, h7⟩ := (h5 c hc s hs ((h.gd_iff hc hs).2 ⟨z, h6⟩)).1
      ((h.mem_iff_mem hc hs hZx h0 h6 hv).2 hz)
    rwa [(h.eqv_iff_eq hc hs (hYH _ (hf.app_mem (h2 y hy))) h0 h6 (ih y hy (h2 y hy))).1 h7]

variable (hZ : IsZFs M)
include hZ

/-- A term satisfies the formula "`x` is a real" if and only if its value is a real. -/
theorem tr₁_real_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hx : DefBy M c (assign σ s) x) :
    Tr₁ (FinSeq X) B (code realF.{u}) c s ↔ IsFunc x omega omega := by
  have := hZ.isZF
  have h1 : RIn M realF.{u} ![x] ↔ IsFunc x omega omega := by
    have h2 := (rIn_iff realF.{u} ![(⟨x, hx.1⟩ : setSub M)]).trans
      (up_isReal.{u}.choose_spec ⟨setSub M⟩ ![⟨x, hx.1⟩]).symm
    rw [show (fun i => ((![⟨x, hx.1⟩] : Fin 1 → setSub M) i : V)) = ![x] from
      funext fun i => by fin_cases i; rfl] at h2
    exact h2.trans (mem_Rl.trans ((setEmb h.trans).isReal_iff (x := ⟨x, hx.1⟩)).symm)
  rw [h.tr₁_code_iff _ hc hs, ← h1]
  exact ⟨fun ⟨y, h2, h3⟩ => hx.unique h2 ▸ h3, fun h2 => ⟨x, hx, h2⟩⟩

/-- A term satisfies the formula "`x` is an ordinal" if and only if its value is an ordinal. -/
theorem tr₁_ord_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hx : DefBy M c (assign σ s) x) : Tr₁ (FinSeq X) B (code ordF.{u}) c s ↔ IsOrd x := by
  have := hZ.isZF
  have h1 : RIn M ordF.{u} ![x] ↔ IsOrd x := by
    have h2 := (rIn_iff ordF.{u} ![(⟨x, hx.1⟩ : setSub M)]).trans
      (up_isOrdinal.{u}.choose_spec ⟨setSub M⟩ ![⟨x, hx.1⟩]).symm
    rw [show (fun i => ((![⟨x, hx.1⟩] : Fin 1 → setSub M) i : V)) = ![x] from
      funext fun i => by fin_cases i; rfl] at h2
    exact h2.trans ((setEmb h.trans).isOrd_iff (x := ⟨x, hx.1⟩)).symm
  rw [h.tr₁_code_iff _ hc hs, ← h1]
  exact ⟨fun ⟨y, h2, h3⟩ => hx.unique h2 ▸ h3, fun h2 => ⟨x, hx, h2⟩⟩

end Base

variable (h : IsTermMod (A ∪ omega) B M σ) (hT : IsThy (FinSeq (A ∪ omega)) B)
  (hA : IsRealsOf A)

include h hT hA in
/-- **The constants for reals denote these reals.** -/
theorem app_real (ha : a ∈ A) : app σ a = a := by
  have haX : a ∈ A ∪ omega := mem_union.2 (.inl ha)
  obtain ⟨hr, hd, h1⟩ := singleton_seq haX
  have hc : (cVar : V) ∈ Vs (omega : V) := cVar_mem
  have hv := (h.defBy_const haX).2 rfl
  obtain ⟨h2, h3⟩ := hT.real _ hr hd fun h' =>
    notMem_Vs_omega_of_mem_Rl (hA.1 _ ha) (h1 ▸ h')
  have h4 := (h.tr₁_real_iff (h.isZFs hT) hc hr hv).1 h2
  have key : ∀ w, w ∈ Vs (omega : V) → (w ∈ a ↔ w ∈ app σ a) := fun w hw => by
    obtain ⟨c, hc', h5, h6⟩ := h3 w hw
    have h0 := empty_mem_FinSeq (A ∪ omega)
    have h7 := h6 ∅ h0 dom_empty_eq
    rwa [h1, h.mem_iff_mem hc' h0 hc hr (h.defBy_of_hfTerm h5) hv] at h7
  have hV : ∀ {x w : V}, IsFunc x omega omega → w ∈ x → w ∈ Vs (omega : V) := fun hx hw => by
    obtain ⟨m, k, hm, hk, rfl⟩ := mem_prod.1 (hx.1 _ hw)
    exact opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega hm) (mem_Vs_omega_of_mem_omega hk)
  exact SetModel.ext fun w => ⟨fun hw => (key w (hV h4 hw)).2 hw,
    fun hw => (key w (hV (mem_Rl.1 (hA.1 _ ha)) hw)).1 hw⟩

include h hT hA in
/-- **The set of the reals of the model is `A`.** -/
theorem mem_reals_iff : x ∈ A ↔ x ∈ M ∧ IsFunc x omega omega := by
  have hc : (cVar : V) ∈ Vs (omega : V) := cVar_mem
  refine ⟨fun hx => ⟨h.app_real hT hA hx ▸ h.app_mem x (mem_union.2 (.inl hx)),
    mem_Rl.1 (hA.1 _ hx)⟩, fun ⟨hx, h1⟩ => ?_⟩
  obtain ⟨c, s, hc', hs, h2⟩ := h.onto x hx
  obtain ⟨r, hr, hd, h3, h4⟩ := hT.isReal c hc' s hs ((h.tr₁_real_iff (h.isZFs hT) hc' hs h2).2 h1)
  obtain ⟨h5, h6⟩ := eq_singleton_seq hr hd
  have h7 : app r ∅ ∈ A := (mem_union.1 h5).resolve_right fun h' => h3 (omega_subset_Vs_omega _ h')
  rw [h6, h.eqv_iff_eq hc' hs hc (singleton_seq h5).1 h2 ((h.defBy_const h5).2 rfl),
    h.app_real hT hA h7] at h4
  exact h4 ▸ h7

include h hT hA in
/-- **The model is a level of `L(A)`.** -/
theorem eq_Lv : IsOrd (sep M fun ξ => IsOrd ξ) ∧ M = Lv A (sep M fun ξ => IsOrd ξ) := by
  have hZ := h.isZFs hT
  have := hZ.isZF
  have h1 : ((Rl (setSub M) : setSub M) : V) = A := SetModel.ext fun x => by
    rw [h.mem_reals_iff hT hA]
    constructor
    · intro hx
      have hxM := h.trans _ (Rl (setSub M)).2 x hx
      have h2 : (⟨x, hxM⟩ : setSub M) ∈ Rl (setSub M) := SetModel.coe_mem_coe.1 hx
      exact ⟨hxM, ((setEmb h.trans).isReal_iff (x := ⟨x, hxM⟩)).2 (mem_Rl.1 h2)⟩
    · rintro ⟨hxM, hx⟩
      have h2 : (⟨x, hxM⟩ : setSub M) ∈ Rl (setSub M) :=
        mem_Rl.2 (((setEmb h.trans).isReal_iff (x := ⟨x, hxM⟩)).1 hx)
      exact SetModel.coe_mem_coe.2 h2
  have hAM : A ∈ M := h1 ▸ (Rl (setSub M)).2
  refine eq_Lv_of_forall_inL hZ hAM fun x => ?_
  have h2 := h.inL_reals hT x
  rwa [show Rl (setSub M) = ⟨A, hAM⟩ from Subtype.ext h1] at h2

/-! ### The constants for the indiscernibles -/

include h hT in
theorem isOrd_app (hn : n' ∈ (omega : V)) : IsOrd (app σ n') := by
  have hnX : n' ∈ A ∪ omega := mem_union.2 (.inr hn)
  obtain ⟨hr, hd, h1⟩ := singleton_seq hnX
  exact (h.tr₁_ord_iff (h.isZFs hT) cVar_mem hr ((h.defBy_const hnX).2 rfl)).1
    (hT.ord _ hr hd (by rw [h1]; exact omega_subset_Vs_omega _ hn))

include h hT in
theorem app_mem_app (hm : m ∈ (omega : V)) (hn : n' ∈ (omega : V)) :
    m ∈ n' ↔ app σ m ∈ app σ n' := by
  have key : ∀ {m k : V}, m ∈ (omega : V) → k ∈ (omega : V) → m ∈ k → app σ m ∈ app σ k := by
    intro m k hm hk hmk
    have hmX : m ∈ A ∪ omega := mem_union.2 (.inr hm)
    have hkX : k ∈ A ∪ omega := mem_union.2 (.inr hk)
    obtain ⟨hr, hd, h1⟩ := singleton_seq hmX
    obtain ⟨hr', hd', h1'⟩ := singleton_seq hkX
    refine (h.mem_iff_mem cVar_mem hr cVar_mem hr' ((h.defBy_const hmX).2 rfl)
      ((h.defBy_const hkX).2 rfl)).1 (hT.incr _ hr _ hr' hd hd' ?_ ?_)
    · rw [h1']; exact omega_subset_Vs_omega _ hk
    · rw [h1, h1']; exact ⟨omega_subset_Vs_omega _ hm, hmk⟩
  refine ⟨key hm hn, fun h1 => ?_⟩
  rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hn) with h2 | rfl | h2
  · exact h2
  · exact (mem_irrefl _ h1).elim
  · exact (mem_asymm h1 (key hn hm h2)).elim

include h hT in
theorem app_inj_omega (hm : m ∈ (omega : V)) (hn : n' ∈ (omega : V)) (h1 : app σ m = app σ n') :
    m = n' := by
  rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hn) with h2 | h2 | h2
  · exact (mem_irrefl _ (h1 ▸ (h.app_mem_app hT hm hn).1 h2)).elim
  · exact h2
  · exact (mem_irrefl _ (h1 ▸ (h.app_mem_app hT hn hm).1 h2)).elim

variable (hI : ∀ x, x ∈ I ↔ ∃ k, k ∈ (omega : V) ∧ x = app σ k)

include h hT hI in
/-- An increasing sequence of values of constants comes from an increasing sequence of numbers. -/
theorem exists_isIncr_omega (hN : N ∈ (omega : V)) (he : IsIncr e N I) :
    ∃ f, IsIncr f N omega ∧ ∀ i, i ∈ N → app e i = app σ (app f i) := by
  obtain ⟨f, hf, h1⟩ := exists_fn_of_mem_omega (R := fun i k => k ∈ (omega : V) ∧
    app e i = app σ k) hN fun i hi => (hI _).1 (he.1.app_mem hi)
  refine ⟨f, ⟨hf.isFunc fun i hi => (h1 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h1 i hi).2⟩
  have hi := (isOrd_of_mem_omega hN).1 _ hj _ hij
  rw [h.app_mem_app hT (h1 i hi).1 (h1 j hj).1, ← (h1 i hi).2, ← (h1 j hj).2]
  exact he.2 i j hj hij

include h hT hA in
theorem interp_eq_assign (hN : N ∈ (omega : V))
    (he : ∀ i, i ∈ N → app e i = app σ (app f i)) (hp : p ∈ FinSeq (A ∪ N)) :
    interp e p = assign σ (interp f p) := by
  have hd := (isFn_interp f p).dom_eq
  refine (isFn_interp e p).ext (hd ▸ isFn_assign σ (interp f p)) fun i hi => ?_
  rw [app_assign (hd.symm ▸ hi)]
  rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h1 | h1
  · rw [app_interp_real hi (hA.notMem_omega _ h1), app_interp_real hi (hA.notMem_omega _ h1),
      h.app_real hT hA h1]
  · have h2 := mem_omega_subset hN _ h1
    rw [app_interp_omega hi h2, app_interp_omega hi h2, he _ h1]

/-- The entries of the assignment at the places of the constants for reals and for
indiscernibles. -/
theorem _root_.Larson2012.IsRealsOf.app_interp (hA : IsRealsOf A) (hN : N ∈ (omega : V))
    (hf : IsIncr f N omega) (hp : p ∈ FinSeq (A ∪ N)) (hi : i ∈ dom p) :
    (app p i ∈ A ∧ app (interp f p) i = app p i ∧ app (interp f p) i ∉ Vs (omega : V)) ∨
      (app p i ∈ N ∧ app (interp f p) i = app f (app p i) ∧
        app (interp f p) i ∈ Vs (omega : V)) := by
  rcases mem_union.1 ((mem_FinSeq_dom hp).2.app_mem hi) with h1 | h1
  · have h2 := app_interp_real (e := f) hi (hA.notMem_omega _ h1)
    exact .inl ⟨h1, h2, h2 ▸ notMem_Vs_omega_of_mem_Rl (hA.1 _ h1)⟩
  · have h2 := app_interp_omega (e := f) hi (mem_omega_subset hN _ h1)
    exact .inr ⟨h1, h2, h2 ▸ omega_subset_Vs_omega _ (hf.1.app_mem h1)⟩

/-- Two assignments of increasing sequences of numbers are similar. -/
theorem _root_.Larson2012.IsRealsOf.sim_interp (hA : IsRealsOf A) (hN : N ∈ (omega : V))
    (hf : IsIncr f N omega) (hf' : IsIncr f' N omega) (hp : p ∈ FinSeq (A ∪ N)) :
    Sim (interp f p) (interp f' p) := by
  have hNO := isOrd_of_mem_omega hN
  refine ⟨dom p, omega_subset_Vs_omega _ (mem_FinSeq_dom hp).1, (isFn_interp f p).dom_eq,
    (isFn_interp f' p).dom_eq, fun i hi => ?_, fun i hi j hj h1 h2 => ?_⟩
  · rcases hA.app_interp hN hf hp hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hA.app_interp hN hf' hp hi with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact ⟨iff_of_false h3 k3, fun _ => h2.trans k2.symm⟩
    · exact (hA.notMem_omega _ h1 (mem_omega_subset hN _ k1)).elim
    · exact (hA.notMem_omega _ k1 (mem_omega_subset hN _ h1)).elim
    · exact ⟨iff_of_true h3 k3, fun h4 => (h4 h3).elim⟩
  · obtain ⟨h3, h4, -⟩ := (hA.app_interp hN hf hp hi).resolve_left fun h' => h'.2.2 h1
    obtain ⟨k3, k4, -⟩ := (hA.app_interp hN hf hp hj).resolve_left fun h' => h'.2.2 h2
    obtain ⟨-, l4, l5⟩ := (hA.app_interp hN hf' hp hi).resolve_left fun h' =>
      hA.notMem_omega _ h'.1 (mem_omega_subset hN _ h3)
    obtain ⟨-, m4, -⟩ := (hA.app_interp hN hf' hp hj).resolve_left fun h' =>
      hA.notMem_omega _ h'.1 (mem_omega_subset hN _ k3)
    rw [and_iff_right h1, and_iff_right l5, h4, k4, l4, m4, hf.mem_iff hNO h3 k3,
      hf'.mem_iff hNO h3 k3]

variable (hβ : IsOrd β) (hM : M = Lv A β)

include h hT hA hI hβ hM in
/-- **The values of the constants `i_n` are remarkable indiscernibles.** -/
theorem isRem : IsRem A β I := by
  have hZ : IsZFs (Lv A β) := hM ▸ h.isZFs hT
  have hω : ∀ {f p N : V}, N ∈ (omega : V) → IsIncr f N omega → p ∈ FinSeq (A ∪ N) →
    interp f p ∈ FinSeq (A ∪ omega) := fun hN hf hp => interp_mem hA.notMem_omega hN hf.1 hp
  refine ⟨fun x hx => ?_, fun ξ hξ => ?_, fun N e e' c p hN he he' hc hp => ?_,
    fun N m e e' c p x x' hN hmN he he' hee hc hp hx hx' hxm => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (hI x).1 hx
    exact hZ.mem_of_isOrd hβ (h.isOrd_app hT hk) (hM ▸ h.app_mem k (mem_union.2 (.inr hk)))
  · obtain ⟨c, s, hc, hs, h1⟩ := h.onto ξ (hM ▸ ord_subset_Lv A hβ _ hξ)
    obtain ⟨r, hr, hd, h2, h3⟩ := hT.unbounded c hc s hs
      ((h.tr₁_ord_iff (h.isZFs hT) hc hs h1).2 (hβ.mem hξ))
    obtain ⟨h4, h5⟩ := eq_singleton_seq hr hd
    have h6 : app r ∅ ∈ (omega : V) := (mem_union.1 h4).resolve_left fun h' =>
      notMem_Vs_omega_of_mem_Rl (hA.1 _ h') h2
    refine ⟨app σ (app r ∅), (hI _).2 ⟨_, h6, rfl⟩, ?_⟩
    rw [h5] at h3
    exact (h.mem_iff_mem hc hs cVar_mem (singleton_seq h4).1 h1 ((h.defBy_const h4).2 rfl)).1 h3
  · obtain ⟨f, hf, h1⟩ := h.exists_isIncr_omega hT hI hN he
    obtain ⟨f', hf', h1'⟩ := h.exists_isIncr_omega hT hI hN he'
    rw [h.interp_eq_assign hT hA hN h1 hp, h.interp_eq_assign hT hA hN h1' hp, ← hM,
      ← h.truth c _ hc (hω hN hf hp), ← h.truth c _ hc (hω hN hf' hp)]
    exact ⟨hT.indisc _ (hω hN hf hp) _ (hω hN hf' hp) (hA.sim_interp hN hf hf' hp) c hc,
      hT.indisc _ (hω hN hf' hp) _ (hω hN hf hp) (hA.sim_interp hN hf' hf hp) c hc⟩
  · have hNO := isOrd_of_mem_omega hN
    obtain ⟨f, hf, h1⟩ := h.exists_isIncr_omega hT hI hN he
    obtain ⟨f', hf', h1'⟩ := h.exists_isIncr_omega hT hI hN he'
    rw [h.interp_eq_assign hT hA hN h1 hp, ← hM] at hx
    rw [h.interp_eq_assign hT hA hN h1' hp, ← hM] at hx'
    have hs := hω hN hf hp
    have hs' := hω hN hf' hp
    have hmX : app f m ∈ A ∪ omega := mem_union.2 (.inr (hf.1.app_mem hmN))
    have hmX' : app f' m ∈ A ∪ omega := mem_union.2 (.inr (hf'.1.app_mem hmN))
    obtain ⟨hr, hd, h2⟩ := singleton_seq hmX
    obtain ⟨hr', hd', h2'⟩ := singleton_seq hmX'
    have hV := omega_subset_Vs_omega _ (hf.1.app_mem hmN)
    have hV' := omega_subset_Vs_omega _ (hf'.1.app_mem hmN)
    rw [h1 m hmN] at hxm
    refine (h.eqv_iff_eq hc hs hc hs' hx hx').1 (hT.rem _ hs _ hs' (hA.sim_interp hN hf hf' hp) _ hr
      _ hr' hd hd' (by rwa [h2]) (by rwa [h2']) (fun k _ hk i hi h3 => ?_) c hc
        ((h.gd_iff hc hs).2 ⟨x, hx⟩) ((h.gd_iff hc hs').2 ⟨x', hx'⟩)
          ((h.mem_iff_mem hc hs cVar_mem hr hx ((h.defBy_const hmX).2 rfl)).2 hxm))
    have hi' : i ∈ dom p := by rwa [← hk, (isFn_interp f p).dom_eq] at hi
    obtain ⟨h4, h5, -⟩ := (hA.app_interp hN hf hp hi').resolve_left fun h' => h'.2.2 h3
    obtain ⟨-, h5', h6'⟩ := (hA.app_interp hN hf' hp hi').resolve_left fun h' =>
      hA.notMem_omega _ h'.1 (mem_omega_subset hN _ h4)
    rw [h2, h2', and_iff_right h3, and_iff_right h6', and_iff_right hV, and_iff_right hV', h5, h5',
      hf.mem_iff hNO h4 hmN, hf'.mem_iff hNO h4 hmN, hf.mem_iff hNO hmN h4,
      hf'.mem_iff hNO hmN h4]
    refine ⟨Iff.rfl, Iff.rfl, fun h7 => ?_⟩
    exact h.app_inj_omega hT (hf.1.app_mem h4) (hf'.1.app_mem h4)
      ((h1 _ h4).symm.trans ((hee _ h7).trans (h1' _ h4)))

include h hT hA hI hβ hM in
/-- The theory of the indiscernibles is the given theory. -/
theorem emTh_eq (hB : B ⊆ sentences A) : emTh A β I = B := by
  have hR := h.isRem hT hA hI hβ hM
  refine SetModel.ext fun z => ?_
  suffices ∀ c p, c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ omega) →
      (opair c p ∈ emTh A β I ↔ opair c p ∈ B) by
    constructor
    · intro hz
      obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (emTh_subset A β I z hz)
      exact (this c p hc hp).1 hz
    · intro hz
      obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (hB z hz)
      exact (this c p hc hp).2 hz
  intro c p hc hp
  obtain ⟨N, hN, hp'⟩ := exists_mem_FinSeq_union hp
  have hNω := mem_omega_subset hN
  -- the first `N` constants
  obtain ⟨f, -, h1, h3⟩ := exists_isIncr_id hA.notMem_omega hN
  obtain ⟨e, he⟩ : ∃ e, e = lam N fun i => app σ i := ⟨_, rfl⟩
  have h2 : ∀ i, i ∈ N → app e i = app σ i := fun i hi => he ▸ app_lam hi
  have hei : IsIncr e N I := ⟨(he ▸ isFn_lam _ : IsFn e N).isFunc fun i hi =>
    (hI _).2 ⟨i, hNω _ hi, h2 i hi⟩, fun i j hj hij => by
      have hi := (isOrd_of_mem_omega hN).1 _ hj _ hij
      rw [h2 j hj, h2 i hi]
      exact (h.app_mem_app hT (hNω _ hi) (hNω _ hj)).1 hij⟩
  rw [hR.mem_emTh_iff hA.notMem_omega hN hei hc hp', h.interp_eq_assign hT hA hN
    (fun i hi => by rw [h1 i hi, h2 i hi]) hp', h3 p hp', ← hM,
    h.truth c p hc hp]

end IsTermMod

end Larson2012
