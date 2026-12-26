module

public import Larson2012.Sharps.ModelAxioms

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
  {A B C C' F F' M N S X a c c' c'' d e e' f i k m p q q' r s s' s'' t t' v w x x' y z α σ : V}

/-- A real is not hereditarily finite. -/
theorem notMem_Vs_omega_of_mem_Rl (hx : x ∈ Rl V) : x ∉ Vs (omega : V) := fun h => by
  have h1 := (mem_Vs isOrd_omega).1 h
  have h2 := rk_mem_of_mem_tc (y := rk x) (isTrans_tc _ _ (subset_tc _ _
    (by simp [opair] : upair (rk x) (rk x) ∈ opair (rk x) (app x (rk x)))) _ (by simp))
  rw [rk_ord (isOrd_rk x)] at h2
  exact mem_asymm h2 (rk_mem ((mem_Rl.1 hx).opair_app_mem h1))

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

variable (hT : IsThy (FinSeq X) B)
include hT

/-- A term satisfies the formula "`x` is a real" if and only if its value is a real. -/
theorem tr₁_real_iff (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X)
    (hx : DefBy M c (assign σ s) x) :
    Tr₁ (FinSeq X) B (code realF.{u}) c s ↔ IsFunc x omega omega := by
  have := (h.isZFs hT).isZF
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
  have := (h.isZFs hT).isZF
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
  have hc : (cVar : V) ∈ Vs (omega : V) := cEq_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))
  have hv := (h.defBy_const haX).2 rfl
  obtain ⟨h2, h3⟩ := hT.real _ hr hd fun h' =>
    notMem_Vs_omega_of_mem_Rl (hA.1 _ ha) (h1 ▸ h')
  have h4 := (h.tr₁_real_iff hT hc hr hv).1 h2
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
  have hc : (cVar : V) ∈ Vs (omega : V) := cEq_mem (omega_subset_Vs_omega _ empty_mem_omega)
    (omega_subset_Vs_omega _ (num_mem_omega 1))
  refine ⟨fun hx => ⟨h.app_real hT hA hx ▸ h.app_mem x (mem_union.2 (.inl hx)),
    mem_Rl.1 (hA.1 _ hx)⟩, fun ⟨hx, h1⟩ => ?_⟩
  obtain ⟨c, s, hc', hs, h2⟩ := h.onto x hx
  obtain ⟨r, hr, hd, h3, h4⟩ := hT.isReal c hc' s hs ((h.tr₁_real_iff hT hc' hs h2).2 h1)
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

end IsTermMod

end Larson2012
