module

public import Larson2012.Basic.SetTheory.DefinableHulls
public import Larson2012.Sharps.ConditionsOfModel

/-!
# The theory of a term model satisfies the conditions on the sharp (Section 7)

Let the model `M` of ZF with the assignment `σ` be a model of the theory `B` (`IsTermMod`).

* `IsTermMod.const_iff`, `IsTermMod.defn_iff`: the conditions on constants and on definitions.
* `IsTermMod.ax_mem`: the axioms belong to `B` if `V = L(ℝ)` holds in `M`.
* `IsTermMod.exists_hfTerm`: every hereditarily finite set has a term.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {B C C' F F' K M X a b c c' d e i j k q q' r s s' t v w x y z σ : V}

namespace IsTermMod

variable (h : IsTermMod X B M σ)
include h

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
