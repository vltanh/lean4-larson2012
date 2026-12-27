module

public import Larson2012.Sharps.ConditionsOfModel
public import Larson2012.Sharps.SharpOfConditions
public import Larson2012.Sharps.RemarkableModels
public import SetModel.Reflection.SectionTrees

/-!
# The sharp satisfies the conditions (Section 7)

Let `B = A^#`. The model `Γ(B, ω)`, with the identity on `A` and the enumeration of its
indiscernibles, is a model of the theory `B` for the constants in `A ∪ ω` (`IsFrame.isTermMod`), and
its indiscernibles are remarkable (`IsSharp.isRem`). Therefore `B` satisfies the conditions `IsThy`
(`IsSharp.isThy`). The relation `∈` between the terms of `Γ(B, α)` is well-founded, because it is
the relation `∈` between their values (`IsSharp.exists_minimal_term`).

Conversely, a theory with the conditions and with this wellfoundedness for all countable `α` is the
sharp (`isSharp_iff_isThy`). For a theory with the conditions the relations `TermMem` and `SntMem`
are well-founded in the same cases (`IsThy.wf_sntMem_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {A B I M X q q' r y β φ σ : V}

/-- The constant in a sequence `r` of length `1` has the value `σ(r(0))`. -/
theorem IsTermMod.defBy_cVar (h : IsTermMod X B M σ) (hr : r ∈ FinSeq X) (hd : dom r = num 1) :
    DefBy M cVar (assign σ r) y ↔ y = app σ (app r ∅) := by
  obtain ⟨h1, h2⟩ := eq_singleton_seq hr hd
  conv_lhs => rw [h2]
  exact h.defBy_const h1

namespace IsFrame

/-- **The model `Γ(B, ω)` is a model of the theory `B`** for the constants in `A ∪ ω`. -/
theorem isTermMod (h : IsFrame A B omega β I φ) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) :
    IsTermMod (A ∪ omega) B (Lv A β) (frameVal A omega φ) where
  trans := h.1.isZF.1
  func := (isFn_lam _).isFunc (h.frameVal_mem hA)
  truth d q hd hq := by
    obtain ⟨N, hN, hq'⟩ := exists_mem_FinSeq_union hq
    obtain ⟨f, hf, -, h1⟩ := exists_isIncr_id hA hN
    obtain ⟨g, hg, h2⟩ := h.assign_interp hA hA hN hf hq'
    rw [h.1.theory N g d q hN hg hd hq', h2, h1 q hq']
  onto _ hx := h.exists_term hA hA hx

/-- **Two similar sequences of constants** are given by one sequence `p` of constants and two
increasing sequences of indiscernibles, and every member of these comes from an entry. -/
theorem exists_interp_assign (h : IsFrame A B omega β I φ) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hq : q ∈ FinSeq (A ∪ omega)) (hd : dom q' = dom q)
    (h1 : ∀ i, i ∈ dom q → (app q i ∈ A ∧ app q' i = app q i) ∨
      (app q i ∈ (omega : V) ∧ app q' i ∈ (omega : V)))
    (h2 : ∀ i j, i ∈ dom q → j ∈ dom q → app q i ∈ (omega : V) → app q j ∈ (omega : V) →
      (app q i ∈ app q j ↔ app q' i ∈ app q' j)) :
    ∃ N e e' p, N ∈ (omega : V) ∧ IsIncr e N I ∧ IsIncr e' N I ∧ p ∈ FinSeq (A ∪ N) ∧
      interp e p = assign (frameVal A omega φ) q ∧ interp e' p = assign (frameVal A omega φ) q' ∧
      ∀ k, k ∈ N → ∃ i, i ∈ dom q ∧ app e k = app (frameVal A omega φ) (app q i) ∧
        app e' k = app (frameVal A omega φ) (app q' i) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = frameVal A omega φ := ⟨_, rfl⟩
  have hσA : ∀ a, a ∈ A → app σ a = a := fun a ha => hσ ▸ app_frameVal_real ha
  have hσω : ∀ n, n ∈ (omega : V) → app σ n = app φ n := fun n hn =>
    hσ ▸ app_frameVal_ord hA hn
  rw [← hσ]
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ w, w ∈ τ ↔ ∃ i, i ∈ dom q ∧ app q i ∈ (omega : V) ∧
      w = opair (app φ (app q i)) (app φ (app q' i)) :=
    ⟨repl (sep (dom q) fun i => app q i ∈ (omega : V)) fun i =>
      opair (app φ (app q i)) (app φ (app q' i)), fun w => (mem_repl (by prove_def)).trans
        ⟨fun ⟨i, hi, h3⟩ => have h4 := (mem_sep (by prove_def)).1 hi; ⟨i, h4.1, h4.2, h3⟩,
          fun ⟨i, hi, h3, h4⟩ => ⟨i, (mem_sep (by prove_def)).2 ⟨hi, h3⟩, h4⟩⟩⟩
  have h3 : ∀ {i}, i ∈ dom q → app q i ∈ (omega : V) → app q' i ∈ (omega : V) := fun hi h4 =>
    ((h1 _ hi).resolve_left fun h5 => hA _ h5.1 h4).2
  have hτI : τ ⊆ prod I I := fun w hw => by
    obtain ⟨i, hi, h4, rfl⟩ := (hτ w).1 hw
    exact opair_mem_prod.2 ⟨h.app_mem h4, h.app_mem (h3 hi h4)⟩
  have hτm : PresMem τ := fun a a' b b' ha hb => by
    obtain ⟨i, hi, h4, h5⟩ := (hτ _).1 ha
    obtain ⟨j, hj, h6, h7⟩ := (hτ _).1 hb
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h7
    rw [← h.2.2.1 _ _ h4 h6, ← h.2.2.1 _ _ (h3 hi h4) (h3 hj h6)]
    exact h2 i j hi hj h4 h6
  -- the sequence of the pairs of values
  obtain ⟨w, hw⟩ : ∃ w, w = lam (dom q) fun i => opair (app σ (app q i)) (app σ (app q' i)) :=
    ⟨_, rfl⟩
  have hwf : IsFn w (dom q) := hw ▸ isFn_lam _
  have hwd := hwf.dom_eq
  have hwa : ∀ i, i ∈ dom q → app w i = opair (app σ (app q i)) (app σ (app q' i)) :=
    fun i hi => hw ▸ app_lam hi
  have hwF : w ∈ FinSeq (idR A ∪ τ) := mem_FinSeq_of_isFunc (mem_FinSeq_dom hq).1
    (hwf.isFunc fun i hi => by
      rw [hwa i hi]
      rcases h1 i hi with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h5, hσA _ h4]; exact mem_union.2 (.inl (opair_mem_idR.2 ⟨h4, rfl⟩))
      · rw [hσω _ h4, hσω _ h5]; exact mem_union.2 (.inr ((hτ _).2 ⟨i, hi, h4, rfl⟩)))
  obtain ⟨N, e, e', p, hN, he, he', hp, h4, h5, h6⟩ := exists_interp_pair_onto hA h.1.isOrd_mem
    h.1.isOrd_mem hτI hτm hwF
  refine ⟨N, e, e', p, hN, he, he', hp, h4.trans ?_, h5.trans ?_, fun k hk => ?_⟩
  · refine (hwd ▸ isFn_fsq w).ext (isFn_assign σ q) fun i hi => ?_
    rw [app_fsq_of_mem (hwd.symm ▸ hi), hwa i hi, pfst_opair, app_assign hi]
  · refine (hwd ▸ isFn_snq w).ext (hd ▸ isFn_assign σ q') fun i hi => ?_
    rw [app_snq_of_mem (hwd.symm ▸ hi), hwa i hi, psnd_opair, app_assign (hd.symm ▸ hi)]
  · obtain ⟨i, hi, h7⟩ := h6 k hk
    rw [hwd] at hi
    exact ⟨i, hi, (opair_inj.1 ((hwa i hi).symm.trans h7)).1.symm,
      (opair_inj.1 ((hwa i hi).symm.trans h7)).2.symm⟩

end IsFrame

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {A B I c d m n' q q' s s' x y α β φ : V}

/-- **The indiscernibles of a model `Γ(A^#, α)` for a limit ordinal `α` are remarkable.** This is a
statement about finitely many indiscernibles, and it holds in the model for `ω₁`, in which there are
limit indices above all indices. -/
theorem IsSharp.isRem (hB : IsSharp A B) (h : IsEM A B β I) (hl : IsLim (ot I)) : IsRem A β I := by
  have hA := hB.1.notMem_omega
  obtain ⟨γ, J, hJ, hJκ⟩ := hB.2.2 _ (isOrd_csucc (omega : V))
  obtain ⟨hl', hL⟩ := hJ.exists_limit_index (isCard_csucc _) (omega_mem_csucc (Subset.refl _)) hJκ
  have hT := hJ.emTh_eq hA hl' hL hB.2.1
  exact (hJ.isRem hA hl' hL).of_theory hJ.isOrd hA (hJκ ▸ subset_csucc isOrd_omega) hJ.isZF h.isOrd
    h.subset hl (fun N e c p hN he hc hp => hT ▸ h.theory N e c p hN he hc hp)
    fun x hx => h.exists_defBy hA hx

/-- The two sequences of constants in the hypothesis of the condition of indiscernibility, entry by
entry. -/
theorem IsRealsOf.of_sim (hA : IsRealsOf A) (hq : q ∈ FinSeq (A ∪ omega))
    (hq' : q' ∈ FinSeq (A ∪ omega)) (h : Sim q q') : dom q' = dom q ∧
      (∀ i, i ∈ dom q → (app q i ∈ A ∧ app q' i = app q i) ∨
        (app q i ∈ (omega : V) ∧ app q' i ∈ (omega : V))) ∧
      ∀ i j, i ∈ dom q → j ∈ dom q → app q i ∈ (omega : V) → app q j ∈ (omega : V) →
        (app q i ∈ app q j ↔ app q' i ∈ app q' j) := by
  obtain ⟨K, -, h1, h2, h3, h4⟩ := h
  have hd : dom q' = dom q := h2.trans h1.symm
  have hV : ∀ {x}, x ∈ A → x ∉ Vs (omega : V) := fun hx => notMem_Vs_omega_of_mem_Rl (hA.1 _ hx)
  have hω : ∀ {x}, x ∈ (omega : V) → x ∈ Vs (omega : V) := fun hx => omega_subset_Vs_omega _ hx
  have h5 : ∀ i, i ∈ dom q → (app q i ∈ A ∧ app q' i = app q i) ∨
      (app q i ∈ (omega : V) ∧ app q' i ∈ (omega : V)) := fun i hi => by
    obtain ⟨h6, h7⟩ := h3 i (h1 ▸ hi)
    rcases mem_union.1 ((mem_FinSeq_dom hq).2.app_mem hi) with h8 | h8
    · exact .inl ⟨h8, (h7 (hV h8)).symm⟩
    · exact .inr ⟨h8, (mem_union.1 ((mem_FinSeq_dom hq').2.app_mem (hd ▸ hi))).resolve_left
        fun h9 => hV h9 (h6.1 (hω h8))⟩
  refine ⟨hd, h5, fun i j hi hj h6 h7 => ?_⟩
  have h8 := h4 i (h1 ▸ hi) j (h1 ▸ hj) (hω h6) (hω h7)
  have h9 := ((h5 i hi).resolve_left fun h => hV h.1 (hω h6)).2
  rwa [and_iff_right (hω h6), and_iff_right (hω h9)] at h8

namespace IsFrame

variable (h : IsFrame A B omega β I φ) (hB : IsSharp A B)
include h hB

/-- Similar sequences of constants satisfy the same sentences. -/
theorem indisc (hq : q ∈ FinSeq (A ∪ omega)) (hq' : q' ∈ FinSeq (A ∪ omega)) (hs : Sim q q')
    (hd : d ∈ Vs (omega : V)) (h1 : opair d q ∈ B) : opair d q' ∈ B := by
  have hA := hB.1.notMem_omega
  have hM := h.isTermMod hA
  obtain ⟨h2, h3, h4⟩ := hB.1.of_sim hq hq' hs
  obtain ⟨N, e, e', p, hN, he, he', hp, h5, h6, -⟩ := h.exists_interp_assign hA hq h2 h3 h4
  rw [hM.truth d q hd hq, ← h5, ← h.1.theory N e d p hN he hd hp] at h1
  rwa [hM.truth d q' hd hq', ← h6, ← h.1.theory N e' d p hN he' hd hp]

/-- **Remarkability for terms.** If a term `t(s)` defines an ordinal below `i_n`, then it defines
the same ordinal from a similar sequence `s'` that agrees with `s` on the constants below `i_n`. -/
theorem remarkable (hs : s ∈ FinSeq (A ∪ omega)) (hs' : s' ∈ FinSeq (A ∪ omega)) (hS : Sim s s')
    (hn : n' ∈ (omega : V)) (hm : m ∈ (omega : V))
    (h1 : ∀ i, i ∈ dom s → app s i ∈ (omega : V) → (app s i ∈ n' ↔ app s' i ∈ m) ∧
      (n' ∈ app s i ↔ m ∈ app s' i) ∧ (app s i ∈ n' → app s i = app s' i))
    (hc : c ∈ Vs (omega : V)) (hx : DefBy (Lv A β) c (assign (frameVal A omega φ) s) x)
    (hy : DefBy (Lv A β) c (assign (frameVal A omega φ) s') y) (hxn : x ∈ app φ n') : x = y := by
  have hA := hB.1.notMem_omega
  have hM := h.isTermMod hA
  have hR := hB.isRem h.1 h.isLim_ot
  have hX : ∀ {k}, k ∈ (omega : V) → k ∈ A ∪ omega := fun hk => mem_union.2 (.inr hk)
  obtain ⟨h2, h3, h4⟩ := hB.1.of_sim hs hs' hS
  -- the sequences with the additional entries `n` and `m`
  have hq := snoc_mem_FinSeq hs (hX hn)
  have hq' := snoc_mem_FinSeq hs' (hX hm)
  have hd := dom_snoc hs (hX hn)
  have hd' := dom_snoc hs' (hX hm)
  have hl := app_snoc_dom hs (hX hn)
  have hl' := app_snoc_dom hs' (hX hm)
  rw [h2] at hl' hd'
  have hi : ∀ {i}, i ∈ dom s → app (snoc s n') i = app s i ∧ app (snoc s' m) i = app s' i :=
    fun hi => ⟨app_snoc hs (hX hn) hi, app_snoc hs' (hX hm) (h2 ▸ hi)⟩
  obtain ⟨N, e, e', p, hN, he, he', hp, h5, h6, h7⟩ := h.exists_interp_assign hA hq
    (hd'.trans hd.symm) (fun i hi' => by
      rcases mem_succ.1 (hd ▸ hi') with h8 | rfl
      · rw [(hi h8).1, (hi h8).2]; exact h3 i h8
      · rw [hl, hl']; exact .inr ⟨hn, hm⟩)
    fun i j hi' hj' h8 h9 => by
      rcases mem_succ.1 (hd ▸ hi') with h10 | rfl <;> rcases mem_succ.1 (hd ▸ hj') with h11 | rfl
      · rw [(hi h10).1, (hi h11).1] at *
        rw [(hi h10).2, (hi h11).2]
        exact h4 i j h10 h11 h8 h9
      · rw [(hi h10).1] at *
        rw [(hi h10).2, hl, hl']
        exact (h1 i h10 h8).1
      · rw [(hi h11).1] at *
        rw [(hi h11).2, hl, hl']
        exact (h1 j h11 h9).2.1
      · rw [hl, hl']; exact iff_of_false (mem_irrefl _) (mem_irrefl _)
  -- the last entry of `p` is the index of the additional indiscernible
  have hσn : ∀ {k}, k ∈ (omega : V) → app (frameVal A omega φ) k = app φ k := fun hk =>
    app_frameVal_ord hA hk
  rw [assign_snoc hM.app_mem hs (hX hn), hσn hn] at h5
  rw [assign_snoc hM.app_mem hs' (hX hm), hσn hm] at h6
  have hsσ := assign_mem hM.app_mem hs
  have hsσ' := assign_mem hM.app_mem hs'
  have hnM := hσn hn ▸ hM.app_mem _ (hX hn)
  have hmM := hσn hm ▸ hM.app_mem _ (hX hm)
  obtain ⟨p, k, hp₀, hk, hpd, rfl⟩ := exists_eq_snoc hp (l := dom s) (by
    rw [← (isFn_interp e p).dom_eq, h5, dom_snoc hsσ hnM, dom_assign])
  have hIM : ∀ {ι}, ι ∈ I → ι ∈ Lv A β := fun hι =>
    ord_subset_Lv A h.1.isOrd _ (h.1.subset _ hι)
  have hAM : ∀ {a}, a ∈ A → a ∈ Lv A β := fun ha =>
    isTrans_Lv A β _ (self_mem_Lv A β) _ ha
  have hpM : ∀ {e}, IsIncr e N I → interp e p ∈ FinSeq (Lv A β) := fun he =>
    FinSeq_mono (fun x hx => (mem_union.1 hx).elim hAM hIM) _ (interp_mem hA hN he.1 hp₀)
  rcases mem_union.1 hk with hkA | hkN
  · have h8 := app_snoc_dom hsσ hnM
    have h9 := app_snoc_dom hp₀ hk
    rw [dom_assign, ← hpd, ← h5, app_interp_real
      (by rw [dom_snoc hp₀ hk]; exact mem_succ.2 (.inr rfl)) (h9.symm ▸ hA _ hkA), h9] at h8
    exact (not_isOrd_of_mem_Rl (hB.1.1 _ hkA) (h8 ▸ h.1.isOrd_mem _ (h.app_mem hn))).elim
  have hkω := mem_omega_subset hN _ hkN
  rw [interp_snoc_num hp₀ hk (hpM he) (hIM (he.1.app_mem hkN)) hkω] at h5
  rw [interp_snoc_num hp₀ hk (hpM he') (hIM (he'.1.app_mem hkN)) hkω] at h6
  obtain ⟨h5, h8⟩ := snoc_inj (hpM he) hsσ (hIM (he.1.app_mem hkN)) hnM h5
  obtain ⟨h6, h9⟩ := snoc_inj (hpM he') hsσ' (hIM (he'.1.app_mem hkN)) hmM h6
  refine hR.remarkable N k e e' c p x y hN hkN he he' (fun i hi' => ?_) hc hp₀ (h5 ▸ hx) (h6 ▸ hy)
    (h8 ▸ hxn)
  have hlt := he.2 i k hkN hi'
  obtain ⟨j, hj, h10, h11⟩ := h7 i ((isOrd_of_mem_omega hN).1 _ hkN _ hi')
  rcases mem_succ.1 (hd ▸ hj) with hj | rfl
  · rw [(hi hj).1] at h10
    rw [(hi hj).2] at h11
    rcases h3 j hj with ⟨-, h12⟩ | ⟨h12, -⟩
    · rw [h10, h11, h12]
    · rw [h10, hσn h12, h8, ← h.2.2.1 _ _ h12 hn] at hlt
      rw [h10, h11, (h1 j hj h12).2.2 hlt]
  · rw [hl, hσn hn, ← h8] at h10
    exact (mem_irrefl _ (h10 ▸ hlt)).elim

/-- **The theory `A^#` satisfies the conditions.** -/
theorem isThy : IsThy (FinSeq (A ∪ omega)) B := by
  have hA := hB.1.notMem_omega
  have hM := h.isTermMod hA
  have hZ := h.1.isZF
  have := hZ.isZF
  have h0 : ∅ ∈ Lv A β := hZ.Vs_omega_subset _ (omega_subset_Vs_omega _ empty_mem_omega)
  have hVω : ∀ {x}, x ∈ (omega : V) → x ∈ Vs (omega : V) := fun hx => omega_subset_Vs_omega _ hx
  have hVA : ∀ {x}, x ∈ A → x ∉ Vs (omega : V) := fun hx => notMem_Vs_omega_of_mem_Rl (hB.1.1 _ hx)
  -- the constants
  have hreal : ∀ {r}, r ∈ FinSeq (A ∪ omega) → dom r = num 1 → app r ∅ ∉ Vs (omega : V) →
      app r ∅ ∈ A := fun hr hd h1 =>
    (mem_union.1 (eq_singleton_seq hr hd).1).resolve_right fun h2 => h1 (hVω h2)
  have hnum : ∀ {r}, r ∈ FinSeq (A ∪ omega) → dom r = num 1 → app r ∅ ∈ Vs (omega : V) →
      app r ∅ ∈ (omega : V) := fun hr hd h1 =>
    (mem_union.1 (eq_singleton_seq hr hd).1).resolve_left fun h2 => hVA h2 h1
  have hrealv : ∀ {r}, r ∈ FinSeq (A ∪ omega) → dom r = num 1 → app r ∅ ∉ Vs (omega : V) →
      DefBy (Lv A β) cVar (assign (frameVal A omega φ) r) (app r ∅) := fun hr hd h1 =>
    (hM.defBy_cVar hr hd).2 (app_frameVal_real (hreal hr hd h1)).symm
  have hnumv : ∀ {r}, r ∈ FinSeq (A ∪ omega) → dom r = num 1 → app r ∅ ∈ Vs (omega : V) →
      DefBy (Lv A β) cVar (assign (frameVal A omega φ) r) (app φ (app r ∅)) := fun hr hd h1 =>
    (hM.defBy_cVar hr hd).2 (app_frameVal_ord hA (hnum hr hd h1)).symm
  constructor
  case congr =>
    intro C _ F _ q hq C' _ F' _ q' hq' hC ⟨K, _, hK, hT⟩ hE d hd
    exact hM.tr_congr hq hq' hC (hK ▸ hT) hE hd
  case good => exact fun C hC F hF q hq => hM.tr_top_iff hC hF hq
  case top => exact fun C _ F _ q hq d hd => hM.tr_top hq hd
  case imp => exact fun C hC F hF q hq h1 a ha b hb => hM.tr_imp hC hF hq h1 ha hb
  case all => exact fun C hC F hF q hq h1 a ha => hM.tr_all hC hF hq h1 ha
  case shape => exact fun C hC F hF q hq d hd => hM.tr_shape hC hF hq hd
  case atom_mem => exact fun C hC F hF q hq h1 i hi j hj => hM.tr_mem hC hF hq h1 h0 hi hj
  case atom_eq => exact fun C hC F hF q hq h1 i hi j hj => hM.tr_eq hC hF hq h1 h0 hi hj
  case symm =>
    intro c hc s hs c' hc' s' hs'
    rw [hM.eqv_iff hc hs hc' hs', hM.eqv_iff hc' hs' hc hs]
    exact fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩
  case mem_eqv =>
    exact fun c hc s hs c' hc' s' hs' h1 b hb r hr =>
      (hM.eqv_mem_left hc hs hc' hs' h1 b hb r hr).1.1
  case eqv_mem =>
    exact fun c hc s hs c' hc' s' hs' h1 b hb r hr =>
      (hM.eqv_mem_left hc hs hc' hs' h1 b hb r hr).2.1
  case ext => exact fun c hc s hs c' hc' s' hs' => hM.eqv_of_forall hc hs hc' hs'
  case empty =>
    intro e he hd
    obtain rfl := eq_empty_of_dom he hd
    exact hM.empty_term h0
  case const =>
    intro C _ F _ q hq hd ⟨K, _, hK, hT⟩ h1 d
    exact hM.const_iff hq hd (hK ▸ hT) h1
  case defn =>
    intro c hc s hs c' hc' s' hs' h1 h2 C _ F _ q hq k _ hk hC ⟨K, _, hK, hT⟩ h3
    subst hk
    exact hM.defn_iff hc hs hc' hs' h1 h2 hq hC (hK ▸ hT) h3
  case ax =>
    intro e he hd
    obtain rfl := eq_empty_of_dom he hd
    exact hM.ax_mem hZ fun x => by
      have h1 := hZ.inL h.1.isOrd (self_mem_Lv A β) x
      rwa [show (⟨A, self_mem_Lv A β⟩ : setSub (Lv A β)) = Rl (setSub (Lv A β)) from
        Subtype.ext (hB.1.coe_Rl h.1.isOrd hZ).symm] at h1
  case separation =>
    exact fun C hC F hF q hq h1 d hd a ha r hr => hM.tr_separation hC hF hq h1 hZ hd ha hr
  case collection =>
    exact fun C hC F hF q hq h1 d hd a ha r hr => hM.tr_collection hC hF hq h1 hZ hd ha hr
  case isReal =>
    intro c hc s hs h1
    obtain ⟨x, hx, -⟩ := (hM.tr₁_code_iff _ hc hs).1 h1
    have hxA : x ∈ A := hB.1.2 _ (mem_Rl.2 ((hM.tr₁_real_iff hZ hc hs hx).1 h1))
      ⟨β, h.1.isOrd, hx.1⟩
    obtain ⟨hr, hd, h2⟩ := singleton_seq (X := A ∪ omega) (mem_union.2 (.inl hxA))
    have h3 : app (snoc ∅ x) ∅ ∉ Vs (omega : V) := by rw [h2]; exact hVA hxA
    refine ⟨_, hr, hd, h3, (hM.eqv_iff_eq hc hs cVar_mem hr hx (hrealv hr hd h3)).2 h2.symm⟩
  case real =>
    intro r hr hd h1
    have hx := hrealv hr hd h1
    refine ⟨(hM.tr₁_real_iff hZ cVar_mem hr hx).2 (mem_Rl.1 (hB.1.1 _ (hreal hr hd h1))),
      fun w hw => ?_⟩
    obtain ⟨c, hc, h2⟩ := hM.exists_hfTerm hZ hw
    refine ⟨c, hc, h2, fun e he hed => ?_⟩
    obtain rfl := eq_empty_of_dom he hed
    exact (hM.mem_iff_mem hc he cVar_mem hr (hM.defBy_of_hfTerm h2) hx).symm
  case ord =>
    intro r hr hd h1
    exact (hM.tr₁_ord_iff hZ cVar_mem hr (hnumv hr hd h1)).2
      (h.1.isOrd_mem _ (h.app_mem (hnum hr hd h1)))
  case incr =>
    intro r hr r' hr' hd hd' h1' ⟨h1, h2⟩
    exact (hM.mem_iff_mem cVar_mem hr cVar_mem hr' (hnumv hr hd h1) (hnumv hr' hd' h1')).2
      ((h.2.2.1 _ _ (hnum hr hd h1) (hnum hr' hd' h1')).1 h2)
  case unbounded =>
    intro c hc s hs h1
    obtain ⟨x, hx, -⟩ := (hM.tr₁_code_iff _ hc hs).1 h1
    have hxβ := hZ.mem_of_isOrd h.1.isOrd ((hM.tr₁_ord_iff hZ hc hs hx).1 h1) hx.1
    obtain ⟨ι, hι, h2⟩ := h.1.unbounded h.isLim_ot x hxβ
    obtain ⟨n, hn, rfl⟩ := h.2.2.2 ι hι
    obtain ⟨hr, hd, h3⟩ := singleton_seq (X := A ∪ omega) (mem_union.2 (.inr hn))
    have h4 : app (snoc ∅ n) ∅ ∈ Vs (omega : V) := by rw [h3]; exact hVω hn
    refine ⟨_, hr, hd, h4, (hM.mem_iff_mem hc hs cVar_mem hr hx (hnumv hr hd h4)).2 ?_⟩
    rwa [h3]
  case indisc => exact fun q hq q' hq' hs d hd => h.indisc hB hq hq' hs hd
  case rem =>
    intro s hs s' hs' hS r hr r' hr' hd hd' h1 h1' h2 c hc h3 h4 h5
    obtain ⟨x, hx⟩ := (hM.gd_iff hc hs).1 h3
    obtain ⟨y, hy⟩ := (hM.gd_iff hc hs').1 h4
    refine (hM.eqv_iff_eq hc hs hc hs' hx hy).2 (h.remarkable hB hs hs' hS (hnum hr hd h1)
      (hnum hr' hd' h1') (fun i hi h6 => ?_) hc hx hy
        ((hM.mem_iff_mem hc hs cVar_mem hr hx (hnumv hr hd h1)).1 h5))
    have h7 : app s' i ∈ Vs (omega : V) := by
      obtain ⟨K, -, h8, -, h9, -⟩ := hS
      exact (h9 i (h8 ▸ hi)).1.1 (hVω h6)
    have h8 := h2 _ (hVω (mem_FinSeq_dom hs).1) rfl i hi (hVω h6)
    rwa [and_iff_right (hVω h6), and_iff_right h7, and_iff_right h1, and_iff_right h1'] at h8

end IsFrame

/-- **The theory `A^#` satisfies the conditions.** -/
theorem IsSharp.isThy (hB : IsSharp A B) : IsThy (FinSeq (A ∪ omega)) B := by
  obtain ⟨β, I, h, hI⟩ := hB.2.2 omega isOrd_omega
  obtain ⟨φ, hφ⟩ := h.exists_isFrame (fun a ha => isOrd_of_mem_omega ha)
    (hI.trans (ot_of_isOrd isOrd_omega).symm)
  exact hφ.isThy hB

/-- **The relation `∈` between the terms of `Γ(A^#, α)` is well-founded**, because it is the
relation `∈` between their values. -/
theorem IsSharp.exists_minimal_term (hB : IsSharp A B) (hα : IsOrd α) {T : V}
    (hT : T ⊆ sharpTerms A α) (hne : ∃ t, t ∈ T) :
    ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ TermMem A B α t' t := by
  obtain ⟨β, I, h, hI⟩ := hB.2.2 α hα
  obtain ⟨φ, hφ⟩ := h.exists_isFrame (fun a ha => hα.mem ha) (hI.trans (ot_of_isOrd hα).symm)
  have hAα : ∀ a, a ∈ A → a ∉ α := fun a ha h' => not_isOrd_of_mem_Rl (hB.1.1 a ha) (hα.mem h')
  -- the values of the terms in `T`
  obtain ⟨S, hS⟩ : ∃ S, ∀ x, x ∈ S ↔ x ∈ Lv A β ∧ ∃ t, t ∈ T ∧
      DefBy (Lv A β) (pfst t) (assign (frameVal A α φ) (psnd t)) x :=
    ⟨sep (Lv A β) fun x => ∃ t, t ∈ T ∧
      DefBy (Lv A β) (pfst t) (assign (frameVal A α φ) (psnd t)) x, fun x => mem_sep (by prove_def)⟩
  have key : ∀ t t', t ∈ T → t' ∈ T → TermMem A B α t' t → ∃ x y, x ∈ y ∧ x ∈ S ∧
      DefBy (Lv A β) (pfst t) (assign (frameVal A α φ) (psnd t)) y := fun t t' ht ht' h1 => by
    obtain ⟨c, s, hc, hs, rfl⟩ := mem_prod.1 (hT t ht)
    obtain ⟨c', s', hc', hs', rfl⟩ := mem_prod.1 (hT t' ht')
    obtain ⟨x, y, hxy, hx, hy⟩ := (hφ.termMem_iff hAα hB.1.notMem_omega (fun a ha => hα.mem ha)
      hc' hs' hc hs).1 h1
    rw [pfst_opair, psnd_opair]
    exact ⟨x, y, hxy, (hS x).2 ⟨hx.1, _, ht', by rwa [pfst_opair, psnd_opair]⟩, hy⟩
  by_cases h1 : S = ∅
  · obtain ⟨t, ht⟩ := hne
    refine ⟨t, ht, fun t' ht' h2 => ?_⟩
    obtain ⟨x, -, -, hx, -⟩ := key t t' ht ht' h2
    exact notMem_empty x (h1 ▸ hx)
  · obtain ⟨x, hx, h2⟩ := exists_disjoint h1
    obtain ⟨-, t, ht, h3⟩ := (hS x).1 hx
    refine ⟨t, ht, fun t' ht' h4 => ?_⟩
    obtain ⟨z, y, hzy, hz, hy⟩ := key t t' ht ht' h4
    exact h2 z (hy.unique h3 ▸ hzy) hz

/-- **The sharp is given by the conditions and wellfoundedness.** -/
theorem isSharp_iff_isThy (hDC : DC V) (hA : IsRealsOf A) (hB : B ⊆ sentences A) :
    IsSharp A B ↔ IsThy (FinSeq (A ∪ omega)) B ∧ WfTerms A B := by
  refine ⟨fun h1 => ⟨h1.isThy, fun α hα _ T hT hne => h1.exists_minimal_term hα hT
    (nonempty_iff.1 hne)⟩, fun ⟨h1, h2⟩ => isSharp_of_isThy hDC hA hB h1
      fun α hα hc T hT hne => ?_⟩
  obtain ⟨t, ht, h3⟩ := h2 α hα hc T hT (nonempty_iff.2 hne)
  exact ⟨t, ht, fun t' ht' h4 => h3 t' ht' (h4.termMem (hT t' ht') (hT t ht))⟩

/-- **The two relations between terms.** For a theory with the conditions of the sharp, the relation
`∈` that the sentences in `B` give is well-founded for all countable ordinals `α` if and only if the
relation `TermMem` is, because each of these statements holds if and only if `B = A^#`. -/
theorem IsThy.wf_sntMem_iff (hDC : DC V) (hA : IsRealsOf A) (hB : B ⊆ sentences A)
    (h : IsThy (FinSeq (A ∪ omega)) B) :
    (∀ α, IsOrd α → α ≼ᶜ omega → ∀ T, T ⊆ sharpTerms A α → (∃ t, t ∈ T) →
        ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ SntMem A B α t' t) ↔
      ∀ α, IsOrd α → α ≼ᶜ omega → ∀ T, T ⊆ sharpTerms A α → (∃ t, t ∈ T) →
        ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ TermMem A B α t' t := by
  refine ⟨fun h1 α hα _ T hT hne =>
    (isSharp_of_isThy hDC hA hB h h1).exists_minimal_term hα hT hne, fun h1 α hα hc T hT hne => ?_⟩
  obtain ⟨t, ht, h2⟩ := h1 α hα hc T hT hne
  exact ⟨t, ht, fun t' ht' h3 => h2 t' ht' (h3.termMem (hT t' ht') (hT t ht))⟩

end Larson2012
