module

public import Larson2012.Basic.SetTheory.SkolemClosure
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import SetModel.SetTheory.LargeCardinals

/-!
# Compositions with finite sequences

The sequence `cmp j s` is the composition of the function `j` with the finite sequence `s`. A finite
sequence of ordinals is the composition of an increasing sequence with a finite sequence of natural
numbers, and two finite sequences of ordinals are such compositions with the same increasing
sequence (`exists_isInc_cmp`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

section Cmp

variable {j s u p A B k m : V}

theorem isFn_cmp (hs : IsFunc s k A) : IsFn (cmp j s) k := by
  rw [cmp, hs.dom_eq]; exact isFn_lam k

theorem app_cmp (hs : IsFunc s k A) {i : V} (hi : i ∈ k) : app (cmp j s) i = app j (app s i) := by
  rw [cmp, hs.dom_eq, app_lam hi]

theorem isFunc_cmp (hs : IsFunc s k A) (hj : ∀ a, a ∈ A → app j a ∈ B) : IsFunc (cmp j s) k B :=
  (isFn_cmp hs).isFunc fun i hi => by rw [app_cmp hs hi]; exact hj _ (hs.app_mem hi)

theorem cmp_cmp (hu : IsFunc u k A) (hp : IsFunc p m k) : cmp j (cmp u p) = cmp (cmp j u) p := by
  have h1 : IsFunc (cmp u p) m A := isFunc_cmp hp fun _ hi => hu.app_mem hi
  refine (isFn_cmp h1).ext (isFn_cmp hp) fun i hi => ?_
  rw [app_cmp h1 hi, app_cmp hp hi, app_cmp hp hi, app_cmp hu (hp.app_mem hi)]

/-- The composition with the identity function. -/
theorem cmp_lam_id (hp : IsFunc p m k) : cmp (lam k fun i => i) p = p :=
  (isFn_cmp hp).ext hp.isFn fun i hi => by rw [app_cmp hp hi, app_lam (hp.app_mem hi)]

theorem isFunc_lam_id (k : V) : IsFunc (lam k fun i => i) k (succ k) :=
  (isFn_lam k).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)

theorem app_cmp_lam_id {i : V} (hi : i ∈ k) : app (cmp s (lam k fun i => i)) i = app s i := by
  rw [app_cmp (isFunc_lam_id k) hi, app_lam hi]

theorem isFunc_cmp_lam_id (hs : IsFunc s (succ k) A) : IsFunc (cmp s (lam k fun i => i)) k A :=
  isFunc_cmp (isFunc_lam_id k) fun _ hi => hs.app_mem hi

theorem cmp_snoc_lam_id {x : V} (hs : IsFunc s k A) (hx : x ∈ A) :
    cmp (snoc s x) (lam k fun i => i) = s :=
  (isFn_cmp (isFunc_lam_id k)).ext hs.isFn fun i hi => by
    rw [app_cmp_lam_id hi, app_snoc_of_mem hs hx hi]

/-- A sequence of length `k + 1` is its restriction to `k`, followed by its last value. -/
theorem eq_union_last (hs : IsFunc s (succ k) A) :
    s = cmp s (lam k fun i => i) ∪ upair (opair k (app s k)) (opair k (app s k)) := ext fun p => by
  rw [mem_union, mem_upair, or_self, hs.isFn.mem_iff, (isFunc_cmp_lam_id hs).isFn.mem_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases mem_succ.1 hi with hi | rfl
    · exact .inl ⟨i, hi, by rw [app_cmp_lam_id hi]⟩
    · exact .inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, mem_succ.2 (.inl hi), by rw [app_cmp_lam_id hi]⟩
    · exact ⟨k, by simp, rfl⟩

theorem cmp_mem_FinSeq (hs : s ∈ FinSeq A) (hj : ∀ a, a ∈ A → app j a ∈ B) :
    cmp j s ∈ FinSeq B := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨k, hk, isFunc_cmp h hj⟩

theorem cmp_mem_Vs {l : V} (hl : IsLim l) (hj : j ∈ Vs l) (hs : s ∈ Vs l) : cmp j s ∈ Vs l := by
  refine isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl hs))
    (power_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl hj)))))
  obtain ⟨i, hi, rfl⟩ := (mem_lam (by prove_def)).1 hz
  obtain ⟨b, hb⟩ := mem_dom.1 hi
  refine opair_mem_prod.2 ⟨mem_sUnion_sUnion_left hb, mem_power.2 fun w hw => ?_⟩
  obtain ⟨y, hy, hw⟩ := mem_app.1 hw
  exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hw⟩

@[defn3] theorem SkF.cmp {l g c : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c) {F G : V → V}
    (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) :
    SkF (Vs l) g c fun x => SetModel.cmp (F x) (G x) := by
  have key : SkF (Vs l) g c fun p => SetModel.cmp (pfst p) (psnd p) := by
    refine SkF.of_graph hB (fun x hx => cmp_mem_Vs hl (hB.pfst_mem hx) (hB.psnd_mem hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ ∃ i, i ∈ Vs l ∧
      ∃ b, b ∈ Vs l ∧ (opair i b ∈ psnd (pfst z) ∧
        w = opair i (SetModel.app (pfst (pfst z)) (SetModel.app (psnd (pfst z)) i))))).congr
      fun z hz => ?_
    have h1 : ∀ w, w ∈ SetModel.cmp (pfst (pfst z)) (psnd (pfst z)) ↔ ∃ i, i ∈ Vs l ∧
        ∃ b, b ∈ Vs l ∧ (opair i b ∈ psnd (pfst z) ∧
          w = opair i (SetModel.app (pfst (pfst z)) (SetModel.app (psnd (pfst z)) i))) :=
        fun w => by
      have h2 := sUnion_mem_Vs hl (sUnion_mem_Vs hl (hB.psnd_mem (hB.pfst_mem hz)))
      rw [SetModel.cmp, mem_lam]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨b, hb⟩ := mem_dom.1 hi
        exact ⟨i, hB.trans _ h2 i (mem_sUnion_sUnion_left hb), b,
          hB.trans _ h2 b (mem_sUnion_sUnion_right hb), hb, rfl⟩
      · rintro ⟨i, -, b, -, hb, rfl⟩
        exact ⟨i, mem_dom.2 ⟨b, hb⟩, rfl⟩
    refine ⟨fun h w _ => by rw [h, h1], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, h1]
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' =>
        hw (hB.trans _ (cmp_mem_Vs hl (hB.pfst_mem (hB.pfst_mem hz))
          (hB.psnd_mem (hB.pfst_mem hz))) w h')
  simpa using key.comp hB (hF.pair hG)

end Cmp

/-! ### Increasing sequences -/

/-- `u` is an increasing sequence of length `k` of elements of `κ`. -/
def IsInc (u k κ : V) : Prop := IsFunc u k κ ∧ ∀ j, j ∈ k → ∀ i, i ∈ j → app u i ∈ app u j

@[defn] protected theorem DP.isInc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsInc (f c) (g c) (h c) := by unfold IsInc; prove_def

/-- The inclusion of a natural number is increasing. -/
theorem isInc_lam_id {k κ : V} (hk : IsOrd k) (h : k ⊆ κ) : IsInc (lam k fun i => i) k κ :=
  ⟨(isFn_lam k).isFunc fun i hi => by rw [app_lam hi]; exact h i hi, fun j hj i hi => by
    rw [app_lam hj, app_lam (hk.trans hi hj)]; exact hi⟩

/-- The restriction of an increasing sequence of length `k + 1` takes values below its last value. -/
theorem IsInc.isFunc_restrict {u k κ : V} (h : IsInc u (succ k) κ) :
    IsFunc (cmp u (lam k fun i => i)) k (app u k) :=
  (isFn_cmp (isFunc_lam_id k)).isFunc fun i hi => by
    rw [app_cmp_lam_id hi]; exact h.2 k (by simp) i hi

theorem IsInc.restrict {u k κ : V} (h : IsInc u (succ k) κ) (hk : IsOrd k) :
    IsInc (cmp u (lam k fun i => i)) k κ :=
  ⟨isFunc_cmp_lam_id h.1, fun j hj i hi => by
    rw [app_cmp_lam_id hj, app_cmp_lam_id (hk.trans hi hj)]
    exact h.2 j (mem_succ.2 (.inl hj)) i hi⟩

/-- Two finite sequences of ordinals are compositions of an increasing sequence with finite
sequences of natural numbers. -/
theorem exists_isInc_cmp {κ s t : V} (hκ : IsOrd κ) (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) :
    ∃ k, k ∈ (omega : V) ∧ ∃ u, IsInc u k κ ∧ ∃ p, p ∈ FinSeq k ∧ ∃ q, q ∈ FinSeq k ∧
      s = cmp u p ∧ t = cmp u q := by
  obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
  obtain ⟨m', hm', ht⟩ := mem_FinSeq.1 ht
  let a : V := ran s ∪ ran t
  have haf : a ∈ fins κ := union_mem_fins (ran_mem_fins hm hs) (ran_mem_fins hm' ht)
  have haκ : a ⊆ κ := (mem_fins.1 haf).1
  have hao : ∀ z, z ∈ a → IsOrd z := fun z hz => hκ.mem (haκ z hz)
  have hk : ot a ∈ omega := (isCard_omega.mem_iff (isOrd_ot hao)).2 fun h =>
    not_omega_leC_of_mem_fins haf (h.trans (ot_leC hao))
  let U : V → V := fun i => lst fun b => b ∈ a ∧ col a b = i
  have hU : ∀ b, b ∈ a → app (lam (ot a) U) (col a b) = b := fun b hb => by
    rw [app_lam (col_mem_ot hb)]
    have h1 := lst_spec (hao b hb) (P := fun b' => b' ∈ a ∧ col a b' = col a b) ⟨hb, rfl⟩
    exact col_inj_ot hao h1.2.1.1 hb h1.2.1.2
  have hu : IsInc (lam (ot a) U) (ot a) κ := by
    refine ⟨(isFn_lam _).isFunc fun i hi => ?_, fun j hj i hi => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_ot.1 hi
      rw [hU b hb]; exact haκ b hb
    · obtain ⟨b, hb, rfl⟩ := mem_ot.1 hj
      obtain ⟨c, hc, rfl⟩ := mem_ot.1 ((isOrd_ot hao).trans hi hj)
      rw [hU b hb, hU c hc]
      exact (col_mem_col_iff_ot hao hc).1 hi
  have key : ∀ m s, m ∈ omega → IsFunc s m κ → ran s ⊆ a →
      ∃ p, p ∈ FinSeq (ot a) ∧ s = cmp (lam (ot a) U) p := fun m s hm hs h => by
    have h1 : ∀ i, i ∈ m → app s i ∈ a := fun i hi => h _ (mem_ran.2 ⟨i, hs.opair_app_mem hi⟩)
    have h2 : IsFunc (lam m fun i => col a (app s i)) m (ot a) :=
      (isFn_lam m).isFunc fun i hi => by rw [app_lam hi]; exact col_mem_ot (h1 i hi)
    refine ⟨_, mem_FinSeq.2 ⟨m, hm, h2⟩, hs.isFn.ext (isFn_cmp h2) fun i hi => ?_⟩
    rw [app_cmp h2 hi, app_lam hi, hU _ (h1 i hi)]
  obtain ⟨p, hp, h1⟩ := key m s hm hs fun z hz => mem_union.2 (.inl hz)
  obtain ⟨q, hq, h2⟩ := key m' t hm' ht fun z hz => mem_union.2 (.inr hz)
  exact ⟨_, hk, _, hu, p, hp, q, hq, h1, h2⟩

end SetModel
