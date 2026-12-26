module

public import SetModel.SetTheory.FinSeqOrder
public import SetModel.SetTheory.SmallSets
public import SetModel.Determinacy.SequenceRecursion

/-!
# Sets closed under a function on finite sequences

For `f : X^{<ω} → X`, a subset `A` of `X` is closed under `f` when `f(s) ∈ A` for every finite
sequence `s` of elements of `A`. Every subset of `X` is contained in a closed one of the same size,
if it is infinite, and closure under countably many functions is closure under one
(`exists_closedSeq_all`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The set `A` is closed under the function `f` on finite sequences. -/
def ClosedSeq (f A : V) : Prop := ∀ s, s ∈ FinSeq A → app f s ∈ A

@[defn] protected theorem DP.closedSeq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => ClosedSeq (f c) (g c) := by unfold ClosedSeq; prove_def

/-- A finite sequence of elements of the union of an increasing sequence of sets is a finite
sequence of elements of one of them. -/
theorem exists_stage_of_FinSeq {C : V → V} (hC : DT fun c : Fin 1 → V => C (c 0))
    (hm : ∀ i j, j ∈ (omega : V) → i ∈ j → C i ⊆ C j) {s : V} (hs : s ∈ FinSeq (bigU omega C)) :
    ∃ i, i ∈ (omega : V) ∧ s ∈ FinSeq (C i) := by
  have hC' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf =>
    hC.subst (t := fun _ => _) fun _ => hf
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have key : ∀ m, m ∈ (omega : V) → m ⊆ k →
      ∃ i, i ∈ (omega : V) ∧ ∀ l, l ∈ m → app s l ∈ C i := fun m hm' => by
    refine omega_induction (P := fun m => m ⊆ k → ∃ i, i ∈ (omega : V) ∧ ∀ l, l ∈ m → app s l ∈ C i)
      (by prove_def) (fun _ => ⟨∅, empty_mem_omega, fun l hl => (notMem_empty l hl).elim⟩)
      (fun m _ ih h => ?_) hm'
    obtain ⟨i, hi, h1⟩ := ih fun l hl => h l (mem_succ.2 (.inl hl))
    obtain ⟨j, hj, h2⟩ := (mem_bigU hC).1 (hs.app_mem (h m (mem_succ.2 (.inr rfl))))
    have h4 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → C i ⊆ C j := fun hi hj h => by
      rcases ((isOrd_omega.mem hi).subset_iff (isOrd_omega.mem hj)).1 h with h | rfl
      · exact hm _ _ hj h
      · exact Subset.refl _
    rcases (isOrd_omega.mem hi).mem_or_subset (isOrd_omega.mem hj) with h3 | h3
    · refine ⟨j, hj, fun l hl => ?_⟩
      rcases mem_succ.1 hl with hl | rfl
      · exact hm i j hj h3 _ (h1 l hl)
      · exact h2
    · refine ⟨i, hi, fun l hl => ?_⟩
      rcases mem_succ.1 hl with hl | rfl
      · exact h1 l hl
      · exact h4 hj hi h3 _ h2
  obtain ⟨i, hi, h1⟩ := key k hk (Subset.refl k)
  exact ⟨i, hi, mem_FinSeq.2 ⟨k, hk, hs.isFn.isFunc h1⟩⟩

theorem FinSeq_subset {M N : V} (h : M ⊆ N) : FinSeq M ⊆ FinSeq N := fun s hs => by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨k, hk, hs.isFn.isFunc fun i hi => h _ (hs.app_mem hi)⟩

/-- A set that injects into an infinite ordinal has no more finite sequences than this ordinal. -/
theorem FinSeq_leC_of_leC_ord {Y γ : V} (h : Y ≼ᶜ γ) (hγ : IsOrd γ) (hω : omega ⊆ γ) :
    FinSeq Y ≼ᶜ γ := by
  obtain ⟨j, hj, hinj⟩ := h
  have hF : ∀ {s i}, i ∈ dom s → app (lam (dom s) fun i => app j (app s i)) i = app j (app s i) :=
    fun hi => app_lam hi
  have hd : ∀ {s : V}, s ∈ FinSeq Y → dom s ∈ (omega : V) ∧ IsFunc s (dom s) Y := fun hs => by
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    rw [hs.dom_eq]; exact ⟨hk, hs⟩
  refine (leC_of (y := FinSeq γ) (F := fun s => lam (dom s) fun i => app j (app s i))
    (fun s hs => ?_) fun s t hs ht he => ?_).trans (FinSeq_leC_ord hγ hω)
  · obtain ⟨h1, h2⟩ := hd hs
    exact mem_FinSeq.2 ⟨_, h1,
      (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hj.app_mem (h2.app_mem hi)⟩
  · have h1 := (hd hs).2
    have h2 := (hd ht).2
    have h3 : dom s = dom t := by
      have h4 := congrArg dom he
      rwa [(isFn_lam _).dom_eq, (isFn_lam _).dom_eq] at h4
    rw [← h3] at h2
    refine h1.ext h2 fun i hi => hinj _ _ (h1.app_mem hi) (h2.app_mem hi) ?_
    rw [← hF hi, he, hF (h3 ▸ hi)]

end ZF

section ZFC

variable [IsZFC V]

/-- A union of at most `|κ|` sets of size at most `|κ|` has size at most `|κ|`, for an infinite
ordinal `κ`. -/
theorem bigU_leC_ord {κ a : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (ha : a ≼ᶜ κ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ x, x ∈ a → F x ≼ᶜ κ) : bigU a F ≼ᶜ κ :=
  (bigU_leC hF h).trans ((prod_leC ha (.refl κ)).trans (square_leC_ord hκ hω))

theorem union_leC_ord {κ a b : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (ha : a ≼ᶜ κ) (hb : b ≼ᶜ κ) :
    a ∪ b ≼ᶜ κ := by
  have h : bigU (upair a b) (fun x => x) ≼ᶜ κ := by
    refine bigU_leC_ord hκ hω ?_ (by prove_def) fun x hx => ?_
    · refine (leC_of_surj (x := succ (succ ∅)) (F := fun i => sep (a ∪ b) fun z =>
        (i = ∅ ∧ z ∈ a) ∨ (i ≠ ∅ ∧ z ∈ b)) fun x hx => ?_).trans (leC_of_subset fun z hz =>
          hω z (isOrd_omega.1 _ (succ_mem_omega (succ_mem_omega empty_mem_omega)) z hz))
      rcases mem_upair.1 hx with rfl | rfl
      · refine ⟨∅, by simp, ext fun z => ?_⟩
        rw [mem_sep]; simp +contextual
      · refine ⟨succ ∅, by simp, ext fun z => ?_⟩
        rw [mem_sep]; simp +contextual [succ_ne_empty]
    · rcases mem_upair.1 hx with rfl | rfl <;> assumption
  refine (leC_of_subset fun z hz => ?_).trans h
  rw [mem_bigU]
  rcases mem_union.1 hz with hz | hz
  · exact ⟨a, by simp, hz⟩
  · exact ⟨b, by simp, hz⟩

/-- **The closure of a set under a function on finite sequences.** A subset `A` of `X` that injects
into an infinite ordinal `κ` is contained in a closed subset of `X` that injects into `κ`. -/
theorem exists_closedSeq {f X A κ : V} (hf : IsFunc f (FinSeq X) X) (hA : A ⊆ X) (hκ : IsOrd κ)
    (hω : omega ⊆ κ) (h : A ≼ᶜ κ) : ∃ B, A ⊆ B ∧ B ⊆ X ∧ ClosedSeq f B ∧ B ≼ᶜ κ := by
  let C : V → V := natRec A fun _ C => C ∪ repl (FinSeq C) (app f)
  have hC : DT fun c : Fin 1 → V => C (c 0) := by
    change DT fun c : Fin 1 → V => natRec A (fun _ C => C ∪ repl (FinSeq C) (app f)) (c 0)
    prove_def
  have hC' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf =>
    hC.subst (t := fun _ => _) fun _ => hf
  have h0 : C ∅ = A := natRec_empty (by prove_def)
  have hs : ∀ {k}, k ∈ (omega : V) → C (succ k) = C k ∪ repl (FinSeq (C k)) (app f) :=
    fun hk => natRec_succ (by prove_def) hk
  have hX : ∀ k, k ∈ (omega : V) → C k ⊆ X := fun k hk => by
    refine omega_induction (P := fun k => C k ⊆ X) (by prove_def) (h0 ▸ hA) (fun k hk ih => ?_) hk
    rw [hs hk]
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · exact ih z hz
    · obtain ⟨s, hs', rfl⟩ := (mem_repl (by prove_def)).1 hz
      exact hf.app_mem (FinSeq_subset ih s hs')
  have hsz : ∀ k, k ∈ (omega : V) → C k ≼ᶜ κ := fun k hk => by
    refine omega_induction (P := fun k => C k ≼ᶜ κ) (by prove_def) (h0 ▸ h) (fun k hk ih => ?_) hk
    rw [hs hk]
    exact union_leC_ord hκ hω ih ((repl_leC _).trans (FinSeq_leC_of_leC_ord ih hκ hω))
  have hm : ∀ i j, j ∈ (omega : V) → i ∈ j → C i ⊆ C j := fun i j hj => by
    refine omega_induction (P := fun j => i ∈ j → C i ⊆ C j) (by prove_def)
      (fun h => (notMem_empty i h).elim) (fun j hj ih h => ?_) hj
    have h1 : C j ⊆ C (succ j) := by rw [hs hj]; exact fun z hz => mem_union.2 (.inl hz)
    rcases mem_succ.1 h with h | rfl
    · exact Subset.trans (ih h) h1
    · exact h1
  refine ⟨bigU omega C, fun z hz => (mem_bigU hC).2 ⟨∅, empty_mem_omega, h0 ▸ hz⟩, fun z hz => ?_,
    fun s hs' => ?_, bigU_leC_ord hκ hω (leC_of_subset hω) hC hsz⟩
  · obtain ⟨k, hk, hz⟩ := (mem_bigU hC).1 hz
    exact hX k hk z hz
  · obtain ⟨i, hi, h1⟩ := exists_stage_of_FinSeq hC hm hs'
    refine (mem_bigU hC).2 ⟨succ i, succ_mem_omega hi, ?_⟩
    rw [hs hi]
    exact mem_union.2 (.inr ((mem_repl (by prove_def)).2 ⟨s, h1, rfl⟩))

end ZFC

end SetModel
