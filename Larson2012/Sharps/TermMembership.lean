module

public import Larson2012.Sharps.TermRelations
public import Larson2012.Sharps.Defs

/-!
# The terms of the models `Γ(B, α)` (Section 7)

* `Says A B α d q`: the structure `Γ(B, α)` satisfies the formula with the code `d` at the finite
  sequence `q` of elements of `A` and ordinals below `α`.
* `sharpTerms A α`: the set of the terms of `Γ(B, α)`.
* `TermMem A B α t t'`: the relation `∈` of `Γ(B, α)` between terms.
* `WfTerms A B`: this relation is well-founded for all countable ordinals `α`.
* `exists_ext`: finitely many terms are represented by hereditarily finite functions and one finite
  sequence of constants.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B C C' F F' M S X c c' d e f i k q q' r s s' t t' w x y α σ : V}

/-- The structure `Γ(B, α)` satisfies the formula with the code `d` at the finite sequence `q` of
elements of `A` and ordinals below `α`: the theory `B` contains the sentence that arises from `d`
and `q` if the ordinals in `q` are replaced, in increasing order, by constants `i_n`. -/
def Says (A B α d q : V) : Prop := ∃ N e p, N ∈ (omega : V) ∧ IsIncr e N α ∧
  p ∈ FinSeq (A ∪ N) ∧ interp e p = q ∧ opair d p ∈ B

@[defn] protected theorem DP.says {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => Says (f c) (g c) (h c) (k c) (l c) := by
  unfold Says; prove_def

/-- The terms of `Γ(B, α)`: the pair `(c, s)` of the code `c` of a formula and a finite sequence `s`
of elements of `A` and ordinals below `α` stands for the element that `c` defines from `s`. -/
noncomputable def sharpTerms (A α : V) : V := prod (Vs omega) (FinSeq (A ∪ α))

/-- The relation `∈` of `Γ(B, α)`, for the terms `t = (c, s)` and `t' = (c', s')`. The theory `B`
says that `t ∈ t'`: some sentence `d(q)` of `B` expresses that the element that `c` defines from `s`
is an element of the element that `c'` defines from `s'`. The two statements are compared in the
structures `(M, ∈)`: they are equivalent for every set `M` and every assignment `σ` of elements of
`M` to the constants. -/
def TermMem (A B α t t' : V) : Prop := ∃ d q, d ∈ Vs (omega : V) ∧ q ∈ FinSeq (A ∪ α) ∧
  Says A B α d q ∧ ∀ M σ, IsFunc σ (A ∪ α) M → (assign σ q ∈ Sat M d ↔ ∃ x y, x ∈ y ∧
    DefBy M (pfst t) (assign σ (psnd t)) x ∧ DefBy M (pfst t') (assign σ (psnd t')) y)

/-- The relation `∈` between the terms of `Γ(B, α)` is well-founded for all countable ordinals `α`:
every nonempty set of terms has a minimal element. -/
def WfTerms (A B : V) : Prop := ∀ α, IsOrd α → α ≼ᶜ omega → ∀ T, T ⊆ sharpTerms A α → T ≠ ∅ →
  ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ TermMem A B α t' t

/-! ### Finitely many terms -/

/-- A finite sequence with the domain `∅` is empty. -/
theorem eq_empty_of_dom (hs : s ∈ FinSeq X) (h : dom s = ∅) : s = ∅ :=
  eq_empty_iff.2 fun z hz => by
    obtain ⟨-, hf⟩ := mem_FinSeq_dom hs
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 z hz)
    exact notMem_empty a (h ▸ ha)

theorem finSeq_ext (hs : s ∈ FinSeq X) (hs' : s' ∈ FinSeq X) (h : dom s = dom s')
    (h1 : ∀ i, i ∈ dom s → app s i = app s' i) : s = s' := by
  have h2 := (mem_FinSeq_dom hs').2.isFn
  rw [← h] at h2
  exact (mem_FinSeq_dom hs).2.isFn.ext h2 h1

/-- The term with the number `i` is `(C(i), q ∘ F(i))`. -/
theorem isTm_iff (hs : s ∈ FinSeq X) (hq : q ∈ FinSeq X) (hF : IsTup C F (dom q)) (hi : i ∈ dom C) :
    IsTm C F q i c s ↔ c = app C i ∧ s = assign q (app F i) := by
  obtain ⟨-, -, -, -, -, h1⟩ := hF
  obtain ⟨h2, h3⟩ := h1 i hi
  have h4 : assign q (app F i) ∈ FinSeq X := mem_FinSeq_of_isFunc h2
    ((isFn_assign q _).isFunc fun j hj => by
      rw [app_assign hj]; exact (mem_FinSeq_dom hq).2.app_mem (h3.app_mem hj))
  constructor
  · rintro ⟨rfl, h5, h6⟩
    exact ⟨rfl, finSeq_ext hs h4 (by rw [h5, dom_assign]) fun j hj => by
      rw [h5] at hj; rw [← h6 j hj, app_assign hj]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, dom_assign _ _, fun j hj => (app_assign hj).symm⟩

theorem IsTm.unique (h : IsTm C F q i c s) (h' : IsTm C F q i c' s') (hs : s ∈ FinSeq X)
    (hs' : s' ∈ FinSeq X) : c = c' ∧ s = s' :=
  ⟨h.1.symm.trans h'.1, finSeq_ext hs hs' (h.2.1.trans h'.2.1.symm) fun j hj =>
    (h.2.2 j (h.2.1 ▸ hj)).symm.trans (h'.2.2 j (h.2.1 ▸ hj))⟩

/-- Two finite sequences are parts of one. -/
theorem exists_common_seq (hq : q ∈ FinSeq X) (hs : s ∈ FinSeq X) :
    ∃ q' f, q' ∈ FinSeq X ∧ (∀ i, i ∈ dom q → i ∈ dom q' ∧ app q' i = app q i) ∧
      IsFunc f (dom s) (dom q') ∧ ∀ i, i ∈ dom s → app q' (app f i) = app s i := by
  refine FinSeq_induction_mem (Q := fun s => ∃ q' f, q' ∈ FinSeq X ∧
    (∀ i, i ∈ dom q → i ∈ dom q' ∧ app q' i = app q i) ∧ IsFunc f (dom s) (dom q') ∧
      ∀ i, i ∈ dom s → app q' (app f i) = app s i) ⟨q, ∅, hq, fun i hi => ⟨hi, rfl⟩, ?_, ?_⟩
        (fun s x hs hx ⟨q', f, hq', h1, h2, h3⟩ => ?_) hs
  · rw [dom_empty_eq]
    exact ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  · exact fun i hi => (notMem_empty i (dom_empty_eq (V := V) ▸ hi)).elim
  · have hd := dom_snoc hq' hx
    have h4 : IsFunc f (dom s) (succ (dom q')) := h2.isFn.isFunc fun i hi =>
      mem_succ.2 (.inl (h2.app_mem hi))
    have h5 : dom q' ∈ succ (dom q') := mem_succ.2 (.inr rfl)
    refine ⟨snoc q' x, snoc f (dom q'), snoc_mem_FinSeq hq' hx, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · obtain ⟨h6, h7⟩ := h1 i hi
      exact ⟨hd ▸ mem_succ.2 (.inl h6), (app_snoc hq' hx h6).trans h7⟩
    · rw [dom_snoc hs hx, hd]; exact isFunc_snoc h4 h5
    · rw [dom_snoc hs hx] at hi
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h4 h5 hi, app_snoc hq' hx (h2.app_mem hi), h3 i hi, app_snoc hs hx hi]
      · rw [app_snoc_last h4 h5, app_snoc_dom hq' hx, app_snoc_dom hs hx]

/-- One more term is added to finitely many terms. -/
theorem exists_ext (hC : C ∈ Vs (omega : V)) (hF : F ∈ Vs (omega : V)) (hq : q ∈ FinSeq X)
    (h : IsTup C F (dom q)) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) :
    ∃ C' F' q', C' ∈ Vs (omega : V) ∧ F' ∈ Vs (omega : V) ∧ q' ∈ FinSeq X ∧
      Ext C F q c s C' F' q' ∧ IsTup C' F' (dom q') := by
  obtain ⟨q', f, hq', h1, h2, h3⟩ := exists_common_seq hq hs
  obtain ⟨hm, Y, hY, h4, h5, h6⟩ := h
  have hfH : f ∈ Vs (omega : V) := h2.mem_Vs_omega (mem_FinSeq_dom hs).1 fun z hz =>
    omega_subset_Vs_omega _ (mem_omega_subset (mem_FinSeq_dom hq').1 _ hz)
  have hdH := omega_subset_Vs_omega _ hm
  have hsn : ∀ {g z : V}, g ∈ Vs (omega : V) → dom g = dom C → z ∈ Vs (omega : V) →
      snoc g z ∈ Vs (omega : V) := fun hg hd hz => union_mem_Vs isLim_omega hg
    (singleton_mem_Vs_omega (opair_mem_Vs_omega (hd ▸ hdH) hz))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (Y ∪ upair c c) ∪ upair f f := ⟨_, rfl⟩
  have hZH : Z ∈ Vs (omega : V) := hZ ▸ union_mem_Vs isLim_omega (union_mem_Vs isLim_omega hY
    (singleton_mem_Vs_omega hc)) (singleton_mem_Vs_omega hfH)
  have hYZ : ∀ z, z ∈ Y → z ∈ Z := fun z hz => hZ ▸ mem_union.2 (.inl (mem_union.2 (.inl hz)))
  have hcZ : c ∈ Z := hZ ▸ mem_union.2 (.inl (mem_union.2 (.inr (by simp))))
  have hfZ : f ∈ Z := hZ ▸ mem_union.2 (.inr (by simp))
  have k4 : IsFunc C (dom C) Z := h4.isFn.isFunc fun i hi => hYZ _ (h4.app_mem hi)
  have k5 : IsFunc F (dom C) Z := h5.isFn.isFunc fun i hi => hYZ _ (h5.app_mem hi)
  have l4 := isFunc_snoc k4 hcZ
  have l5 := isFunc_snoc k5 hfZ
  have h7 : ∀ i, i ∈ dom C → app (snoc C c) i = app C i ∧ app (snoc F f) i = app F i := fun i hi =>
    ⟨app_snoc_of_mem k4 hcZ hi, app_snoc_of_mem k5 hfZ hi⟩
  have h8 : app (snoc C c) (dom C) = c ∧ app (snoc F f) (dom C) = f :=
    ⟨app_snoc_last k4 hcZ, app_snoc_last k5 hfZ⟩
  refine ⟨snoc C c, snoc F f, q', hsn hC rfl hc, hsn hF h5.dom_eq hfH, hq', ⟨l4.dom_eq,
    fun i hi => ?_, h8.1, ?_, ?_⟩, ?_⟩
  · rw [(h7 i hi).1, (h7 i hi).2]
    exact ⟨rfl, rfl, fun j hj => (h1 _ ((h6 i hi).2.app_mem hj)).2⟩
  · rw [h8.2, h2.dom_eq]
  · rw [h8.2, h2.dom_eq]; exact h3
  · refine ⟨l4.dom_eq ▸ succ_mem_omega hm, Z, hZH, l4.dom_eq ▸ l4, l4.dom_eq ▸ l5, fun i hi => ?_⟩
    rw [l4.dom_eq] at hi
    rcases mem_succ.1 hi with hi | rfl
    · rw [(h7 i hi).2]
      exact ⟨(h6 i hi).1, (h6 i hi).2.isFn.isFunc fun j hj => (h1 _ ((h6 i hi).2.app_mem hj)).1⟩
    · rw [h8.2, h2.dom_eq]; exact ⟨(mem_FinSeq_dom hs).1, h2⟩

end Larson2012
