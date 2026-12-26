module

public import Larson2012.Basic.SetTheory.SeqClosure

/-!
# The least closed set

For `f : Y^{<ω} → Y` and `S ⊆ Y`, `seqHull f Y S` is the least subset of `Y` that contains `S` and
is closed under `f`. Each of its elements belongs to the hull of the range of a finite sequence of
elements of `S` (`exists_mem_seqHull_ran`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {f Y S T A : V}

/-- The least subset of `Y` that contains `S` and is closed under `f`. -/
noncomputable def seqHull (f Y S : V) : V :=
  sep Y fun z => ∀ B, S ⊆ B → B ⊆ Y → ClosedSeq f B → z ∈ B

@[defn] protected theorem DT.seqHull {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => seqHull (f c) (g c) (h c) := by unfold SetModel.seqHull; prove_def

theorem mem_seqHull {z : V} :
    z ∈ seqHull f Y S ↔ z ∈ Y ∧ ∀ B, S ⊆ B → B ⊆ Y → ClosedSeq f B → z ∈ B := by
  rw [seqHull, mem_sep]

theorem seqHull_subset : seqHull f Y S ⊆ Y := fun _ hz => (mem_seqHull.1 hz).1

theorem seqHull_subset_of {B : V} (h1 : S ⊆ B) (h2 : B ⊆ Y) (h3 : ClosedSeq f B) :
    seqHull f Y S ⊆ B := fun _ hz => (mem_seqHull.1 hz).2 B h1 h2 h3

theorem subset_seqHull (hS : S ⊆ Y) : S ⊆ seqHull f Y S := fun z hz =>
  mem_seqHull.2 ⟨hS z hz, fun _ h _ _ => h z hz⟩

theorem closedSeq_seqHull (hf : IsFunc f (FinSeq Y) Y) : ClosedSeq f (seqHull f Y S) :=
  fun s hs => mem_seqHull.2 ⟨hf.app_mem (FinSeq_subset seqHull_subset s hs),
    fun _ h1 h2 h3 => h3 s (FinSeq_subset (seqHull_subset_of h1 h2 h3) s hs)⟩

theorem seqHull_mono (hf : IsFunc f (FinSeq Y) Y) (h : S ⊆ T) (hT : T ⊆ Y) :
    seqHull f Y S ⊆ seqHull f Y T :=
  seqHull_subset_of (Subset.trans h (subset_seqHull hT)) seqHull_subset (closedSeq_seqHull hf)

theorem ran_subset_of_mem_FinSeq {s : V} (hs : s ∈ FinSeq A) : ran s ⊆ A := fun y hy => by
  obtain ⟨k, -, hs⟩ := mem_FinSeq.1 hs
  obtain ⟨i, hi⟩ := mem_ran.1 hy
  exact (opair_mem_prod.1 (hs.1 _ hi)).2

theorem ran_snoc_of_mem_FinSeq (x : V) {s : V} (hs : s ∈ FinSeq A) :
    ran s ⊆ ran (snoc s x) ∧ x ∈ ran (snoc s x) := by
  obtain ⟨k, -, hs⟩ := mem_FinSeq.1 hs
  refine ⟨fun y hy => ?_, mem_ran.2 ⟨k, (opair_mem_snoc hs).2 (.inr ⟨rfl, rfl⟩)⟩⟩
  obtain ⟨i, hi⟩ := mem_ran.1 hy
  exact mem_ran.2 ⟨i, (opair_mem_snoc hs).2 (.inl hi)⟩

/-- Two finite sequences have their values among those of one finite sequence. -/
theorem exists_ran_union_subset {s t : V} (hs : s ∈ FinSeq A) (ht : t ∈ FinSeq A) :
    ∃ r, r ∈ FinSeq A ∧ ran s ⊆ ran r ∧ ran t ⊆ ran r := by
  obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
  have key : ∀ m, m ∈ (omega : V) → m ⊆ k →
      ∃ r, r ∈ FinSeq A ∧ ran s ⊆ ran r ∧ ∀ i, i ∈ m → app t i ∈ ran r := fun m hm => by
    refine omega_induction (P := fun m => m ⊆ k →
      ∃ r, r ∈ FinSeq A ∧ ran s ⊆ ran r ∧ ∀ i, i ∈ m → app t i ∈ ran r) (by prove_def)
      (fun _ => ⟨s, hs, Subset.refl _, fun i hi => (notMem_empty i hi).elim⟩)
      (fun m _ ih h => ?_) hm
    obtain ⟨r, hr, h1, h2⟩ := ih fun i hi => h i (mem_succ.2 (.inl hi))
    have h3 := ht.app_mem (h m (mem_succ.2 (.inr rfl)))
    obtain ⟨h4, h5⟩ := ran_snoc_of_mem_FinSeq (app t m) hr
    refine ⟨_, snoc_mem_FinSeq hr h3, Subset.trans h1 h4, fun i hi => ?_⟩
    rcases mem_succ.1 hi with hi | rfl
    exacts [h4 _ (h2 i hi), h5]
  obtain ⟨r, hr, h1, h2⟩ := key k hk (Subset.refl k)
  refine ⟨r, hr, h1, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_ran.1 hy
  have hik := (opair_mem_prod.1 (ht.1 _ hi)).1
  exact (ht.opair_mem_iff hik).1 hi ▸ h2 i hik

/-- Every element of the hull of `S` belongs to the hull of finitely many elements of `S`. -/
theorem exists_mem_seqHull_ran (hf : IsFunc f (FinSeq Y) Y) (hS : S ⊆ Y) {z : V}
    (hz : z ∈ seqHull f Y S) : ∃ s, s ∈ FinSeq S ∧ z ∈ seqHull f Y (ran s) := by
  have hmem : ∀ z, z ∈ sep Y (fun z => ∃ s, s ∈ FinSeq S ∧ z ∈ seqHull f Y (ran s)) ↔
      z ∈ Y ∧ ∃ s, s ∈ FinSeq S ∧ z ∈ seqHull f Y (ran s) := fun z => mem_sep
  refine ((hmem z).1 (seqHull_subset_of (fun x hx => ?_) (fun x hx => ((hmem x).1 hx).1)
    (fun t ht => ?_) z hz)).2
  · have h1 := empty_mem_FinSeq S
    exact (hmem x).2 ⟨hS x hx, _, snoc_mem_FinSeq h1 hx, subset_seqHull
      (Subset.trans (ran_subset_of_mem_FinSeq (snoc_mem_FinSeq h1 hx)) hS) _
      (ran_snoc_of_mem_FinSeq x h1).2⟩
  · obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
    have key : ∀ m, m ∈ (omega : V) → m ⊆ k →
        ∃ s, s ∈ FinSeq S ∧ ∀ i, i ∈ m → app t i ∈ seqHull f Y (ran s) := fun m hm => by
      refine omega_induction (P := fun m => m ⊆ k →
        ∃ s, s ∈ FinSeq S ∧ ∀ i, i ∈ m → app t i ∈ seqHull f Y (ran s)) (by prove_def)
        (fun _ => ⟨∅, empty_mem_FinSeq S, fun i hi => (notMem_empty i hi).elim⟩)
        (fun m _ ih h => ?_) hm
      obtain ⟨s, hs, h1⟩ := ih fun i hi => h i (mem_succ.2 (.inl hi))
      obtain ⟨-, s', hs', h2⟩ := (hmem _).1 (ht.app_mem (h m (mem_succ.2 (.inr rfl))))
      obtain ⟨r, hr, h3, h4⟩ := exists_ran_union_subset hs hs'
      have h5 := Subset.trans (ran_subset_of_mem_FinSeq hr) hS
      refine ⟨r, hr, fun i hi => ?_⟩
      rcases mem_succ.1 hi with hi | rfl
      exacts [seqHull_mono hf h3 h5 _ (h1 i hi), seqHull_mono hf h4 h5 _ h2]
    obtain ⟨s, hs, h1⟩ := key k hk (Subset.refl k)
    have h2 := closedSeq_seqHull (S := ran s) hf t (mem_FinSeq.2 ⟨k, hk, ht.isFn.isFunc h1⟩)
    exact (hmem _).2 ⟨seqHull_subset _ h2, s, hs, h2⟩

end ZF

section ZFC

variable [IsZFC V] {f Y S : V}

theorem seqHull_leC (hf : IsFunc f (FinSeq Y) Y) (hS : S ⊆ Y) {κ : V} (hκ : IsOrd κ)
    (hω : omega ⊆ κ) (h : S ≼ᶜ κ) : seqHull f Y S ≼ᶜ κ := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_closedSeq hf hS hκ hω h
  exact (leC_of_subset (seqHull_subset_of h1 h2 h3)).trans h4

end ZFC

end SetModel
