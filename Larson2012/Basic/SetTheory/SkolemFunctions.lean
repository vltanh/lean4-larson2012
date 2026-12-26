module

public import Larson2012.Basic.SetTheory.SeqClosure
public import Larson2012.Basic.SetTheory.Structures
public import SetModel.SetTheory.LeastLevel
public import SetModel.Determinacy.ContinuouslyIllfounded

/-!
# Skolem functions for structures in a countable language

* The clauses of the definition of satisfaction in `(M, R)`: `mem_SatR_eq`, `mem_SatR_rel`,
  `mem_SatR_imp`, `mem_SatR_all`.
* `mem_SatR_iff_of_witness`: the criterion of Tarski and Vaught for these structures.
* `exists_skolem`: for a definable family of sets `S c`, where `c` is the code of a formula, a
  sequence of functions on the finite sequences of elements of `X` that choose, for each `c`, a
  counterexample `x ∈ X` to `snoc s x ∈ S c`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {M N R s : V}

section Clauses

variable (hs : s ∈ FinSeq M)

include hs

theorem mem_SatR_eq {i j : V} : s ∈ SatR M R (opair ∅ (opair i j)) ↔ app s i = app s j := by
  rw [SatR, recT_eq, mem_sep, and_iff_right hs, SatStepR]
  simp only [opair_inj]
  constructor
  · rintro (⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩)
    · exact h
    all_goals exact (succ_ne_empty _ h.symm).elim
  · exact fun h => .inl ⟨i, j, ⟨trivial, rfl, rfl⟩, h⟩

theorem mem_SatR_rel {i v : V} :
    s ∈ SatR M R (opair (succ ∅) (opair i v)) ↔ opair i (cmp s v) ∈ R := by
  rw [SatR, recT_eq, mem_sep, and_iff_right hs, SatStepR]
  simp only [opair_inj]
  constructor
  · rintro (⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩)
    · exact (succ_ne_empty _ h).elim
    · exact h
    all_goals exact (succ_ne_empty _ (succ_inj h).symm).elim
  · exact fun h => .inr (.inl ⟨i, v, ⟨trivial, rfl, rfl⟩, h⟩)

theorem mem_SatR_imp {a b : V} : s ∈ SatR M R (opair (succ (succ ∅)) (opair a b)) ↔
    (s ∈ SatR M R a → s ∈ SatR M R b) := by
  rw [SatR, recT_eq, mem_sep, and_iff_right hs, SatStepR]
  have h1 := app_lam (F := SatR M R) (mem_tc_opair_left (t := succ (succ ∅)) (a := a) (b := b))
  have h2 := app_lam (F := SatR M R) (mem_tc_opair_right (t := succ (succ ∅)) (a := a) (b := b))
  change _ ∨ _ ∨ (∃ a' b',
    _ ∧ (s ∈ app (lam (tc _) (SatR M R)) a' → s ∈ app (lam (tc _) (SatR M R)) b')) ∨ _ ↔ _
  constructor
  · rintro (⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, h'⟩ | ⟨a', h, -⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h).2
      rwa [h1, h2] at h'
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm).elim
  · exact fun h => .inr (.inr (.inl ⟨a, b, rfl, by rwa [h1, h2]⟩))

theorem mem_SatR_all {a : V} :
    s ∈ SatR M R (opair (succ (succ (succ ∅))) a) ↔ ∀ x, x ∈ M → snoc s x ∈ SatR M R a := by
  rw [SatR, recT_eq, mem_sep, and_iff_right hs, SatStepR]
  have h1 := app_lam (F := SatR M R) (mem_tc_opair (t := succ (succ (succ ∅))) (a := a))
  change _ ∨ _ ∨ _ ∨ (∃ a', _ ∧ ∀ x, x ∈ M → snoc s x ∈ app (lam (tc _) (SatR M R)) a') ↔ _
  constructor
  · rintro (⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', h, h'⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1))).elim
    · obtain rfl := (opair_inj.1 h).2
      rwa [h1] at h'
  · exact fun h => .inr (.inr (.inr ⟨a, rfl, by rwa [h1]⟩))

end Clauses

/-- A code that is satisfied by a sequence is the code of a formula that is not false. -/
theorem shape_of_mem_SatR {c : V} (h : s ∈ SatR M R c) :
    (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i v, c = opair (succ ∅) (opair i v)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a := by
  rw [SatR, recT_eq, mem_sep] at h
  rcases h.2 with ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨i, h, -⟩
  · exact .inl ⟨i, j, h⟩
  · exact .inr (.inl ⟨i, j, h⟩)
  · exact .inr (.inr (.inl ⟨i, j, h⟩))
  · exact .inr (.inr (.inr ⟨i, h⟩))

/-- **The criterion of Tarski and Vaught** for the structure `(M, R)`: if `N ⊆ M` contains a
counterexample for each universal formula with parameters in `N` that is false in `(M, R)`, then the
same formulas with parameters in `N` are satisfied in `(N, R)` and in `(M, R)`. -/
theorem mem_SatR_iff_of_witness (hNM : N ⊆ M)
    (h : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N →
      (∃ y, y ∈ M ∧ snoc s y ∉ SatR M R c) → ∃ y, y ∈ N ∧ snoc s y ∉ SatR M R c)
    (c : V) : c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N → (s ∈ SatR N R c ↔ s ∈ SatR M R c) := by
  refine tc_induction (P := fun c =>
    c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N → (s ∈ SatR N R c ↔ s ∈ SatR M R c))
    (fun c ih hc s hs => ?_) c (by prove_def)
  have hs' := FinSeq_subset hNM s hs
  have hV := isTrans_Vs (V := V) isOrd_omega
  have ih' : ∀ a, a ∈ tc c → ∀ s, s ∈ FinSeq N → (s ∈ SatR N R a ↔ s ∈ SatR M R a) := fun a ha =>
    ih a ha (tc_subset hV (hV _ hc) a ha)
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i v, c = opair (succ ∅) (opair i v)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · rw [mem_SatR_eq hs, mem_SatR_eq hs']
    · rw [mem_SatR_rel hs, mem_SatR_rel hs']
    · rw [mem_SatR_imp hs, mem_SatR_imp hs', ih' _ mem_tc_opair_left s hs,
        ih' _ mem_tc_opair_right s hs]
    · rw [mem_SatR_all hs, mem_SatR_all hs']
      constructor
      · intro h1
        by_contra hcon
        push Not at hcon
        obtain ⟨y, hy, h2⟩ := h a (tc_subset hV (hV _ hc) a mem_tc_opair) s hs hcon
        exact h2 ((ih' _ mem_tc_opair _ (snoc_mem_FinSeq hs hy)).1 (h1 y hy))
      · exact fun h1 x hx => (ih' _ mem_tc_opair _ (snoc_mem_FinSeq hs hx)).2 (h1 x (hNM x hx))
  · exact iff_of_false (fun h => hsh (shape_of_mem_SatR h)) fun h => hsh (shape_of_mem_SatR h)

end ZF

section ZFC

variable [IsZFC V] {X : V}

/-- **Skolem functions.** For a definable family of sets `S c`, the function `F k` chooses, for the
code `c` with the number `k` and a finite sequence `s`, an `x ∈ X` with `snoc s x ∉ S c`, if there
is one. -/
theorem exists_skolem (hX : X ≠ ∅) {S : V → V} (hS : DT fun c : Fin 1 → V => S (c 0)) :
    ∃ F, (∀ k, k ∈ (omega : V) → IsFunc (app F k) (FinSeq X) X) ∧
      ∀ A, A ⊆ X → (∀ k, k ∈ (omega : V) → ClosedSeq (app F k) A) →
        ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq A →
          (∃ y, y ∈ X ∧ snoc s y ∉ S c) → ∃ y, y ∈ A ∧ snoc s y ∉ S c := by
  have hS' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => S (f c) := fun hf =>
    hS.subst (t := fun _ => _) fun _ => hf
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨e, -, -, he⟩ := exists_enum_omega ∅ (Vs_omega_leC (V := V))
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun k f => IsFunc f (FinSeq X) X ∧ ∀ s, s ∈ FinSeq X →
      (∃ y, y ∈ X ∧ snoc s y ∉ S (app e k)) → snoc s (app f s) ∉ S (app e k)) (omega : V)
    fun k _ => by
      obtain ⟨f, hf, h1⟩ := exists_fn (R := fun s y => y ∈ X ∧
        ((∃ y, y ∈ X ∧ snoc s y ∉ S (app e k)) → snoc s y ∉ S (app e k))) (FinSeq X) fun s _ => by
          by_cases h : ∃ y, y ∈ X ∧ snoc s y ∉ S (app e k)
          · obtain ⟨y, hy, h2⟩ := h
            exact ⟨y, hy, fun _ => h2⟩
          · exact ⟨x₀, hx₀, fun h' => (h h').elim⟩
      exact ⟨f, hf.isFunc fun s hs => (h1 s hs).1, fun s hs => (h1 s hs).2⟩
  refine ⟨F, fun k hk => (hF k hk).1, fun A hA hcl c hc s hs h => ?_⟩
  obtain ⟨k, hk, rfl⟩ := he c hc
  exact ⟨_, hcl k hk s hs, (hF k hk).2 s (FinSeq_subset hA s hs) h⟩

end ZFC

end SetModel
