module

public import SetModel.Determinacy.SequenceRecursion

/-!
# Recursion along finite sequences

`exists_finSeq_rec`: for a definable operation `H` there is a function `F` on the finite sequences
of elements of `S` with a prescribed value at `∅` and `F(s⌢a) = H(|s|, a, F(s))`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Recursion along the finite sequences of elements of `S`.** -/
theorem exists_finSeq_rec {H : V → V → V → V}
    (hH : DT fun c : Fin 3 → V => H (c 0) (c 1) (c 2)) (S z₀ : V) :
    ∃ F, IsFn F (FinSeq S) ∧ app F ∅ = z₀ ∧
      ∀ s, s ∈ FinSeq S → ∀ a, a ∈ S → app F (snoc s a) = H (dom s) a (app F s) := by
  have hH' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DT fun c => H (f c) (g c) (h c) := fun {n f g h} hf hg hh =>
    hH.subst (t := ![f, g, h]) fun i => by fin_cases i <;> [exact hf; exact hg; exact hh]
  let E : V → V → V := fun s k => natRec z₀ (fun k y => H k (app s k) y) k
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => E (f c) (g c) :=
    fun hf hg => by prove_def
  have hEs : ∀ s {k}, k ∈ (omega : V) → E s (succ k) = H k (app s k) (E s k) :=
    fun s k hk => natRec_succ (by prove_def) hk
  refine ⟨lam (FinSeq S) fun s => E s (dom s), isFn_lam _, ?_, fun s hs a ha => ?_⟩
  · rw [app_lam (empty_mem_FinSeq S), dom_empty]; exact natRec_empty (by prove_def)
  · obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
    have h : ∀ k, k ∈ (omega : V) → k ⊆ dom s → E (snoc s a) k = E s k := fun k hk => by
      refine omega_induction (P := fun k => k ⊆ dom s → E (snoc s a) k = E s k) (by prove_def)
        (fun _ => ?_) (fun k hk ih hks => ?_) hk
      · exact (natRec_empty (by prove_def)).trans (natRec_empty (by prove_def)).symm
      · rw [hEs _ hk, hEs _ hk, ih fun z hz => hks _ (mem_succ.2 (.inl hz)),
          app_snoc_of_mem hsf ha (hks _ (by simp))]
    rw [app_lam (snoc_mem_FinSeq hs ha), app_lam hs, dom_snoc hs ha, hEs _ hd,
      h _ hd (Subset.refl _), app_snoc_last hsf ha]

end SetModel
