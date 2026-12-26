module

public import SetModel.SetTheory.LargeCardinals

/-!
# Structures for a countable language

A structure with universe `M`, for a language with relation symbols `R_i` (`i ∈ ω`) of any finite
arity, is given by the set `R` of the pairs `⟨i, t⟩` such that `t` is a finite sequence of elements
of `M` with `R_i(t)`. Functions and constants are given by their graphs. `SatR M R c` is the set of
the assignments that satisfy the formula coded by `c`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `s` satisfies the formula coded by `c` in the structure `(M, R)`; `g` gives the assignments that
satisfy the parts of the formula. The codes are `⟨0, ⟨i, j⟩⟩` for `v_i = v_j`, `⟨1, ⟨i, v⟩⟩` for the
relation `R_i` at the variables listed in the finite sequence `v`, `⟨2, ⟨a, b⟩⟩` for an implication,
and `⟨3, a⟩` for a universal quantifier. -/
def SatStepR (M R c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i v, c = opair (succ ∅) (opair i v) ∧ opair i (cmp s v) ∈ R) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

@[defn] protected theorem DP.satStepR {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => SatStepR (f c) (g c) (h c) (k c) (l c) := by unfold SatStepR; prove_def

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, R)`. -/
noncomputable def SatR (M R c : V) : V :=
  recT (fun c g => sep (FinSeq M) (SatStepR M R c g)) c

@[defn] protected theorem DT.SatR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => SatR (f c) (g c) (h c) := by unfold SetModel.SatR; prove_def

/-- The nonempty subset `X` of `M` is the universe of an elementary substructure of `(M, R)`. -/
def IsElemSubR (X M R : V) : Prop :=
  X ⊆ M ∧ X ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ SatR X R c ↔ s ∈ SatR M R c)

@[defn] protected theorem DP.isElemSubR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsElemSubR (f c) (g c) (h c) := by unfold IsElemSubR; prove_def

end SetModel
