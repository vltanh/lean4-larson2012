module

public import SetModel.OrdinalDefinability.InL

/-!
# Definability from reals and ordinals (Section 7)

* `ODLt a x y`: the first triple `(α, β, n)` that defines `x` from `a` is before the first triple
  that defines `y`. One formula defines this relation for all `a`, and it wellorders the class of
  the sets that are ordinal definable from `a`.
* `inL_rl_eq_pair`: the class `L(ℝ)` is the class `L(∅, ℝ)`, so that the results on `L(A, ℝ)` apply.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section OD

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The class `L(ℝ)` is the class `L(∅, ℝ)`. -/
theorem inL_rl_eq_pair : InL (Rl V) = InL (opair ∅ (Rl V)) := by
  funext x
  exact propext ⟨InL.trans (inL_right _ _),
    InL.trans (InL.opair_mem (InL.ord _ isOrd_empty) (inL_self _))⟩

/-- The triple `(α, β, n)` is before `(α', β', n')` in the lexicographic order. -/
def LexLt (α β n α' β' n' : V) : Prop :=
  α ∈ α' ∨ α = α' ∧ (β ∈ β' ∨ β = β' ∧ n ∈ n')

/-- Some triple that defines `x` from `a` is before all triples that define `y` from `a`. -/
def ODLt (a x y : V) : Prop :=
  ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n a x ∧
    ∀ α' β' n', IsOrd α' → IsOrd β' → n' ∈ (omega : V) → IsDefAt α' β' n' a y →
      LexLt α β n α' β' n'

theorem LexLt.irrefl {α β n : V} : ¬ LexLt α β n α β n := by
  rintro (h | ⟨-, h | ⟨-, h⟩⟩) <;> exact mem_irrefl _ h

omit [IsZF V] in
theorem LexLt.trans {α β n α' β' n' α'' β'' n'' : V} (hα : IsOrd α'') (hβ : IsOrd β'')
    (hn : IsOrd n'') (h : LexLt α β n α' β' n') (h' : LexLt α' β' n' α'' β'' n'') :
    LexLt α β n α'' β'' n'' := by
  rcases h with h | ⟨rfl, h⟩
  · rcases h' with h' | ⟨rfl, -⟩
    · exact .inl (hα.1 _ h' _ h)
    · exact .inl h
  · rcases h' with h' | ⟨rfl, h'⟩
    · exact .inl h'
    · refine .inr ⟨rfl, ?_⟩
      rcases h with h | ⟨rfl, h⟩
      · rcases h' with h' | ⟨rfl, -⟩
        · exact .inl (hβ.1 _ h' _ h)
        · exact .inl h
      · rcases h' with h' | ⟨rfl, h'⟩
        · exact .inl h'
        · exact .inr ⟨rfl, hn.1 _ h' _ h⟩

variable {a x y z S : V}

theorem ODLt.irrefl : ¬ ODLt a x x := fun ⟨_, _, _, hα, hβ, hn, h, h'⟩ =>
  LexLt.irrefl (h' _ _ _ hα hβ hn h)

theorem ODLt.trans (h : ODLt a x y) (h' : ODLt a y z) : ODLt a x z := by
  obtain ⟨α, β, n, hα, hβ, hn, h1, h2⟩ := h
  obtain ⟨α', β', n', hα', hβ', hn', h1', h2'⟩ := h'
  exact ⟨α, β, n, hα, hβ, hn, h1, fun _ _ _ h3 h4 h5 h6 =>
    (h2 _ _ _ hα' hβ' hn' h1').trans h3 h4 (isOrd_of_mem_omega h5) (h2' _ _ _ h3 h4 h5 h6)⟩

/-- Each set with an element that is ordinal definable from `a` has a least such element. -/
theorem exists_oDLt_least (h : ∃ x, x ∈ S ∧ IsOD a x) :
    ∃ x, x ∈ S ∧ IsOD a x ∧ ∀ y, y ∈ S → y ≠ x → ODLt a x y := by
  obtain ⟨x, hx, α, β, n, hα, hβ, hn, h1⟩ := h
  obtain ⟨hα₀, ⟨β, n, x, hx, hβ, hn, h1⟩, hαm⟩ := lst_spec
    (P := fun α : V => ∃ β n x, x ∈ S ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n a x) hα
    ⟨β, n, x, hx, hβ, hn, h1⟩
  generalize (lst _ : V) = α₀ at hα₀ h1 hαm
  obtain ⟨hβ₀, ⟨n, x, hx, hn, h1⟩, hβm⟩ := lst_spec
    (P := fun β : V => ∃ n x, x ∈ S ∧ n ∈ (omega : V) ∧ IsDefAt α₀ β n a x) hβ ⟨n, x, hx, hn, h1⟩
  generalize (lst _ : V) = β₀ at hβ₀ h1 hβm
  obtain ⟨-, ⟨x, hx, hn, h1⟩, hnm⟩ := lst_spec
    (P := fun n : V => ∃ x, x ∈ S ∧ n ∈ (omega : V) ∧ IsDefAt α₀ β₀ n a x) (isOrd_of_mem_omega hn)
    ⟨x, hx, hn, h1⟩
  generalize (lst _ : V) = n₀ at hn h1 hnm
  refine ⟨x, hx, ⟨α₀, β₀, n₀, hα₀, hβ₀, hn, h1⟩, fun y hy hyx =>
    ⟨α₀, β₀, n₀, hα₀, hβ₀, hn, h1, fun α' β' n' hα' hβ' hn' h2 => ?_⟩⟩
  rcases hα₀.trichotomy hα' with h3 | rfl | h3
  · exact .inl h3
  · refine .inr ⟨rfl, ?_⟩
    rcases hβ₀.trichotomy hβ' with h3 | rfl | h3
    · exact .inl h3
    · refine .inr ⟨rfl, ?_⟩
      rcases (isOrd_of_mem_omega hn).trichotomy (isOrd_of_mem_omega hn') with h3 | rfl | h3
      · exact h3
      · exact (hyx (h2.unique h1)).elim
      · exact (hnm _ h3 ⟨y, hy, hn', h2⟩).elim
    · exact (hβm _ h3 ⟨n', y, hy, hn', h2⟩).elim
  · exact (hαm _ h3 ⟨β', n', y, hy, hβ', hn', h2⟩).elim

end OD

/-- One formula defines the relation `ODLt` in all models. -/
theorem up_oDLt : UP.{u} fun A (c : Fin 3 → A) => ODLt (c 0) (c 1) (c 2) := by
  unfold ODLt LexLt; prove_up

end Larson2012
