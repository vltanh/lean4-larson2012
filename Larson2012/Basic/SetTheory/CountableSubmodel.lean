module

public import SetModel.SetTheory.ModelsOfZFC
public import SetModel.SetTheory.ReflectingExtension
public import SetModel.SetTheory.LargeCardinals

/-!
# Countable elementary submodels

By the theorem of Löwenheim and Skolem, a model of ZF has a countable elementary submodel that
contains given elements. Statements that are proved for countable models with generic filters
therefore hold in every model, if they can be expressed in it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Löwenheim and Skolem.** A countable set of elements of a model of ZF is contained in a
countable elementary submodel. -/
theorem exists_countable_submodel {s : Set V} (hs : s.Countable) :
    ∃ S : L.ElementarySubstructure V, Countable S ∧ ∀ x ∈ s, x ∈ S := by
  have : Infinite V := infinite_of_isZF
  obtain ⟨S, h1, h2⟩ := Language.exists_elementarySubstructure_card_eq L s (ℵ₀ : Cardinal.{0})
    le_rfl (by simpa using hs) (by simpa using card_L_le) (by simp)
  exact ⟨S, Cardinal.mk_le_aleph0_iff.1 (by simpa using h2.le), fun x hx => h1 hx⟩

/-- If the implication `P → Q` between uniformly definable predicates holds in the countable
elementary submodels of `V`, then it holds in `V`. -/
theorem up_of_countable {n : ℕ} {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P)
    (hQ : UP.{u} Q) {c : Fin n → V} (hc : P ⟨V⟩ c) (h : ∀ (S : L.ElementarySubstructure V)
      (d : Fin n → S), Countable S → P ⟨S⟩ d → Q ⟨S⟩ d) : Q ⟨V⟩ c := by
  obtain ⟨S, hS, h1⟩ := exists_countable_submodel (Set.countable_range c)
  exact (UP.map_iff hQ S.subtype fun i => ⟨c i, h1 _ ⟨i, rfl⟩⟩).2
    (h S _ hS ((UP.map_iff hP S.subtype fun i => ⟨c i, h1 _ ⟨i, rfl⟩⟩).1 hc))

end SetModel
