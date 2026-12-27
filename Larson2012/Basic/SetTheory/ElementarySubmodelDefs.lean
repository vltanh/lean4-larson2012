module

public import SetModel.SetTheory.Satisfaction

/-!
# Elementary submodels and end-extensions: definitions

* `IsElemSub X M`: `X ≺ M`, for the formulas of the model `V`.
* `EndExtends Y X`: the set `Y` end-extends `X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} [IsZF V]

/-- `X ≺ M`: the set `X` is a nonempty elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ X ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

@[defn] protected theorem DP.isElemSub {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsElemSub (f c) (g c) := by unfold IsElemSub; prove_def

/-- The set `Y` **end-extends** `X`: `X ⊆ Y` and `X = Y ∩ V_β` for the least `β` with `X ⊆ V_β`,
which is the rank of `X`. -/
def EndExtends (Y X : V) : Prop := X ⊆ Y ∧ X = Y ∩ Vs (rk X)

@[defn] protected theorem DP.endExtends {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => EndExtends (f c) (g c) := by unfold EndExtends; prove_def

end Larson2012
