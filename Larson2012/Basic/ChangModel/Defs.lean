module

public import SetModel.SetTheory.ClassStructure
public import SetModel.SetTheory.Constructible
public import SetModel.UniversallyBaire.Trees

/-!
# The Chang model: definition

* `InChang x`: `x` belongs to the Chang model `L(Ord^ω)`; the model is `Chang V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `x` belongs to the class `L(Ord^ω)`: the union of the classes `L(β^ω)` for the ordinals `β`. -/
def InChang (x : V) : Prop := ∃ β, IsOrd β ∧ InL (funcs omega β) x

@[defn] protected theorem DP.inChang {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => InChang (f c) := by unfold Larson2012.InChang; prove_def

variable (V) in
/-- The **Chang model** `L(Ord^ω)`, as a structure. -/
abbrev Chang : L.Substructure V := classSub (InChang (V := V))

end Larson2012
