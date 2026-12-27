module

public import SetModel.Forcing.Extension

/-!
# Existence of generic filters

* `ForcingNotion.nonempty_generic`: over a countable model every forcing notion has a generic
  filter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] [Countable W]

/-- Over a countable model every forcing notion has a generic filter. -/
theorem ForcingNotion.nonempty_generic (ℙ : ForcingNotion W) : Nonempty (Generic ℙ) :=
  let ⟨_, hp⟩ := ℙ.isPoset.1; let ⟨G, _⟩ := exists_generic ℙ hp; ⟨G⟩

end SetModel
