module

public import SetModel.Forcing.BoxExtension
public import SetModel.SetTheory.SmallSets
public import SetModel.SetTheory.OrderType

/-!
# Order types, successor cardinals, and the beth function

* `ot S`: the transitive collapse of the set `S`, which is its order type if `S` is a set of
  ordinals.
* `csucc x`: the least cardinal that does not inject into `x`. For an infinite cardinal `κ` it is
  `κ⁺`.
* `card x`: the cardinality of `x`.
* `cof α`: the cofinality of the ordinal `α`.
* `beth α` is `ℶ_α`, and `omegaAdd α` is the ordinal `ω + α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The transitive collapse of the set `S`. For a set of ordinals it is the order type. -/
noncomputable def ot (S : V) : V := col S S

@[defn] protected theorem DT.ot {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ot (f c) := by
  unfold SetModel.ot; prove_def

/-- The least ordinal that does not inject into `x`: the cardinal successor. -/
noncomputable def csucc (x : V) : V := lst fun μ => ¬ μ ≼ᶜ x

@[defn] protected theorem DT.csucc {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => csucc (f c) := by unfold SetModel.csucc; prove_def

/-- The cardinality of `x`: the least ordinal into which `x` injects. -/
noncomputable def card (x : V) : V := lst fun μ => x ≼ᶜ μ

@[defn] protected theorem DT.card {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => card (f c) := by unfold SetModel.card; prove_def

/-- The cofinality of the ordinal `α`: the least ordinal with a map to `α` whose values are cofinal
in `α`. -/
noncomputable def cof (α : V) : V :=
  lst fun γ => ∃ f, IsFunc f γ α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ γ ∧ β ⊆ app f ξ

@[defn] protected theorem DT.cof {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cof (f c) := by
  unfold SetModel.cof; prove_def

/-- The cardinal `ℶ_α`: `ℶ_0 = ω`, `ℶ_{α+1} = 2^{ℶ_α}`, and suprema at limits. It is defined at once
as the supremum of `ω` and the cardinals `2^{ℶ_β}` for `β < α`. -/
noncomputable def beth (α : V) : V :=
  recV (fun α g => omega ∪ bigU α fun β => card (power (app g β))) α

@[defn] protected theorem DT.beth {f : (Fin n → V) → V} (hf : DT f) : DT fun c => beth (f c) := by
  unfold SetModel.beth; prove_def

/-- The ordinal `ω + α`. -/
noncomputable def omegaAdd (α : V) : V :=
  recV (fun α g => omega ∪ bigU α fun β => succ (app g β)) α

@[defn] protected theorem DT.omegaAdd {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => omegaAdd (f c) := by unfold SetModel.omegaAdd; prove_def

/-- The union of an element of `V_β` is a subset of `V_β`. -/
theorem sUnion_subset_Vs {β d : V} (hβ : IsOrd β) (h : d ∈ Vs β) : sUnion d ⊆ Vs β := fun z hz => by
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact isTrans_Vs hβ y (isTrans_Vs hβ d h y hy) z hz

end SetModel
