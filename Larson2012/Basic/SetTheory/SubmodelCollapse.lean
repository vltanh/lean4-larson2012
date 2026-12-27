module

public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.SetTheory.ConstructibleFragment
public import Larson2012.Basic.SetTheory.DefinableIn

/-!
# The transitive collapse of an elementary submodel

A set `Y ≺ M`, for a transitive `M`, is isomorphic to its transitive collapse `ot Y`, and the
formulas true in `Y` are those of `M` (`IsElemSub.rIn_iff`, `IsElemSub.isExt`, `rIn_ot`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M Y : V}

/-- The formulas of the language of set theory have the same truth value in `X ≺ M` and in `M`. -/
theorem _root_.Larson2012.IsElemSub.rIn_iff (hY : IsElemSub Y M) (φ : L.BoundedFormula Empty n)
    {c : Fin n → V} (hc : ∀ i, c i ∈ Y) : RIn Y φ c ↔ RIn M φ c := by
  rw [← sq_mem_Sat φ hc, ← sq_mem_Sat φ fun i => hY.1 _ (hc i)]
  exact hY.2.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc)

/-- An elementary submodel of a transitive set is extensional. -/
theorem _root_.Larson2012.IsElemSub.isExt (hY : IsElemSub Y M) (hM : IsTrans M) :
    IsExt Y := fun x y hx hy h => by
  by_contra hne
  obtain ⟨z, hz, h1⟩ := hY.exists_tup (A := fun _ => True) (Q := fun v z => ¬ (z ∈ v 0 ↔ z ∈ v 1))
    (v := ![x, y]) ((TupOn.mem (Fin.last 2) 0).iff (TupOn.mem (Fin.last 2) 1)).not
    (fun i => by fin_cases i <;> assumption) (fun _ => trivial) (by
      by_contra hcon
      push Not at hcon
      exact hne (ext fun z => ⟨fun hz => (hcon z (hM x (hY.1 x hx) z hz)).1 hz,
        fun hz => (hcon z (hM y (hY.1 y hy) z hz)).2 hz⟩))
  exact h1 (h z hz)

/-- An extensional set `Y` is isomorphic to its transitive collapse. -/
theorem rIn_ot (hY : IsExt Y) (φ : L.BoundedFormula Empty n) {c : Fin n → V} (hc : ∀ i, c i ∈ Y) :
    RIn (ot Y) φ (fun i => col Y (c i)) ↔ RIn Y φ c :=
  rIn_iso (fun _ hx => col_mem_ot hx) (fun _ hy => mem_ot.1 hy)
    (fun _ _ hx _ => hY.col_mem_iff hx) (fun _ _ hx hy => hY.col_inj hx hy) φ hc

end SetModel
