module

public import SetModel.Forcing.UniformRelation
public import SetModel.Forcing.Evaluate
public import SetModel.SetTheory.UniformTerms

/-!
# The evaluation of names is uniformly definable

One formula defines the value `ev g t` of the name `t` for the set of conditions `g` in all models
of ZF (`UT.ev`), so that elementary maps and ultrapowers commute with the evaluation of names.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.evStep (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => evStep (f A c) (g A c) (h A c) := by
  classical
  unfold SetModel.evStep
  exact UT.ite (by prove_up) (by prove_up) (UT.ite (by prove_up) (by prove_up) (by prove_up))

@[defnu] protected theorem UT.ev (hf : UT f) (hg : UT g) : UT fun A c => ev (f A c) (g A c) := by
  unfold SetModel.ev SetModel.recT SetModel.recU
  prove_up

end SetModel
