module

public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.Basic.SetTheory.FiniteSequences
public import SetModel.UniversallyBaire.Trees

/-!
# Restrictions and compositions of functions in the levels of the cumulative hierarchy

For a limit ordinal `l`, the subsets that are given by a definable predicate (`DefF.sep`), the sets
of functions, and the restrictions and compositions of functions are defined in `(V_l, ∈)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {X l : V}

section Calculus

variable (hl : IsLim l) (hX : IsElemSub X (Vs l)) {F G : V → V}

include hl hX

/-- The subset of `F z` that is given by a definable predicate. -/
protected theorem DefF.sep {P : V → V → Prop} (hF : DefF (Vs l) X F)
    (hP : DefP (Vs l) X fun p => P (pfst p) (psnd p))
    (hPd : ∀ z, DP fun c : Fin 1 → V => P z (c 0)) :
    DefF (Vs l) X fun z => sep (F z) (P z) :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => ((mem_sep (hPd z)).1 h).1) (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ P (pfst p) (psnd p)).congr
      fun p _ => mem_sep (hPd _))

@[defnIn] protected theorem DefF.funcs (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => funcs (F z) (G z) :=
  DefF.sep hl hX (F := fun z => power (prod (F z) (G z))) (P := fun z f => IsFunc f (F z) (G z))
    (by prove_in) (by prove_in) fun z => by prove_def

@[defnIn] protected theorem DefF.rst (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => rst (F z) (G z) :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl rst_subset (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ ∃ x, x ∈ G (pfst p) ∧
      ∃ y, y ∈ Vs l ∧ psnd p = opair x y).congr fun p hp => by
        rw [mem_rst_iff]
        refine and_congr_right fun h => exists_congr fun x => and_congr_right fun _ =>
          exists_congr fun y => ⟨fun h1 => ⟨?_, h1⟩, fun h1 => h1.2⟩
        exact (mem_Vs_of_opair hl (h1 ▸ psnd_mem_Vs hl hp)).2)

@[defnIn] protected theorem DefF.cmp (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => cmp (F z) (G z) :=
  .of_mem hl hX (fun z hz => cmp_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ i, i ∈ dom (G (pfst p)) ∧
      psnd p = opair i (app (F (pfst p)) (app (G (pfst p)) i))).congr fun p _ => by
        rw [cmp, mem_lam])

end Calculus

end SetModel
