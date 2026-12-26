module

public import Larson2012.Basic.SetTheory.DefinableIn
public import SetModel.SetTheory.RankAlgebra
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Elementary submodels of the levels of the cumulative hierarchy

Let `l` be a limit ordinal and `X ≺ V_l`. The usual operations of set theory are defined in `V_l` by
the same conditions as in the universe, so `X` is closed under them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M X l : V}

section Calculus

variable (hl : IsLim l) (hX : IsElemSub X (Vs l)) {P Q : V → Prop} {F G H : V → V}

include hl hX

/-! ### Operations and relations of several variables -/

theorem DefF.op₂ {K : V → V → V} (h : DefF (Vs l) X fun p => K (pfst p) (psnd p))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) : DefF (Vs l) X fun z => K (F z) (G z) := by
  simpa using h.comp hl hX (hF.pair hl hX hG)

theorem DefP.rel₂ {R : V → V → Prop} (h : DefP (Vs l) X fun p => R (pfst p) (psnd p))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) : DefP (Vs l) X fun z => R (F z) (G z) := by
  simpa using h.comp hl hX (hF.pair hl hX hG)

theorem DefP.rel₃ {R : V → V → V → Prop}
    (h : DefP (Vs l) X fun p => R (pfst p) (pfst (psnd p)) (psnd (psnd p)))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) (hH : DefF (Vs l) X H) :
    DefP (Vs l) X fun z => R (F z) (G z) (H z) := by
  simpa using h.comp hl hX (hF.pair hl hX (hG.pair hl hX hH))

/-! ### Basic operations -/

@[defnIn] theorem DefP.subset (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z ⊆ G z :=
  (by prove_in : DefP (Vs l) X fun z => ∀ y, y ∈ F z → y ∈ G z)

@[defnIn] theorem DefF.empty : DefF (Vs l) X fun _ => ∅ :=
  .of_mem hl hX (fun _ _ => ord_mem_Vs hl (empty_mem_lim hl))
    ((DefP.const hX False).congr fun _ _ => by simp)

@[defnIn] theorem DefF.upair (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => SetModel.upair (F z) (G z) :=
  .of_mem hl hX (fun z hz => upair_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p = F (pfst p) ∨ psnd p = G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] theorem DefF.union (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z ∪ G z :=
  .of_mem hl hX (fun z hz => union_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∨ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] theorem DefF.inter (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z ∩ G z :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => (mem_inter.1 h).1) (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] theorem DefF.sdiff (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z \ G z :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => (mem_sdiff.1 h).1) (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ ¬ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] theorem DefF.succ (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => SetModel.succ (F z) :=
  (by prove_in : DefF (Vs l) X fun z => F z ∪ SetModel.upair (F z) (F z))

@[defnIn] theorem DefF.sUnion (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => SetModel.sUnion (F z) :=
  .of_mem hl hX (fun z hz => sUnion_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ y, y ∈ F (pfst p) ∧ psnd p ∈ y).congr
      fun _ _ => by simp)

@[defnIn] theorem DefF.power (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => SetModel.power (F z) :=
  .of_mem hl hX (fun z hz => power_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ⊆ F (pfst p)).congr fun _ _ => by simp)

@[defnIn] theorem DefF.prod (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => SetModel.prod (F z) (G z) :=
  .of_mem hl hX (fun z hz => prod_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ a, a ∈ F (pfst p) ∧ ∃ b, b ∈ G (pfst p) ∧
      psnd p = opair a b).congr fun _ _ => by
        rw [mem_prod]
        exact ⟨fun ⟨a, b, h1, h2, h3⟩ => ⟨a, h1, b, h2, h3⟩,
          fun ⟨a, h1, b, h2, h3⟩ => ⟨a, b, h1, h2, h3⟩⟩)

omit hX in
theorem dom_mem_Vs {f : V} (hf : f ∈ Vs l) : dom f ∈ Vs l :=
  isTrans_mem_Vs hl (fun _ h => by
    obtain ⟨b, h⟩ := mem_dom.1 h
    exact mem_sUnion_sUnion_left h) (sUnion_mem_Vs hl (sUnion_mem_Vs hl hf))

omit hX in
theorem mem_Vs_of_opair {a b : V} (h : opair a b ∈ Vs l) : a ∈ Vs l ∧ b ∈ Vs l := by
  have h1 := pfst_mem_Vs hl h
  have h2 := psnd_mem_Vs hl h
  rw [pfst_opair] at h1
  rw [psnd_opair] at h2
  exact ⟨h1, h2⟩

omit hX in
theorem mem_Vs_of_opair_mem {a b f : V} (hf : f ∈ Vs l) (h : opair a b ∈ f) :
    a ∈ Vs l ∧ b ∈ Vs l := mem_Vs_of_opair hl (isTrans_Vs hl.1 _ hf _ h)

@[defnIn] theorem DefF.dom (hF : DefF (Vs l) X F) : DefF (Vs l) X fun z => SetModel.dom (F z) :=
  .of_mem hl hX (fun z hz => dom_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ b, b ∈ Vs l ∧ opair (psnd p) b ∈ F (pfst p)).congr
      fun p hp => by
        rw [mem_dom]
        exact exists_congr fun b => ⟨fun h =>
          ⟨(mem_Vs_of_opair_mem hl (hF.1 _ (pfst_mem_Vs hl hp)) h).2, h⟩, fun h => h.2⟩)

@[defnIn] theorem DefF.app (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => SetModel.app (F z) (G z) :=
  .of_mem hl hX (fun z hz => app_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ y, y ∈ Vs l ∧ (opair (G (pfst p)) y ∈ F (pfst p) ∧
      psnd p ∈ y)).congr fun p hp => by
        rw [mem_app]
        exact exists_congr fun b => ⟨fun h =>
          ⟨(mem_Vs_of_opair_mem hl (hF.1 _ (pfst_mem_Vs hl hp)) h.1).2, h⟩, fun h => h.2⟩)

@[defnIn] theorem DefF.snoc (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => SetModel.snoc (F z) (G z) := by
  unfold SetModel.snoc; prove_in

@[defnIn] theorem DefP.isTrans (hF : DefF (Vs l) X F) : DefP (Vs l) X fun z => IsTrans (F z) :=
  (by prove_in : DefP (Vs l) X fun z => ∀ y, y ∈ F z → y ⊆ F z)

@[defnIn] theorem DefP.isOrd (hF : DefF (Vs l) X F) : DefP (Vs l) X fun z => IsOrd (F z) :=
  (by prove_in : DefP (Vs l) X fun z => IsTrans (F z) ∧ ∀ y, y ∈ F z → IsTrans y)

@[defnIn] theorem DefP.isFunc (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G)
    (hH : DefF (Vs l) X H) : DefP (Vs l) X fun z => IsFunc (F z) (G z) (H z) :=
  (by prove_in : DefP (Vs l) X fun z => F z ⊆ SetModel.prod (G z) (H z) ∧ ∀ a, a ∈ G z →
    ∃ b, b ∈ H z ∧ (opair a b ∈ F z ∧ ∀ b', b' ∈ H z → opair a b' ∈ F z → b' = b)).congr
      fun z _ => by
        refine and_congr_right fun h => forall_congr' fun a => forall_congr' fun _ =>
          exists_congr fun b => ?_
        have h1 : ∀ b, opair a b ∈ F z → b ∈ H z := fun b hb => (opair_mem_prod.1 (h _ hb)).2
        exact ⟨fun h2 => ⟨h1 b h2.1, h2.1, fun b' _ => h2.2 b'⟩,
          fun h2 => ⟨h2.2.1, fun b' hb' => h2.2.2 b' (h1 b' hb') hb'⟩⟩

end Calculus

end SetModel
