module

public import SetModel.Reflection.SymmetricLevel
public import SetModel.SetTheory.EndEmbedding

/-!
# Restrictions of embeddings to sets

* `emb_mem_iff`: an elementary embedding preserves the membership relation.
* `EndEmb.toSub`: an embedding whose values are elements of a set `T`, as an embedding in `(T, ∈)`.
* `exists_restrict_emb`: an elementary embedding `j` restricts to an elementary embedding of
  `(a, ∈)` in `(j(a), ∈)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- An elementary embedding preserves the membership relation in both directions. -/
theorem emb_mem_iff [IsZF W] [IsZF U] (j : W ↪ₑ[L] U) {x y : W} : j x ∈ j y ↔ x ∈ y :=
  UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![x, y]

/-- An embedding with values in the set `T`, as an embedding in `(T, ∈)`. -/
noncomputable def EndEmb.toSub (e : EndEmb W U) {T : U} (h : ∀ x, e x ∈ T) :
    EndEmb W (setSub T) where
  toFun x := ⟨e x, h x⟩
  mem_iff' x y := SetModel.coe_mem_coe.symm.trans e.mem_iff
  inj x y h1 := e.inj (congrArg Subtype.val h1)
  exists_eq' x u hu := by
    obtain ⟨w, hw⟩ := e.exists_eq' x u (SetModel.coe_mem_coe.2 hu)
    exact ⟨w, Subtype.ext hw⟩

@[simp] theorem EndEmb.coe_toSub (e : EndEmb W U) {T : U} (h : ∀ x, e x ∈ T) (x : W) :
    (e.toSub h x : U) = e x := rfl

/-- An elementary embedding `j` restricts to an elementary embedding of `(a, ∈)` in
`(j(a), ∈)`. -/
theorem exists_restrict_emb [IsZF W] [IsZF U] (j : W ↪ₑ[L] U) (a : W) :
    ∃ j' : setSub a ↪ₑ[L] setSub (j a), ∀ x, (j' x : U) = j x := by
  have h1 : ∀ x : setSub a, j x ∈ j a := fun x => (emb_mem_iff j).2 x.property
  refine ⟨elemOf (fun x => ⟨j x, h1 x⟩) fun n φ x => ?_, fun x => rfl⟩
  rw [← SetModel.rIn_iff, ← SetModel.rIn_iff]
  have h2 : UP.{u} fun A (c : Fin (n + 1) → A) => RIn (c (Fin.last n)) φ fun i => c i.castSucc :=
    UP.rIn φ (.var _) fun i => .var _
  have h3 := UP.map_iff h2 j (Fin.snoc (fun i => (x i : W)) a)
  simpa using h3

end SetModel
