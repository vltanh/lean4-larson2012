module

public import SetModel.Forcing.GenericExtension
public import SetModel.SetTheory.LargeCardinals

/-!
# Isomorphisms and generic extensions

An isomorphism `e : W ≃[L] U` of models of set theory maps generic filters of `W` to generic filters
of `U` (`isGen_equiv`), and a generic extension of `U` is also one of `W` (`IsGenExt.comp_equiv`).
A model that is isomorphic over `V` to a generic extension of `V` is one (`IsGenExt.equiv_comp`).
The class of the values of an end embedding is isomorphic to its domain (`EndEmb.equivRange`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- An isomorphism, as an end embedding. -/
def equivEmb (e : W ≃[L] U) : EndEmb W U :=
  ⟨e, fun _ _ => mem_equiv e, e.injective, fun _ u _ => ⟨e.symm u, (e.apply_symm_apply u).symm⟩⟩

@[simp] theorem equivEmb_apply (e : W ≃[L] U) (x : W) : equivEmb e x = e x := rfl

/-- Uniformly definable predicates are preserved by isomorphisms. -/
theorem up_equiv [IsZF W] [IsZF U] {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (hP : UP.{u} P) (e : W ≃[L] U) (c : Fin n → W) : P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c :=
  UP.map_iff hP e.toElementaryEmbedding c

theorem le_equiv [IsZF W] [IsZF U] (e : W ≃[L] U) {P R p q : W} :
    Le (e P) (e R) (e p) (e q) ↔ Le P R p q := by
  unfold Le
  rw [mem_equiv, mem_equiv, ← equiv_opair, mem_equiv]

theorem isPoset_equiv [IsZF W] [IsZF U] (e : W ≃[L] U) {P R : W} :
    IsPoset (e P) (e R) ↔ IsPoset P R :=
  up_equiv (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) e ![P, R]

/-- An isomorphism maps generic filters to generic filters. -/
theorem isGen_equiv [IsZF W] [IsZF U] (e : W ≃[L] U) {P R : W} {H : Set U} :
    IsGen (e P) (e R) H ↔ IsGen P R (e ⁻¹' H) := by
  constructor
  · intro h
    refine ⟨fun p hp => (mem_equiv e).1 (h.subset _ hp), fun p q hp hpq =>
      h.up _ _ hp ((le_equiv e).2 hpq), fun p q hp hq => ?_, fun D hD => ?_⟩
    · obtain ⟨r, hr, h1, h2⟩ := h.dir _ _ hp hq
      obtain ⟨r, rfl⟩ := e.surjective r
      exact ⟨r, hr, (le_equiv e).1 h1, (le_equiv e).1 h2⟩
    · obtain ⟨d, hd, hd'⟩ := h.meets (e D) fun p hp => by
        obtain ⟨p, rfl⟩ := e.surjective p
        obtain ⟨d, hd, h1⟩ := hD p ((mem_equiv e).1 hp)
        exact ⟨e d, (mem_equiv e).2 hd, (le_equiv e).2 h1⟩
      obtain ⟨d, rfl⟩ := e.surjective d
      exact ⟨d, (mem_equiv e).1 hd, hd'⟩
  · intro h
    refine ⟨fun p hp => ?_, fun p q hp hpq => ?_, fun p q hp hq => ?_, fun D hD => ?_⟩
    · obtain ⟨p, rfl⟩ := e.surjective p
      exact (mem_equiv e).2 (h.subset p hp)
    · obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      exact h.up p q hp ((le_equiv e).1 hpq)
    · obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      obtain ⟨r, hr, h1, h2⟩ := h.dir p q hp hq
      exact ⟨e r, hr, (le_equiv e).2 h1, (le_equiv e).2 h2⟩
    · obtain ⟨D, rfl⟩ := e.surjective D
      obtain ⟨d, hd, hd'⟩ := h.meets D fun p hp => by
        obtain ⟨d, hd, h1⟩ := hD (e p) ((mem_equiv e).2 hp)
        obtain ⟨d, rfl⟩ := e.surjective d
        exact ⟨d, (mem_equiv e).1 hd, (le_equiv e).1 h1⟩
      exact ⟨e d, (mem_equiv e).2 hd, hd'⟩

/-- An isomorphism restricts to an isomorphism of a class with its image. -/
def classSubEquiv (e : W ≃[L] U) {N : W → Prop} {N' : U → Prop} (h : ∀ x, N' (e x) ↔ N x) :
    classSub N ≃[L] classSub N' :=
  equivOfMem ⟨fun x => ⟨e x.1, (h x.1).2 x.2⟩, fun x => ⟨e.symm x.1, (h (e.symm x.1)).1
      (by rw [e.apply_symm_apply]; exact x.2)⟩,
    fun x => Subtype.ext (e.symm_apply_apply _), fun x => Subtype.ext (e.apply_symm_apply _)⟩
    fun x y => by
      rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
      exact mem_equiv e

@[simp] theorem coe_classSubEquiv (e : W ≃[L] U) {N : W → Prop} {N' : U → Prop}
    (h : ∀ x, N' (e x) ↔ N x) (x : classSub N) : (classSubEquiv e h x : U) = e x := rfl

/-- The range of an end embedding is a transitive class that is isomorphic to its domain. -/
noncomputable def EndEmb.equivRange (E : EndEmb W U) : W ≃[L] classSub fun u => ∃ w, u = E w :=
  equivOfMem (Equiv.ofBijective (fun w => ⟨E w, w, rfl⟩)
    ⟨fun _ _ h => E.inj (congrArg Subtype.val h), fun ⟨_, w, h⟩ => ⟨w, Subtype.ext h.symm⟩⟩)
    fun x y => by rw [← SetModel.coe_mem_coe]; exact E.mem_iff

@[simp] theorem EndEmb.coe_equivRange (E : EndEmb W U) (w : W) : (E.equivRange w : U) = E w := rfl

/-- A generic extension of a model is a generic extension of every isomorphic model. -/
theorem IsGenExt.comp_equiv [IsZFC W] [IsZFC U] (e : W ≃[L] U) {H : Set U} {X : Type u}
    [L.Structure X] {k : U → X} (h : IsGenExt H X k) : IsGenExt (e ⁻¹' H) X fun x => k (e x) := by
  obtain ⟨g, hg, hmin⟩ := h.minimal
  refine ⟨fun x y => (h.mem_iff _ _).trans (mem_equiv e), fun x w hw => ?_, g, fun w => ?_,
    fun N hN hV => hmin N hN fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := h.trans _ _ hw
    obtain ⟨y, rfl⟩ := e.surjective y
    exact ⟨y, rfl⟩
  · rw [hg]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨p, rfl⟩ := e.surjective p
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨e p, hp, rfl⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    exact hV x

/-- A model that is isomorphic to a generic extension is a generic extension. -/
theorem IsGenExt.equiv_comp {V : Type u} [L.Structure V] [IsZFC V] {G : Set V} {i : V → W}
    (h : IsGenExt G W i) (e : W ≃[L] U) : IsGenExt G U fun x => e (i x) := by
  obtain ⟨g, hg, hmin⟩ := h.minimal
  refine ⟨fun x y => (mem_equiv e).trans (h.mem_iff x y), fun x w hw => ?_, e g, fun w => ?_,
    fun N hN hV hNg hZ w => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨y, rfl⟩ := h.trans _ _ ((mem_equiv e).1 hw)
    exact ⟨y, rfl⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    rw [mem_equiv, hg]
    simp only [e.injective.eq_iff]
  · obtain ⟨w, rfl⟩ := e.surjective w
    exact hmin (fun x => N (e x)) (fun x y hx hy => hN _ _ hx ((mem_equiv e).2 hy)) hV hNg
      (IsZFC.of_equiv (classSubEquiv (N := fun x => N (e x)) e fun _ => Iff.rfl).symm) w

end SetModel
