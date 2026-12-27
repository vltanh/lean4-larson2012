module

public import Larson2012.Basic.StationaryTower.Defs
public import Larson2012.Basic.StationarySets.StationarySets

/-!
# The conditions of a stationary tower and their lifts

* `Fits.mono`, `fits_of_mem_tow`, `inter_mem_subs`, `subs_mono`: the sets `subs o X`, which are
  `P(X)` or `[X]^κ`, and their traces on smaller sets.
* `liftTo o a X`: the lift of `a` to a set `X ⊇ ⋃ a`, which is the set of the `B ∈ subs o X` with
  `B ∩ ⋃ a ∈ a`. `Suits.lift`, `Suits.lift_mem`: the lift of a condition of a tower is a condition
  below it.
* `Suits.exists_lift`: every condition has a condition below it whose union contains a given set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {o : Option V} {α a X Y Z A B : V}

/-- The lift of `a` to `X ⊇ ⋃ a`: the set of the `B ∈ subs o X` with `B ∩ ⋃ a ∈ a`. -/
noncomputable def liftTo (o : Option V) (a X : V) : V := sep (subs o X) fun B => B ∩ sUnion a ∈ a

@[defn] protected theorem DT.liftTo (o : Option V) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => liftTo o (f c) (g c) := by unfold Larson2012.liftTo; prove_def

theorem mem_liftTo : B ∈ liftTo o a X ↔ B ∈ subs o X ∧ B ∩ sUnion a ∈ a := by
  rw [liftTo, mem_sep]

theorem Fits.mono (h : Fits o X) (hXY : X ⊆ Y) : Fits o Y := by
  obtain ⟨x, hx⟩ := nonempty_iff.1 h.1
  exact ⟨nonempty_iff.2 ⟨x, hXY x hx⟩, fun κ hκ => (h.2 κ hκ).trans (leC_of_subset hXY)⟩

/-- The trace on `X` of an element of `subs o Y` has the right size if it contains a set that has
the right size. -/
theorem inter_mem_subs (hB : B ∈ subs o Y) (hA : A ∈ subs o Z) (hAB : A ⊆ B) (hAX : A ⊆ X) :
    B ∩ X ∈ subs o X := by
  have h1 : B ∩ X ⊆ X := fun z hz => (mem_inter.1 hz).2
  cases o with
  | none => exact mem_power.2 h1
  | some κ =>
    exact mem_pkEq.2 ⟨h1, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (mem_pkEq.1 hB).2.1,
      (mem_pkEq.1 hA).2.2.trans (leC_of_subset fun z hz => mem_inter.2 ⟨hAB z hz, hAX z hz⟩)⟩

theorem subs_mono (hXY : X ⊆ Y) : subs o X ⊆ subs o Y := fun A hA => by
  cases o with
  | none => exact mem_power.2 (Subset.trans (mem_power.1 hA) hXY)
  | some κ =>
    obtain ⟨h1, h2⟩ := mem_pkEq.1 hA
    exact mem_pkEq.2 ⟨Subset.trans h1 hXY, h2⟩

theorem fits_of_mem_tow (h : a ∈ tow o α) : Fits o (sUnion a) := by
  obtain ⟨-, h1, h2⟩ := mem_tow.1 h
  refine ⟨h1.1, fun κ hκ => ?_⟩
  subst hκ
  obtain ⟨A, hA⟩ := h1.ne_empty
  obtain ⟨h3, -, h4⟩ := mem_pkEq.1 (h2 A hA)
  exact h4.trans (leC_of_subset h3)

theorem sUnion_mem_Vs_of_mem_tow (hα : IsLim α) (h : a ∈ tow o α) : sUnion a ∈ Vs α :=
  sUnion_mem_Vs hα (mem_tow.1 h).1

end ZF

section ZFC

variable [IsZFC V] {o : Option V} {α a X : V}

theorem pkEq_subset (X κ : V) : pkEq X κ ⊆ power X := fun _ hA => mem_power.2 (mem_pkEq.1 hA).1

/-- The lift of a condition of a tower to a larger set is stationary. -/
theorem Suits.isStatIn_lift (h : Suits o α) {a Y : V} (ha : a ∈ tow o α) (hY : sUnion a ⊆ Y) :
    IsStatIn (power Y) Y (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) := by
  obtain ⟨-, h2, h3⟩ := mem_tow.1 ha
  cases o with
  | none => exact IsStatIn.lift hY h2
  | some κ =>
    obtain ⟨h4, h5, -⟩ := h.size κ rfl
    have h6 : κ ≼ᶜ sUnion a := by
      obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h2).1
      obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
      exact (mem_pkEq.1 (h3 A hA)).2.2.trans (leC_of_subset (subset_sUnion hA))
    exact (isStatIn_iff_power (pkEq_subset _ _) fun X hX => ((mem_sep).1 hX).1).1
      (IsStatIn.lift_pkEq h4 h5 hY ((isStatIn_iff_power (pkEq_subset _ _) h3).2 h2))

/-- The lift of a condition of a tower to a larger set is a condition below it. -/
theorem Suits.lift_mem (h : Suits o α) {a Y : V} (ha : a ∈ tow o α) (hY : sUnion a ⊆ Y)
    (hYα : Y ∈ Vs α) : (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) ∈ tow o α ∧
      sUnion (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) = Y ∧
      Pr (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) a := by
  have hs : (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) ⊆ subs o Y := fun X hX => ((mem_sep).1 hX).1
  obtain ⟨h1, h2⟩ := (h.isStatIn_lift ha hY).stat
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans hs (subs_subset _ _))
    (power_mem_Vs h.lim hYα), h1, by rw [h2]; exact hs⟩, h2, by rw [h2]; exact hY,
    fun X hX => ((mem_sep).1 hX).2⟩

/-- Every condition `e` of a tower has a condition below it whose union is `⋃ e ∪ Y`. -/
theorem Suits.exists_lift (h : Suits o α) {e Y : V} (he : e ∈ tow o α) (hY : Y ∈ Vs α) :
    ∃ b, b ∈ tow o α ∧ sUnion b = sUnion e ∪ Y ∧ Pr b e :=
  ⟨_, h.lift_mem he (fun _ hz => mem_union.2 (.inl hz))
    (union_mem_Vs h.lim (sUnion_mem_Vs h.lim (mem_tow.1 he).1) hY)⟩

/-- The lift `liftTo o a X` of a condition `a` is a condition below it, with the union `X`. -/
theorem Suits.lift (h : Suits o α) (ha : a ∈ tow o α) (hX : X ∈ Vs α) (haX : sUnion a ⊆ X) :
    liftTo o a X ∈ tow o α ∧ sUnion (liftTo o a X) = X ∧ Pr (liftTo o a X) a := by
  obtain ⟨h1, h2, h3⟩ := mem_tow.1 ha
  have h4 : IsStatIn (power X) X (liftTo o a X) := by
    cases o with
    | none => exact IsStatIn.lift haX h2
    | some κ =>
      obtain ⟨h4, h5, -⟩ := h.size κ rfl
      exact (IsStatIn.lift_pkEq h4 h5 haX (h2.isStatIn h3)).to_power
  have h5 : sUnion (liftTo o a X) = X := h4.sUnion_eq
  have h6 : liftTo o a X ⊆ subs o X := fun B hB => (mem_liftTo.1 hB).1
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans h6 (subs_subset o X))
    (power_mem_Vs h.lim hX), ?_, by rwa [h5]⟩, h5, by rwa [h5], fun B hB => (mem_liftTo.1 hB).2⟩
  rw [Stat, h5]; exact h4

end ZFC

end Larson2012
