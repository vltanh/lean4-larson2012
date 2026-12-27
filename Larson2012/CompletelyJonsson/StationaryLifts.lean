module

public import Larson2012.Tower
public import Larson2012.StationaryTower.StationarySets

/-!
# Lifts of the conditions of a stationary tower

* `Suits.lift_mem`, `Suits.exists_lift`: the lift of a condition of a tower to a larger set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V}

theorem pkEq_subset (X κ : V) : pkEq X κ ⊆ power X := fun _ hA => mem_power.2 (mem_pkEq.1 hA).1

/-- The lift of a condition of a tower to a larger set is stationary. -/
theorem Suits.isStatIn_lift (h : Suits o α) {a Y : V} (ha : a ∈ tow o α) (hY : sUnion a ⊆ Y) :
    IsStatIn (power Y) Y (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) := by
  obtain ⟨-, h2, h3⟩ := mem_tow.1 ha
  cases o with
  | none => exact lemma1_3_2 hY h2
  | some κ =>
    obtain ⟨h4, h5, -⟩ := h.size κ rfl
    have h6 : κ ≼ᶜ sUnion a := by
      obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h2).1
      obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
      exact (mem_pkEq.1 (h3 A hA)).2.2.trans (leC_of_subset (subset_sUnion hA))
    exact (isStatIn_iff_power (pkEq_subset _ _) fun X hX => ((mem_sep).1 hX).1).1
      (lemma1_3_3 h4 h5 hY ((isStatIn_iff_power (pkEq_subset _ _) h3).2 h2))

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

end Larson2012
