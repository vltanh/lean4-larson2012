module

public import Larson2012.Factoring.Restriction
public import Larson2012.Wellfoundedness.Closure

/-!
# Reflection of predense sets below a Woodin cardinal

* `predense_rank`: the conditions of rank above `β` are predense.
* `IsSemiProperFor.exists_mem`: a semi-proper set has an element.
* `exists_measurable_above`: a Woodin cardinal is a limit of measurable cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α β δ κ l D : V}

/-- The conditions of rank above `β` are predense: each condition has lifts of large rank. -/
theorem predense_rank (h : Suits o δ) (hβ : β ∈ δ) :
    Predense (tow o δ) (sep (tow o δ) fun a => β ∈ rk a) := by
  refine ⟨fun a ha => ((mem_sep).1 ha).1, fun b hb => ?_⟩
  have h1 : IsOrd β := h.lim.1.mem hβ
  have h2 := union_mem_Vs h.lim (sUnion_mem_Vs_of_mem_tow h.lim hb)
    (ord_mem_Vs h.lim (h.lim.2.2 _ hβ))
  obtain ⟨h3, h4, h5⟩ := h.lift hb h2 fun z hz => mem_union.2 (.inl hz)
  refine ⟨_, (mem_sep).2 ⟨h3, ?_⟩, _, h3, h5, .refl _⟩
  obtain ⟨A, hA, h6⟩ := mem_sUnion.1 (h4.symm ▸ mem_union.2 (.inr (mem_succ.2 (.inr rfl))) :
    β ∈ sUnion (liftTo o b (sUnion b ∪ succ β)))
  have h7 := (isOrd_rk _).trans (rk_mem h6) (rk_mem hA)
  rwa [rk_ord h1] at h7

/-- A semi-proper set has an element. -/
theorem IsSemiProperFor.exists_mem (h : Suits o l) (hl : ∀ κ, o = some κ → κ ∈ l)
    (hD : IsSemiProperFor o l D) : ∃ d, d ∈ D := by
  have h1 : ∀ z, z ∈ l → z ∈ Vs (succ l) := fun z hz =>
    Vs_mono h.lim.1 h.lim.1.succ (fun z hz => mem_succ.2 (.inl hz)) _ (ord_mem_Vs h.lim hz)
  have h2 : ∀ {X}, X ∈ sp l D → ∃ d, d ∈ D := fun hX => by
    obtain ⟨-, -, -, Y, -, -, -, d, hd, -⟩ := mem_sp.1 hX
    exact ⟨d, hd⟩
  cases o with
  | none =>
    obtain ⟨c, ⟨f, hf, hc⟩, hcD⟩ := hD
    obtain ⟨B, -, h3, h4, h5⟩ := exists_closedSeq hf (A := ∅) (fun z hz => (notMem_empty z hz).elim)
      isOrd_omega (Subset.refl _) (leC_of_subset fun z hz => (notMem_empty z hz).elim)
    exact h2 (hcD _ ((hc B).2 ⟨mem_Pk.2 ⟨h3, omega, h.omega_mem, h5⟩, h4⟩))
  | some γ =>
    obtain ⟨c, ⟨f, hf, hc⟩, hcD⟩ := hD
    obtain ⟨h3, h4, -⟩ := h.size γ rfl
    have h5 : γ ⊆ Vs (succ l) := fun z hz => h1 z (h.lim.1.trans hz (hl γ rfl))
    obtain ⟨B, h6, h7, h8⟩ := exists_closedSeq_pkEq hf h5 h3.1 h4 (.refl _) (leC_of_subset h5)
    exact h2 (hcD B ((hc B).2 ⟨h7, h8⟩) (leC_of_subset fun z hz => mem_inter.2 ⟨h6 z hz, hz⟩))

/-- A Woodin cardinal is a limit of measurable cardinals, by Theorem 3.10 for the predense set of
the conditions of large rank. -/
theorem exists_measurable_above (hδ : IsWoodin δ) (hβ : β ∈ δ) :
    ∃ l, l ∈ δ ∧ β ∈ l ∧ IsMeasurable l := by
  let E : V := sep (tow none δ) fun a => β ∈ rk a
  obtain ⟨l, h1, h2, h3⟩ := theorem3_10 hδ (D := lam δ fun _ => E) fun ξ hξ => by
    rw [app_lam hξ]; exact predense_rank ⟨hδ.1.1.1, hδ.1.2.1, fun _ h => by cases h⟩ hβ
  have h4 : IsLim l := h2.1.isLim (h2.1.1.1 _ h2.2.1)
  have h5 := h3 ∅ (empty_mem_lim h4)
  rw [app_lam (empty_mem_lim hδ.1.1.1)] at h5
  obtain ⟨d, hd⟩ := IsSemiProperFor.exists_mem (o := none) ⟨h4, h2.2.1, fun _ h => by cases h⟩
    (fun _ h => by cases h) h5
  obtain ⟨h6, h7⟩ := mem_inter.1 hd
  exact ⟨l, h1, h4.1.trans ((mem_sep).1 h6).2 ((mem_Vs h4.1).1 h7), h2⟩

end Larson2012
