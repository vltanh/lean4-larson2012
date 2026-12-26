module

public import Larson2012.CompletelyJonsson.Basic
public import Larson2012.StationaryTower.CriticalPointLemmas
public import Larson2012.Wellfoundedness.CapturingEmbeddings

/-!
# Antichains that decide the values of the generic embedding

For ordinals `ξ` and `η` let `a` be the set of the subsets of `η` of order type `ξ`. If `a` is
stationary in `P(η)`, then it is the condition of `ℙ_{<δ}` that forces `j(ξ) = η`. For each `ξ`
these conditions form an antichain, `valueSet δ ξ`. If `δ` is a limit of completely Jónsson
cardinals and `ν` is an infinite cardinal with `|⋃ b| ≤ ν < δ`, then `b` does not bound the value of
`j(ν⁺)`: for each `ρ < δ`, the set of the `X` with `X ∩ ⋃ b ∈ b` and `|X| ≤ ν` is stationary, so
that some extension of `b` forces a value `η ≥ ρ` (`exists_compatible_valueSet`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ ν ξ : V}

/-- The set of the conditions of `ℙ_{<δ}` of the form `{X ⊆ η : ot X = ξ}`, for an ordinal `η`. Such
a condition forces `j(ξ) = η`. -/
noncomputable def valueSet (δ ξ : V) : V :=
  sep (tow none δ) fun a => IsOrd (sUnion a) ∧ a = sep (power (sUnion a)) fun X => ot X = ξ

@[defn] protected theorem DT.valueSet {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => valueSet (f c) (g c) := by unfold Larson2012.valueSet; prove_def

theorem mem_valueSet {a : V} : a ∈ valueSet δ ξ ↔ a ∈ tow none δ ∧ IsOrd (sUnion a) ∧
    a = sep (power (sUnion a)) fun X => ot X = ξ := mem_sep (by prove_def)

theorem ot_of_mem_valueSet {a X : V} (ha : a ∈ valueSet δ ξ) (hX : X ∈ a) : ot X = ξ := by
  rw [(mem_valueSet.1 ha).2.2] at hX
  exact ((mem_sep (by prove_def)).1 hX).2

/-- Different values are incompatible: if `η < η'`, then almost all `X` contain `η`, so that
`X ∩ η` has a smaller order type than `X ∩ η'`. -/
theorem isAnti_valueSet (δ ξ : V) : IsAnti (tow none δ) (valueSet δ ξ) := by
  refine ⟨fun a ha => (mem_valueSet.1 ha).1, ?_⟩
  -- the two unions are not members of each other
  have key : ∀ a, a ∈ valueSet δ ξ → ∀ b, b ∈ valueSet δ ξ → sUnion a ∈ sUnion b →
      ∀ d, d ∈ tow none δ → Pr d a → Pr d b → False := fun a ha b hb hab d hd hda hdb => by
    have hbO := (mem_valueSet.1 hb).2.1
    obtain ⟨f, hf, h3⟩ := exists_closedSeq_const (hdb.1 _ hab)
    obtain ⟨X, hX, h4⟩ := (stat_iff.1 (mem_tow.1 hd).2.1).2 f hf
    have h7 := ot_inter_mem (S := X ∩ sUnion b) (fun x hx => hbO.mem (mem_inter.1 hx).2)
      (mem_inter.2 ⟨h3 X h4, hab⟩)
    have h8 : X ∩ sUnion b ∩ sUnion a = X ∩ sUnion a := ext fun x => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hbO.trans h.2 hab⟩, h.2⟩⟩
    rw [h8, ot_of_mem_valueSet ha (hda.2 X hX), ot_of_mem_valueSet hb (hdb.2 X hX)] at h7
    exact mem_irrefl _ h7
  intro a ha b hb hab ⟨d, hd, hda, hdb⟩
  obtain ⟨-, h1, h2⟩ := mem_valueSet.1 ha
  obtain ⟨-, h3, h4⟩ := mem_valueSet.1 hb
  rcases h1.trichotomy h3 with h | h | h
  · exact key a ha b hb h d hd hda hdb
  · exact hab (by rw [h2, h4, h])
  · exact key b hb a ha h d hd hdb hda

/-- Each condition `b` with `|⋃ b| ≤ ν` is compatible with conditions that force values of `j(ν⁺)`
above a given `ρ < δ`. -/
theorem exists_compatible_valueSet (hδ : IsLimJonsson δ) (hν : IsCard ν) (hω : omega ⊆ ν)
    (hνδ : ν ∈ δ) {b ρ : V} (hb : b ∈ tow none δ) (hbν : sUnion b ≼ᶜ ν) (hρ : ρ ∈ δ) :
    ∃ a, a ∈ valueSet δ (csucc ν) ∧ ρ ⊆ sUnion a ∧
      ∃ d, d ∈ tow none δ ∧ Pr d a ∧ Pr d b := by
  have hδO := hδ.1.1
  obtain ⟨hbδ, hbS⟩ := mem_tow_none.1 hb
  -- the set of the small `X` that lie above `b`
  let Y : V := sUnion b ∪ ρ
  have hYδ : Y ∈ Vs δ := union_mem_Vs hδ.1 (sUnion_mem_Vs hδ.1 hbδ) (ord_mem_Vs hδ.1 hρ)
  have hbY : sUnion b ⊆ Y := fun z hz => mem_union.2 (.inl hz)
  let S : V := sep (power Y) fun B => B ∩ sUnion b ∈ b ∧ B ≼ᶜ ν
  have hS : ∀ B, B ∈ S ↔ B ⊆ Y ∧ B ∩ sUnion b ∈ b ∧ B ≼ᶜ ν := fun B => by
    rw [mem_sep (by prove_def), mem_power]
  have hSs : IsStatIn (power Y) Y S := by
    obtain ⟨h1, h2⟩ := stat_iff.1 hbS
    refine isStatIn_iff.2 ⟨fun h => h1 (ext fun z => ⟨fun hz => h ▸ hbY z hz, by simp⟩),
      fun B hB => mem_power.2 ((hS B).1 hB).1, fun f hf => ?_⟩
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_lift h1 hbY hf
    obtain ⟨A, hA, h4⟩ := h2 g hg
    have h5 := subset_sUnion hA
    obtain ⟨B, h6, h7, -, h8, h9⟩ := h3 A h5 h4
    exact ⟨B, (hS B).2 ⟨h6, h8 ▸ hA, h9 ν hν.1 hω ((leC_of_subset h5).trans hbν)⟩,
      mem_power.2 h6, h7⟩
  have hSU := stat_sUnion hSs
  have hSδ : S ∈ Vs δ := isTrans_mem_Vs hδ.1 hSs.2.1 (power_mem_Vs hδ.1 hYδ)
  -- a completely Jónsson cardinal above it
  have hμδ : csucc ν ∈ δ := by
    obtain ⟨l, hl, h1, h2⟩ := hδ.2 _ hνδ
    exact hδO.trans (Crit.csucc_mem_of_isBethFixed ⟨h2.1.1.isCard, h2.1.2.1, h2.1.Vs_leC⟩
      (ord_mem_Vs h2.1.1.1 h1)) hl
  obtain ⟨κ, hκδ, hκ, hJ⟩ := hδ.2 _ (hδO.union_mem hμδ ((mem_Vs hδO).1 hSδ))
  have hκO := hJ.1.1.1.1
  have hμκ : csucc ν ∈ κ := (isOrd_csucc ν).mem_of_subset_of_mem hκO
    (fun z hz => mem_union.2 (.inl hz)) hκ
  have hSκ : S ∈ tow none κ := mem_tow_none.2 ⟨(mem_Vs hκO).2 ((isOrd_rk S).mem_of_subset_of_mem
    hκO (fun z hz => mem_union.2 (.inr hz)) hκ), by unfold Stat; rwa [hSU]⟩
  obtain ⟨h1, h2, h3⟩ := jonssonSet_mem_tow hδ.1 hJ hκδ hSκ
  have h4 : ∀ X, X ∈ jonssonSet κ S → X ∩ Y ∈ S ∧ ot (X ∩ κ) = κ := fun X hX => by
    obtain ⟨-, h5, h6⟩ := (mem_sep (by prove_def)).1 hX
    exact ⟨hSU ▸ h5, ot_inter_eq hJ.1.1.isCard h6⟩
  -- the element of `X` at the position `ν⁺`
  obtain ⟨F, hF, h5⟩ := exists_fn (R := fun X η => η ∈ X ∩ κ ∧ csucc ν = ot (X ∩ κ ∩ η))
    (jonssonSet κ S) fun X hX => (mem_ot_iff fun x hx => hκO.mem (mem_inter.1 hx).2).1
      ((h4 X hX).2.symm ▸ hμκ)
  obtain ⟨η, -, hT⟩ := lemma1_4 (mem_tow_none.1 h1).2 hF fun X hX => (mem_inter.1 (h5 X hX).1).1
  let T : V := sep (jonssonSet κ S) fun X => app F X = η
  rw [h2] at hT
  obtain ⟨hTδ, hTU⟩ := mem_tow_of_isStatIn_Vs hδ.1 hκδ hT.2.1 hT
  have h6 : ∀ X, X ∈ T → X ∩ Y ∈ S ∧ η ∈ κ ∧ csucc ν = ot (X ∩ η) := fun X hX => by
    obtain ⟨hXJ, rfl⟩ := (mem_sep (by prove_def)).1 hX
    obtain ⟨h7, h8⟩ := h5 X hXJ
    have h9 := (mem_inter.1 h7).2
    have h10 : X ∩ κ ∩ app F X = X ∩ app F X := ext fun x => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hκO.trans h.2 h9⟩, h.2⟩⟩
    exact ⟨(h4 X hXJ).1, h9, h10 ▸ h8⟩
  obtain ⟨X₀, hX₀⟩ := (mem_tow_none.1 hTδ).2.ne_empty
  obtain ⟨h7, hηκ, h8⟩ := h6 X₀ hX₀
  have hηO := hκO.mem hηκ
  have hηT : η ⊆ sUnion T := by
    rw [hTU]; exact fun z hz => ord_mem_Vs hJ.1.1.1 (hκO.trans hz hηκ)
  let a : V := sep (power η) fun X => ot X = csucc ν
  have h9 : ∀ X, X ∈ T → X ∩ η ∈ a := fun X hX =>
    (mem_sep (by prove_def)).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, (h6 X hX).2.2.symm⟩
  have h10 : sUnion a = η :=
    sUnion_eq_of_pr hηT (fun X hX => ((mem_sep (by prove_def)).1 hX).1) h9
  have h11 : Pr T a := ⟨h10.symm ▸ hηT, fun X hX => h10.symm ▸ h9 X hX⟩
  have h12 : ρ ⊆ η := by
    refine (hηO.mem_or_subset (hδO.mem hρ)).resolve_left fun h => ?_
    -- the traces on `ρ` have size at most `ν`
    refine not_csucc_leC ν (h8 ▸ (ot_leC fun x hx => hηO.mem (mem_inter.1 hx).2).trans
      (.trans (leC_of_subset fun x hx => ?_) ((hS _).1 h7).2.2))
    exact mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union.2 (.inr
      ((hδO.mem hρ).trans (mem_inter.1 hx).2 h))⟩
  have h13 : a ∈ tow none δ := by
    refine mem_tow_none.2 ⟨isTrans_mem_Vs hδ.1 (fun X hX => ((mem_sep (by prove_def)).1 hX).1)
      (power_mem_Vs hδ.1 (ord_mem_Vs hδ.1 (hδO.trans hηκ hκδ))),
      (mem_tow_none.1 hTδ).2.of_pr h11 fun h => ?_⟩
    refine not_csucc_leC ν (h8 ▸ (ot_leC fun x hx => hηO.mem (mem_inter.1 hx).2).trans
      (leC_of_subset fun x hx => ?_))
    rw [h10.symm.trans h] at hx
    exact absurd (mem_inter.1 hx).2 (by simp)
  refine ⟨a, mem_valueSet.2 ⟨h13, h10.symm ▸ hηO, by rw [h10]⟩, h10.symm ▸ h12, T, hTδ, h11, ?_⟩
  refine ⟨?_, fun X hX => ?_⟩
  · rw [hTU]
    exact Subset.trans hbY (hSU ▸ sUnion_subset_Vs_of_mem hκO (mem_tow_none.1 hSκ).1)
  · have h14 := ((hS _).1 (h6 X hX).1).2.1
    rwa [show X ∩ Y ∩ sUnion b = X ∩ sUnion b from ext fun x => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hbY x h.2⟩, h.2⟩⟩] at h14

end Larson2012
