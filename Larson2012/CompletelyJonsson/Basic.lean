module

public import Larson2012.StationaryTower.CriticalPoints
public import Larson2012.CompletelyJonsson.ElementaryTraces
public import Larson2012.Basic.SetTheory.DependentChoice

/-!
# Completely Jónsson cardinals (Section 2, 2.1 to 2.7)

`IsComplJonsson κ` is Definition 2.1. The generic embeddings are those of the full tower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ α l : V}

/-- The set of the `X ⊆ V_α` with `X ∩ ⋃ a ∈ a` whose set of ordinals below `α` satisfies `Q`. -/
noncomputable def traceSet (α a : V) (Q : V → Prop) : V :=
  sep (power (Vs α)) fun X => X ∩ sUnion a ∈ a ∧ Q (X ∩ α)

theorem sUnion_subset_Vs_of_mem {a : V} (hα : IsOrd α) (ha : a ∈ Vs α) : sUnion a ⊆ Vs α :=
  fun z hz => by
    obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hα A (isTrans_Vs hα a ha A hA) z hz

theorem ord_subset_Vs_self (hα : IsOrd α) : α ⊆ Vs α := fun β hβ =>
  (mem_Vs hα).2 (by rwa [rk_ord (hα.mem hβ)])

theorem inter_sUnion_of_mem_Vs {X a : V} (hα : IsOrd α) (ha : a ∈ Vs α) :
    X ∩ Vs α ∩ sUnion a = X ∩ sUnion a :=
  ext fun z => ⟨fun hz => mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩,
    fun hz => mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hz).1,
      sUnion_subset_Vs_of_mem hα ha z (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩⟩

theorem inter_Vs_inter {X : V} (hα : IsOrd α) : X ∩ Vs α ∩ α = X ∩ α :=
  ext fun z => ⟨fun hz => mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩,
    fun hz => mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hz).1,
      ord_subset_Vs_self hα z (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩⟩

/-- For a condition `a` and an infinite set `S` with `|⋃ a| ≤ |S|`, the set of the `X ⊆ V_α` with
`X ∩ ⋃ a ∈ a` and `|X ∩ α| ≤ |S|` is stationary. -/
theorem isStatIn_traceSet_leC (hα : IsOrd α) {a S : V} (ha : a ∈ tow none α) (hS : omega ≼ᶜ S)
    (haS : sUnion a ≼ᶜ S) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ S) := by
  obtain ⟨haα, hst⟩ := mem_tow_none.1 ha
  refine isStatIn_of_isElem (nonempty_iff.2 ⟨a, haα⟩) (fun X hX =>
    ((mem_sep (by prove_def)).1 hX).1) fun p => ?_
  obtain ⟨l, g, hl, hc, hB⟩ := exists_isAlg_mem (opair p (sUnion a))
  obtain ⟨h1, h2⟩ := mem_of_opair_mem_Vs hl hc
  obtain ⟨X, hX, hXa, hXS⟩ := exists_isElem_trace hB hst (isTrans_Vs hl.1 _ h2)
  refine ⟨l, g, _, X, hl, hB, hX, ?_, (mem_sep (by prove_def)).2
    ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, ?_, ?_⟩⟩
  · simpa using hX.pfst_mem hB hX.const_mem
  · rwa [inter_sUnion_of_mem_Vs hα haα]
  · exact (leC_of_subset fun z hz => (mem_inter.1 (mem_inter.1 hz).1).1).trans (hXS S hS haS)

/-- **Remark 2.2** (`rem:2.2-le`). For every ordinal `α` and `a ∈ ℙ_{<α}` with `⋃ a` infinite, the
set of the `X ⊆ V_α` with `X ∩ ⋃ a ∈ a` and `|X ∩ α| ≤ |⋃ a|` is stationary. The paper prints `V_κ`
and `κ` for `V_α` and `α`. For a finite set `⋃ a` the statement is false
(`remark2_2_le_false_of_finite`). -/
theorem remark2_2_le (hα : IsOrd α) {a : V} (ha : a ∈ tow none α) (hω : omega ≼ᶜ sUnion a) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ sUnion a) :=
  isStatIn_traceSet_leC hα ha hω (.refl _)

/-- **Remark 2.2** (`rem:2.2-le`) for all conditions, with the bound `|⋃ a| + ℵ_0`. -/
theorem remark2_2_le_omega (hα : IsOrd α) {a : V} (ha : a ∈ tow none α) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ sUnion a ∪ omega) :=
  isStatIn_traceSet_leC hα ha (leC_of_subset fun _ hz => mem_union.2 (.inr hz))
    (leC_of_subset fun _ hz => mem_union.2 (.inl hz))

/-- **Remark 2.2** (`rem:2.2-le`) is false for the condition `{{0}}` and each limit ordinal
`α > ω`: a set closed under a suitable function contains all natural numbers. -/
theorem remark2_2_le_false_of_finite (h : Suits none α) :
    upair (upair ∅ ∅) (upair ∅ ∅) ∈ tow none α ∧ ¬ IsStatIn (power (Vs α)) (Vs α)
      (traceSet α (upair (upair ∅ ∅) (upair ∅ ∅)) fun Y => Y ≼ᶜ upair (∅ : V) ∅) := by
  have h0 := ord_mem_Vs h.lim (empty_mem_lim h.lim)
  have h1 := upair_mem_Vs h.lim h0 h0
  refine ⟨mem_tow_none.2 ⟨upair_mem_Vs h.lim h1 h1,
    remark1_10_stat (nonempty_iff.2 ⟨∅, by simp⟩)⟩, fun hst => ?_⟩
  have hωα := h.lim.1.1 _ h.omega_mem
  obtain ⟨f, hf, hf'⟩ := exists_closedSeq_omega
    (Subset.trans hωα (ord_subset_Vs_self h.lim.1))
  obtain ⟨A, hA, hAV, hcl⟩ := (isStatIn_iff.1 hst).2.2 f hf
  obtain ⟨i, hi, hinj⟩ := ((mem_sep (by prove_def)).1 hA).2.2
  have h2 : ∀ n, n ∈ (omega : V) → n ∈ A ∩ α ∧ app i n = ∅ := fun n hn => by
    have h3 := mem_inter.2 ⟨hf' A (mem_power.1 hAV) hcl n hn, hωα n hn⟩
    have h4 := hi.app_mem h3
    rw [mem_upair, or_self] at h4
    exact ⟨h3, h4⟩
  have h3 := h2 _ empty_mem_omega
  have h4 := h2 _ (succ_mem_omega empty_mem_omega)
  have h5 := hinj _ _ h3.1 h4.1 (h3.2.trans h4.2.symm)
  have h6 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  rw [← h5] at h6
  exact notMem_empty _ h6

/-- A set of size at least the ordinal `l` has a subset of size `l`. -/
theorem exists_subset_eqC {Z : V} (hl : IsOrd l) (h : l ≼ᶜ Z) : ∃ S, S ⊆ Z ∧ S ≼ᶜ l ∧ l ≼ᶜ S := by
  obtain ⟨i, hi, hinj⟩ := h
  refine ⟨repl l (app i), fun z hz => ?_, repl_leC_of_leC_ord hl (.refl l),
    leC_of (F := app i) (fun x hx => mem_repl_of_mem hx (by prove_def)) hinj⟩
  obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
  exact hi.app_mem hx

/-- **Remark 2.2** (`rem:2.2-eq`). If `κ` is completely Jónsson, then for every infinite cardinal
`λ` with `|⋃ a| ≤ λ ≤ κ`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = λ` is
stationary. -/
theorem remark2_2_eq (hκ : IsComplJonsson κ) {a : V} (ha : a ∈ tow none κ) (hl : IsCard l)
    (hω : omega ⊆ l) (hal : sUnion a ≼ᶜ l) (hlκ : l ⊆ κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (traceSet κ a fun Y => Y ≼ᶜ l ∧ l ≼ᶜ Y) := by
  have hκO := hκ.1.1.1.1
  have haκ := (mem_tow_none.1 ha).1
  refine isStatIn_of_isElem (nonempty_iff.2 ⟨a, haκ⟩) (fun X hX =>
    ((mem_sep (by prove_def)).1 hX).1) fun p => ?_
  obtain ⟨m, g, hm, hc, hB⟩ := exists_isAlg_mem (opair p (Vs κ))
  obtain ⟨-, h2⟩ := mem_of_opair_mem_Vs hm hc
  have h3 := hκ.2 a ha
  have hU := stat_sUnion h3
  have hst : Stat (jonssonSet κ a) := by unfold Stat; rwa [hU]
  obtain ⟨X, hX, hXa, -⟩ := exists_isElem_trace hB hst (hU ▸ isTrans_Vs hm.1 _ h2)
  rw [hU] at hXa
  obtain ⟨-, hXa, hXκ⟩ := (mem_sep (by prove_def)).1 hXa
  rw [inter_sUnion_of_mem_Vs hκO haκ] at hXa
  rw [inter_Vs_inter hκO] at hXκ
  obtain ⟨S, hS, hSl, hlS⟩ := exists_subset_eqC hl.1 ((leC_of_subset hlκ).trans hXκ)
  obtain ⟨Y, hY, hSY, hYX, hYl⟩ := exists_isElem_between hB hX (S := X ∩ sUnion a ∪ S)
    fun z hz => (mem_union.1 hz).elim (fun hz => (mem_inter.1 hz).1)
      fun hz => (mem_inter.1 (hS z hz)).1
  have h4 : Y ∩ sUnion a = X ∩ sUnion a := ext fun z =>
    ⟨fun hz => mem_inter.2 ⟨hYX z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩,
      fun hz => mem_inter.2 ⟨hSY z (mem_union.2 (.inl hz)), (mem_inter.1 hz).2⟩⟩
  have hωl := leC_of_subset hω
  have hκ' := smallCard_csucc hωl
  refine ⟨m, g, _, Y, hm, hB, hY, by simpa using hY.pfst_mem hB hY.const_mem,
    (mem_sep (by prove_def)).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, ?_, ?_, ?_⟩⟩
  · rwa [inter_sUnion_of_mem_Vs hκO haκ, h4]
  · exact (leC_of_subset fun z hz => (mem_inter.1 (mem_inter.1 hz).1).1).trans (hYl l hωl
      (sizeLt_csucc_iff.1 (hκ'.union (sizeLt_csucc_iff.2
        ((leC_of_subset fun z hz => (mem_inter.1 hz).2).trans hal)) (sizeLt_csucc_iff.2 hSl))))
  · rw [inter_Vs_inter hκO]
    exact hlS.trans (leC_of_subset fun z hz => mem_inter.2 ⟨hSY z (mem_union.2 (.inr hz)),
      (mem_inter.1 (hS z hz)).2⟩)

/-- **Remark 2.2** (`rem:2.2-local`). The statement "`κ` is completely Jónsson" is computed in
`V_{κ+1}`: some formula, the same for all models and all ordinals `κ`, is true of `κ` in `V_{κ+1}`
if and only if `κ` is completely Jónsson. -/
theorem remark2_2_local : ∃ φ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (κ : V) (x : setSub (Vs (succ κ))), IsOrd κ →
      x.val = κ → (IsComplJonsson κ ↔ φ.Realize default ![x]) := by
  sorry

/-- The defining property of completely Jónsson cardinals without the inaccessibility: for all
`a ∈ ℙ_{<κ}`, the set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary. -/
def JonssonProp (κ : V) : Prop :=
  ∀ a, a ∈ tow none κ → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a)

/-- **Exercise 2.3** (`ex:2.3`). An uncountable cardinal with the defining property of completely
Jónsson cardinals is a strong limit, and a `ℶ`-fixed point. -/
theorem exercise2_3 (hκ : IsCard κ) (hω : omega ∈ κ) (h : JonssonProp κ) :
    (∀ γ, γ ∈ κ → SizeLt (power γ) κ) ∧ IsBethFixed κ := by
  sorry

/-- **Exercise 2.3** (`ex:2.3-cof`). The property does not imply uncountable cofinality: every limit
of measurable cardinals of cofinality `ω` has it. -/
theorem exercise2_3_cof (hκ : IsLim κ) (hm : ∀ β, β ∈ κ → ∃ m, m ∈ κ ∧ β ∈ m ∧ IsMeasurable m)
    (hc : cof κ = omega) : IsCard κ ∧ omega ∈ κ ∧ JonssonProp κ := by
  sorry

/-- **Theorem 2.4** (`thm:2.4`). Measurable cardinals are completely Jónsson, and are limits of
completely Jónsson cardinals. -/
theorem theorem2_4 (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l := by
  sorry

/-- `κ` is a limit of completely Jónsson cardinals. -/
def IsLimJonsson (κ : V) : Prop :=
  IsLim κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l

/-- **Theorem 2.5** (`thm:2.5`). If `κ` is a limit of completely Jónsson cardinals and `j` is a
generic elementary embedding derived from forcing with `ℙ_{<κ}`, then `j(λ) = λ` for cofinally many
`λ < κ`. -/
theorem theorem2_5 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ (uf G).j l = wf G l := by
  sorry

/-- **Theorem 2.5** (`thm:2.5-reg`). If moreover `κ` is regular, then `j(κ) = κ`. -/
theorem theorem2_5_reg (hκ : IsLimJonsson κ) (hr : IsReg κ) {h : Suits none κ}
    (G : Generic (towF none κ h)) : IsOrdOf G ((uf G).j κ) κ := by
  sorry

/-- **Remark 2.6** (`rem:2.6`). If `κ` is a limit of completely Jónsson cardinals and
`G ⊆ ℙ_{<κ}` is a generic filter, then `V_κ` is not an element of `Ult(V, G)`. -/
theorem remark2_6 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ¬ ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ x, x ∈ Vs κ ∧ z = wf G x := by
  sorry

/-- **Exercise 2.7** (`ex:2.7`). If `δ` is a limit of completely Jónsson cardinals, then `ℙ_{<δ}`
does not have the `δ`-chain condition: it has an antichain of size `δ`. -/
theorem exercise2_7 {δ : V} (hδ : IsLimJonsson δ) : ∃ A, IsAnti (tow none δ) A ∧ δ ≼ᶜ A := by
  sorry

end Larson2012
