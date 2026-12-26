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

/-- The set of the `X ⊆ V_κ` with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ` is stationary if and only if for
each parameter `p` some elementary submodel `X` with `p ∈ X` satisfies `X ∩ ⋃ a ∈ a` and `|X ∩ κ| ≥
κ`. -/
theorem isStatIn_jonssonSet_iff {a : V} (hκ : IsOrd κ) (ha : a ∈ Vs κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a) ↔ ∀ p : V, ∃ l g c X, IsLim l ∧
      IsAlg (Vs l) g c ∧ IsElem (Vs l) g c X ∧ p ∈ X ∧ X ∩ sUnion a ∈ a ∧ κ ≼ᶜ X ∩ κ := by
  refine ⟨fun h p => ?_, fun h => isStatIn_of_isElem (nonempty_iff.2 ⟨a, ha⟩) (fun X hX =>
    ((mem_sep (by prove_def)).1 hX).1) fun p => ?_⟩
  · obtain ⟨m, g, hm, hc, hB⟩ := exists_isAlg_mem (opair p (Vs κ))
    obtain ⟨-, h2⟩ := mem_of_opair_mem_Vs hm hc
    have hU := stat_sUnion h
    have hst : Stat (jonssonSet κ a) := by unfold Stat; rwa [hU]
    obtain ⟨X, hX, hXa, -⟩ := exists_isElem_trace hB hst (hU ▸ isTrans_Vs hm.1 _ h2)
    rw [hU] at hXa
    obtain ⟨-, hXa, hXκ⟩ := (mem_sep (by prove_def)).1 hXa
    rw [inter_sUnion_of_mem_Vs hκ ha] at hXa
    rw [inter_Vs_inter hκ] at hXκ
    exact ⟨m, g, _, X, hm, hB, hX, by simpa using hX.pfst_mem hB hX.const_mem, hXa, hXκ⟩
  · obtain ⟨l, g, c, X, hl, hB, hX, hp, hXa, hXκ⟩ := h p
    exact ⟨l, g, c, X, hl, hB, hX, hp, (mem_sep (by prove_def)).2
      ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, by rwa [inter_sUnion_of_mem_Vs hκ ha],
        by rwa [inter_Vs_inter hκ]⟩⟩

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
stationary. The paper states this for any cardinal `λ`. For finite `λ` it is false, for example for
`a = {{0}}` and `λ = 1` (`remark2_2_eq_false_of_finite`). -/
theorem remark2_2_eq (hκ : IsComplJonsson κ) {a : V} (ha : a ∈ tow none κ) (hl : IsCard l)
    (hω : omega ⊆ l) (hal : sUnion a ≼ᶜ l) (hlκ : l ⊆ κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (traceSet κ a fun Y => Y ≼ᶜ l ∧ l ≼ᶜ Y) := by
  have hκO := hκ.1.1.1.1
  have haκ := (mem_tow_none.1 ha).1
  refine isStatIn_of_isElem (nonempty_iff.2 ⟨a, haκ⟩) (fun X hX =>
    ((mem_sep (by prove_def)).1 hX).1) fun p => ?_
  obtain ⟨m, g, c, X, hm, hB, hX, hp, hXa, hXκ⟩ :=
    (isStatIn_jonssonSet_iff hκO haκ).1 (hκ.2 a ha) p
  obtain ⟨S, hS, hSl, hlS⟩ := exists_subset_eqC hl.1 ((leC_of_subset hlκ).trans hXκ)
  have h1 : X ∩ sUnion a ⊆ upair p p ∪ (X ∩ sUnion a ∪ S) := fun z hz =>
    mem_union.2 (.inr (mem_union.2 (.inl hz)))
  have h2 : S ⊆ upair p p ∪ (X ∩ sUnion a ∪ S) := fun z hz =>
    mem_union.2 (.inr (mem_union.2 (.inr hz)))
  obtain ⟨Y, hY, hSY, hYX, hYl⟩ := exists_isElem_between hB hX
    (S := upair p p ∪ (X ∩ sUnion a ∪ S)) fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · rw [mem_upair, or_self] at hz
        exact hz ▸ hp
      · exact (mem_union.1 hz).elim (fun hz => (mem_inter.1 hz).1)
          fun hz => (mem_inter.1 (hS z hz)).1
  have hωl := leC_of_subset hω
  refine ⟨m, g, c, Y, hm, hB, hY, hSY p (by simp), (mem_sep (by prove_def)).2
    ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, ?_, ?_, ?_⟩⟩
  · rwa [inter_sUnion_of_mem_Vs hκO haκ, inter_eq_of_between (Subset.trans h1 hSY) hYX]
  · exact (leC_of_subset fun z hz => (mem_inter.1 (mem_inter.1 hz).1).1).trans (hYl l hωl
      (union_leC_of_infinite hωl (singleton_leC_of_infinite hωl) (union_leC_of_infinite hωl
        ((leC_of_subset fun z hz => (mem_inter.1 hz).2).trans hal) hSl)))
  · rw [inter_Vs_inter hκO]
    exact hlS.trans (leC_of_subset fun z hz => mem_inter.2 ⟨hSY z (h2 z hz),
      (mem_inter.1 (hS z hz)).2⟩)

/-- **Remark 2.2** (`rem:2.2-eq`) is false for the condition `{{0}}` and the cardinal `1`: a set
closed under a suitable function contains all natural numbers. -/
theorem remark2_2_eq_false_of_finite (hκ : IsComplJonsson κ) :
    upair (upair ∅ ∅) (upair ∅ ∅) ∈ tow none κ ∧ IsCard (upair (∅ : V) ∅) ∧
      sUnion (upair (upair ∅ ∅) (upair ∅ ∅)) ≼ᶜ upair (∅ : V) ∅ ∧ upair ∅ ∅ ⊆ κ ∧
      ¬ IsStatIn (power (Vs κ)) (Vs κ) (traceSet κ (upair (upair ∅ ∅) (upair ∅ ∅)) fun Y =>
        Y ≼ᶜ upair (∅ : V) ∅ ∧ upair (∅ : V) ∅ ≼ᶜ Y) := by
  have hs : Suits none κ := ⟨hκ.1.1.1, hκ.1.2.1, fun _ h => by cases h⟩
  obtain ⟨h1, h2⟩ := remark2_2_le_false_of_finite hs
  have h3 : (upair ∅ ∅ : V) = succ ∅ := ext fun z => by simp
  refine ⟨h1, ⟨h3 ▸ isOrd_empty.succ, fun β hβ hinj => ?_⟩, ?_, fun z hz => ?_, fun hst => h2 ?_⟩
  · rw [mem_upair, or_self] at hβ
    subst hβ
    obtain ⟨i, hi, -⟩ := hinj
    exact notMem_empty (app i ∅) (hi.app_mem (by simp))
  · rw [show sUnion (upair (upair ∅ ∅) (upair ∅ ∅)) = (upair ∅ ∅ : V) from ext fun z => by simp]
    exact .refl _
  · rw [mem_upair, or_self] at hz
    exact hz ▸ empty_mem_lim hs.lim
  · obtain ⟨h4, h5, h6⟩ := isStatIn_iff.1 hst
    refine isStatIn_iff.2 ⟨h4, fun X hX => ((mem_sep (by prove_def)).1 hX).1, fun f hf => ?_⟩
    obtain ⟨A, hA, h7⟩ := h6 f hf
    obtain ⟨h8, h9, h10, -⟩ := (mem_sep (by prove_def)).1 hA
    exact ⟨A, (mem_sep (by prove_def)).2 ⟨h8, h9, h10⟩, h7⟩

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
Jónsson cardinals is a strong limit, and a `ℶ`-fixed point. If `κ ≤ |V_β|` for some `β < κ`, then
the property fails for the set of the countably infinite subsets of `V_β`: a set that is closed
under an injection of `κ` into `V_β` has countable intersection with `κ` if it has countable
intersection with `V_β`. -/
theorem exercise2_3 (hκ : IsCard κ) (hω : omega ∈ κ) (h : JonssonProp κ) :
    (∀ γ, γ ∈ κ → SizeLt (power γ) κ) ∧ IsBethFixed κ := by
  have hl : IsLim κ := hκ.isLim (hκ.1.1 _ hω)
  have hκω : ¬ κ ≼ᶜ omega := hκ.2 _ hω
  have hs : Suits (some omega) κ := ⟨hl, hω, fun ν hν => by
    obtain rfl := Option.some.inj hν
    exact ⟨isCard_omega, Subset.refl _,
      fun h1 => hκω ((leC_of_subset (ord_subset_Vs_self hl.1)).trans h1)⟩⟩
  have h1 : ∀ β, β ∈ κ → SizeLt (Vs β) κ := fun β hβ => by
    by_contra hcon
    rw [hκ.sizeLt_iff, not_not] at hcon
    have h2 : Fits (some omega) (Vs β) := by
      have h3 : ¬ Vs β ≼ᶜ omega := fun h3 => hκω (hcon.trans h3)
      refine ⟨fun h4 => h3 ?_, fun ν hν => ?_⟩
      · rw [h4]; exact leC_of_subset fun z hz => (notMem_empty z hz).elim
      · obtain rfl := Option.some.inj hν
        exact (leC_total _ _).resolve_right h3
    have h3 := hs.subs_mem h2 (Vs_mem_Vs hl hβ)
    have h4 : subs (some omega) (Vs β) ∈ tow none κ := by
      obtain ⟨h4, h5, -⟩ := mem_tow_some.1 h3
      exact mem_tow_none.2 ⟨h4, h5⟩
    obtain ⟨i, hi, hinj⟩ := hcon
    obtain ⟨l, g, c, X, hl', hB, hX, hiX, hXa, hXκ⟩ :=
      (isStatIn_jonssonSet_iff hκ.1 (mem_tow_none.1 h4).1).1 (h _ h4) i
    rw [hs.sUnion_subs h2] at hXa
    have h5 : X ∩ κ ≼ᶜ X ∩ Vs β := leC_of (F := app i) (fun x hx => mem_inter.2
      ⟨hX.app_mem hl' hB hiX (mem_inter.1 hx).1, hi.app_mem (mem_inter.1 hx).2⟩)
      fun x y hx hy hxy => hinj x y (mem_inter.1 hx).2 (mem_inter.1 hy).2 hxy
    exact hκω ((hXκ.trans h5).trans (mem_pkEq.1 hXa).2.1)
  refine ⟨fun γ hγ => ?_, hκ, hω, ?_⟩
  · obtain ⟨α, hα, h2⟩ := h1 _ (hl.2.2 _ hγ)
    refine ⟨α, hα, (leC_of_subset fun x hx => ?_).trans h2⟩
    rw [Vs_succ (hκ.1.mem hγ)]
    exact mem_power.2 (Subset.trans (mem_power.1 hx) (ord_subset_Vs_self (hκ.1.mem hγ)))
  · refine (leC_of_subset fun x hx => ?_).trans (bigU_leC_ord (F := Vs) hκ.1 (hκ.1.1 _ hω)
      (.refl κ) (by prove_def) fun β hβ => ?_)
    · exact (mem_bigU (by prove_def)).2
        ⟨succ (rk x), hl.2.2 _ ((mem_Vs hκ.1).1 hx), mem_Vs_succ_rk x⟩
    · obtain ⟨α, hα, h2⟩ := h1 β hβ
      exact h2.trans (leC_of_subset (hκ.1.1 α hα))

/-- **Exercise 2.3** (`ex:2.3-cof`). The property does not imply uncountable cofinality: every limit
of measurable cardinals of cofinality `ω` has it. For a condition `a`, start with a small elementary
submodel `X₀` with `X₀ ∩ ⋃ a ∈ a`, and extend it below measurable cardinals that are cofinal in `κ`,
by end-extensions that do not change the trace on `⋃ a` (Theorem 1.20 of the notes on
presaturation). The union of this chain of length `ω` has `κ` elements below `κ`. -/
theorem exercise2_3_cof (hκ : IsLim κ) (hm : ∀ β, β ∈ κ → ∃ m, m ∈ κ ∧ β ∈ m ∧ IsMeasurable m)
    (hc : cof κ = omega) : IsCard κ ∧ omega ∈ κ ∧ JonssonProp κ := by
  have hκO := hκ.1
  have hκC : IsCard κ := ⟨hκO, fun α hα h1 => by
    obtain ⟨m, hm, hαm, hmm⟩ := hm α hα
    exact hmm.1.2 α hαm ((leC_of_subset (hκO.1 m hm)).trans h1)⟩
  have hωκ : omega ∈ κ := by
    obtain ⟨m, hm, -, hmm⟩ := hm ∅ (empty_mem_lim hκ)
    exact hκO.trans hmm.2.1 hm
  refine ⟨hκC, hωκ, fun a ha => ?_⟩
  obtain ⟨haκ, hst⟩ := mem_tow_none.1 ha
  -- a sequence of measurable cardinals with measures that is cofinal in `κ`
  obtain ⟨f, hf, hf'⟩ := exists_cofinal hκO
  rw [hc] at hf hf'
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun n y => app f n ∈ pfst y ∧ pfst y ∈ κ ∧
      IsMeasOn (psnd y) (pfst y)) omega fun n hn => by
    obtain ⟨m, hm, h1, h2⟩ := hm _ (hf.app_mem hn)
    obtain ⟨U, hU⟩ := isMeasurable_iff.1 h2
    exact ⟨opair m U, by simpa using ⟨h1, hm, hU⟩⟩
  refine (isStatIn_jonssonSet_iff hκO haκ).2 fun p => ?_
  obtain ⟨l, g, hl, hc, hB⟩ := exists_isAlg_mem (opair (opair p q) (sUnion a))
  have h2 := (mem_of_opair_mem_Vs hl hc).2
  obtain ⟨X₀, hX₀, hXa, hXs⟩ := exists_isElem_trace hB hst (isTrans_Vs hl.1 _ h2)
  set c : V := opair (opair p q) (sUnion a) with hcdef
  have hρ : rk (sUnion a) ∈ κ := (mem_Vs hκO).1 (sUnion_mem_Vs hκ haκ)
  -- above each ordinal of `κ` there is a term of the sequence
  have hab : ∀ β, β ∈ κ → ∃ n, n ∈ (omega : V) ∧ β ∈ pfst (app q n) := fun β hβ => by
    obtain ⟨n, hn, h3⟩ := hf' β hβ
    exact ⟨n, hn, (hκO.mem hβ).mem_of_subset_of_mem (hκO.mem (hq n hn).2.1) h3 (hq n hn).1⟩
  have hX₀κ : SizeLt X₀ κ := by
    obtain ⟨m, hmκ, h3, h4⟩ := hm _ hρ
    have h5 := h4.isInacc
    have h6 := leC_of_subset (h5.1.1.1.1 _ h5.2.1)
    exact ⟨m, hmκ, hXs m h6 ((leC_of_subset (isTrans_Vs h5.1.1.1 _
      ((mem_Vs h5.1.1.1).2 h3))).trans h5.Vs_leC)⟩
  -- the extension at one step
  have hstep : ∀ n X, n ∈ (omega : V) → X ∈ power (Vs l) →
      (IsElem (Vs l) g c X ∧ SizeLt X κ) → ∃ Y, Y ∈ power (Vs l) ∧
        (IsElem (Vs l) g c Y ∧ SizeLt Y κ) ∧ X ⊆ Y ∧ Y ∩ sUnion a = X ∩ sUnion a ∧
          app f n ≼ᶜ Y ∩ κ := by
    rintro n X hn - ⟨hX, α, hα, hXα⟩
    obtain ⟨β, hβ, h3, h4, h5⟩ : ∃ β, β ∈ κ ∧ α ⊆ β ∧ app f n ⊆ β ∧ rk (sUnion a) ⊆ β := by
      have h6 := hκO.union_mem (hκO.union_mem hα (hf.app_mem hn)) hρ
      exact ⟨_, h6, fun z hz => by simp [hz], fun z hz => by simp [hz], fun z hz => by simp [hz]⟩
    obtain ⟨k, hk, hβk⟩ := hab β hβ
    obtain ⟨-, h6, h7⟩ := hq k hk
    have hcX : c ∈ X := hX.const_mem
    have hqX : app q k ∈ X := hX.app_mem hl hB
      (by simpa [hcdef] using hX.psnd_mem hB (hX.pfst_mem hB hcX)) (hX.omega_subset hl hB k hk)
    have hmO := h7.card.1
    have hext : IsExtendable l g c (pfst (app q k)) (psnd (app q k)) X :=
      ⟨hl, hB, hX, h7, hX.psnd_mem hB hqX, β, hβk, hXα.trans (leC_of_subset h3)⟩
    obtain ⟨Y, hY, hYX, hYs, hYs', -⟩ := hext.exists_endExt_size h7.card h7.omega_subset
      (Subset.refl _) (hXα.trans (leC_of_subset (Subset.trans h3 (hmO.1 β hβk))))
    refine ⟨Y, mem_power.2 hY.1, ⟨hY, _, h6, hYs⟩, hYX.1, ?_, ?_⟩
    · refine endExt_inter_eq h7.isLim hl hB hX hYX
        (by simpa [hcdef] using hX.psnd_mem hB hcX) ((mem_Vs hmO).2 ?_)
      exact (isOrd_rk _).mem_of_subset_of_mem hmO h5 hβk
    · exact ((leC_of_subset (Subset.trans h4 (hmO.1 β hβk))).trans hYs').trans
        (leC_of_subset fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1,
          hκO.1 _ h6 z (mem_inter.1 hz).2⟩)
  obtain ⟨s, -, hs0, hs⟩ := exists_dependent_seq (S := power (Vs l)) (x₀ := X₀)
    (P := fun _ X => IsElem (Vs l) g c X ∧ SizeLt X κ)
    (R := fun n X Y => X ⊆ Y ∧ Y ∩ sUnion a = X ∩ sUnion a ∧ app f n ≼ᶜ Y ∩ κ)
    (mem_power.2 hX₀.1) ⟨hX₀, hX₀κ⟩ hstep
  have hsub : ∀ n, n ∈ (omega : V) → app s n ⊆ sUnion (repl omega (app s)) := fun n hn z hz =>
    mem_sUnion.2 ⟨_, mem_repl_of_mem hn (by prove_def), hz⟩
  have hX := isElem_sUnion_seq (fun n hn => (hs n hn).2.1.1) fun n hn => (hs n hn).2.2.1
  refine ⟨l, g, c, _, hl, hB, hX, ?_, ?_, ?_⟩
  · simpa [hcdef] using hX.pfst_mem hB (hX.pfst_mem hB hX.const_mem)
  · have h3 : ∀ n, n ∈ (omega : V) → app s n ∩ sUnion a = X₀ ∩ sUnion a := fun n hn =>
      omega_induction (P := fun n => app s n ∩ sUnion a = X₀ ∩ sUnion a) (by prove_def)
        (by rw [hs0]) (fun n hn ih => (hs n hn).2.2.2.1.trans ih) hn
    convert hXa using 1
    refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨h4, h5⟩ := mem_inter.1 hz
      obtain ⟨Y, hY, h4⟩ := mem_sUnion.1 h4
      obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hY
      exact h3 n hn ▸ mem_inter.2 ⟨h4, h5⟩
    · exact mem_inter.2 ⟨hsub _ empty_mem_omega z (hs0 ▸ (mem_inter.1 hz).1), (mem_inter.1 hz).2⟩
  · by_contra hcon
    obtain ⟨α, hα, h3⟩ := hκC.sizeLt_iff.2 hcon
    obtain ⟨m, hmκ, h4, h5⟩ := hm α hα
    obtain ⟨n, hn, h6⟩ := hf' m hmκ
    refine h5.1.2 α h4 ((leC_of_subset h6).trans ((hs n hn).2.2.2.2.trans ((leC_of_subset
      fun z hz => ?_).trans h3)))
    exact mem_inter.2 ⟨hsub _ (succ_mem_omega hn) z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩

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
