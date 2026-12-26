module

public import Larson2012.StationaryTower.CriticalPoints
public import Larson2012.CompletelyJonsson.ElementaryTraces
public import Larson2012.CompletelyJonsson.LocalFormula
public import Larson2012.CompletelyJonsson.CollapsedSubmodels
public import Larson2012.CompletelyJonsson.ConditionSplitting
public import Larson2012.External.Presat.NormalMeasure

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
(`remark2_2_le_false_of_finite`).

The argument (`isStatIn_traceSet_leC`): since `a` is stationary, some elementary submodel `X` that
contains a given parameter satisfies `X ∩ ⋃ a ∈ a`. The Skolem hull `Y ⊆ X` of the parameter and
the trace `X ∩ ⋃ a` has the same trace on `⋃ a` as `X`, and its size is at most `|⋃ a|`. -/
theorem remark2_2_le (hα : IsOrd α) {a : V} (ha : a ∈ tow none α) (hω : omega ≼ᶜ sUnion a) :
    IsStatIn (power (Vs α)) (Vs α) (traceSet α a fun Y => Y ≼ᶜ sUnion a) :=
  isStatIn_traceSet_leC hα ha hω (.refl _)

/-- **Remark 2.2** (`rem:2.2-le`) for all conditions, with the bound `|⋃ a| + ℵ_0`. The argument is
that of `remark2_2_le`. -/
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
`a = {{0}}` and `λ = 1` (`remark2_2_eq_false_of_finite`).

Since `κ` is completely Jónsson, some elementary submodel `X` that contains a given parameter
satisfies `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ`. Let `S ⊆ X ∩ κ` be a set of size `λ`. The Skolem hull
`Y ⊆ X` of the parameter and `(X ∩ ⋃ a) ∪ S` has the same trace on `⋃ a` as `X`, and
`|Y ∩ κ| = λ`. -/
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
if and only if `κ` is completely Jónsson. The argument writes the definition with quantifiers over
subsets of `V_κ` (`exists_jonssonFormula`). -/
theorem remark2_2_local : ∃ φ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (κ : V) (x : setSub (Vs (succ κ))), IsOrd κ →
      x.val = κ → (IsComplJonsson κ ↔ φ.Realize default ![x]) := by
  obtain ⟨φ, hφ⟩ := exists_jonssonFormula.{u}
  refine ⟨φ, fun V _ _ κ x hκ hx => ?_⟩
  rw [← hφ V (succ κ) κ hκ.succ hκ (by simp), Subsingleton.elim (default : Empty → _) Empty.elim,
    ← rIn_iff]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i
  exact hx.symm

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

/-- **Theorem 2.4** (`thm:2.4`), the first part: by the end-extension property of elementary
submodels, measurable cardinals are completely Jónsson. -/
theorem isComplJonsson_of_isMeasurable (hκ : IsMeasurable κ) : IsComplJonsson κ := by
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  have hI := hU.isInacc
  have hκO := hU.card.1
  refine ⟨hI, fun a ha => ?_⟩
  obtain ⟨haκ, hst⟩ := mem_tow_none.1 ha
  refine (isStatIn_jonssonSet_iff hκO haκ).2 fun p => ?_
  obtain ⟨l, g, hl, hc, hB⟩ := exists_isAlg_mem (opair (opair p U) (sUnion a))
  have h2 := (mem_of_opair_mem_Vs hl hc).2
  obtain ⟨X, hX, hXa, hXs⟩ := exists_isElem_trace hB hst (isTrans_Vs hl.1 _ h2)
  have hUa := sUnion_mem_Vs hU.isLim haκ
  have h3 : SizeLt (sUnion a ∪ omega) κ :=
    hI.smallCard.union (hI.sizeLt_of_mem hUa) ⟨omega, hU.omega_mem, .refl _⟩
  have hXκ : SizeLt X κ := .mono (hXs _ (leC_of_subset fun _ hz => mem_union.2 (.inr hz))
    (leC_of_subset fun _ hz => mem_union.2 (.inl hz))) h3
  have h4 := hX.pfst_mem hB hX.const_mem
  have hext : IsExtendable l g _ κ U X :=
    ⟨hl, hB, hX, hU, by simpa using hX.psnd_mem hB h4, hXκ⟩
  obtain ⟨α, hα, hXα⟩ := hXκ
  obtain ⟨Y, hY, hYX, -, hYκ, -⟩ := hext.exists_endExt_size hU.card hU.omega_subset
    (Subset.refl _) (hXα.trans (leC_of_subset (hκO.1 α hα)))
  refine ⟨l, g, _, Y, hl, hB, hY, hYX.1 p (by simpa using hX.pfst_mem hB h4), ?_, hYκ⟩
  rwa [endExt_inter_eq hU.isLim hl hB hX hYX (by simpa using hX.psnd_mem hB hX.const_mem) hUa]

/-- **Theorem 2.4** (`thm:2.4`), the second part, for a normal ultrafilter `U` on `κ`: almost all
ordinals are completely Jónsson cardinals. Otherwise choose for almost all `ξ` a condition `a_ξ` and
a function `f_ξ` that show that `ξ` is not completely Jónsson. By normality `a_ξ` is a fixed set `a`
for almost all `ξ`, and `f_ξ` is the restriction of a fixed function `f`. Since `κ` is completely
Jónsson, some `X` is closed under `f`, with `X ∩ ⋃ a ∈ a` and `|X ∩ κ| = κ`, and for almost all `ξ`
the set `X ∩ V_ξ` contradicts the choice of `a_ξ` and `f_ξ`. This is the argument that `κ` is
completely Jónsson in the ultrapower of the universe by `U`, because this is computed in
`V_{κ+1}`. -/
theorem IsMeasOn.ae_isComplJonsson {U : V} (hU : IsMeasOn U κ) (hN : IsNormalOn U κ) :
    sep κ IsComplJonsson ∈ U := by
  have hκO := hU.card.1
  have hκI := hU.isInacc
  have hω := hU.omega_subset
  refine (hU.compl.ae_or_not _).resolve_right fun h1 => ?_
  replace h1 := hU.compl.ae_and hω h1 (hU.ae_isInacc hN)
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun s y => ¬ IsComplJonsson s ∧ IsInacc s →
      pfst y ∈ tow none s ∧ IsFunc (psnd y) (FinSeq (Vs s)) (Vs s) ∧
        ∀ X, X ∈ jonssonSet s (pfst y) → ¬ ClosedSeq (psnd y) X) κ fun s _ => by
    by_cases h2 : ¬ IsComplJonsson s ∧ IsInacc s
    · have h3 : ¬ ∀ a, a ∈ tow none s →
          IsStatIn (power (Vs s)) (Vs s) (jonssonSet s a) := fun h3 => h2.1 ⟨h2.2, h3⟩
      push Not at h3
      obtain ⟨a, ha, h3⟩ := h3
      rw [isStatIn_iff] at h3
      push Not at h3
      obtain ⟨f, hf, h4⟩ := h3 (nonempty_iff.2 ⟨a, (mem_tow_none.1 ha).1⟩)
        fun X hX => ((mem_sep (by prove_def)).1 hX).1
      refine ⟨opair a f, fun _ => ?_⟩
      simp only [pfst_opair, psnd_opair]
      exact ⟨ha, hf, fun X hX => h4 X hX ((mem_sep (by prove_def)).1 hX).1⟩
    · exact ⟨∅, fun h3 => (h2 h3).elim⟩
  -- the condition does not depend on the ordinal
  obtain ⟨a, haκ, h2⟩ := hU.exists_const_Vs hN (F := fun s => pfst (app G s))
    (hU.compl.ae_mono h1 fun s hs h2 => (mem_tow_none.1 (hG s hs h2).1).1)
  replace h1 := hU.compl.ae_and hω h1 h2
  have ha : a ∈ tow none κ := by
    obtain ⟨s, hs, h3, h4⟩ := hU.compl.exists_of_ae h1
    exact mem_tow_none.2 ⟨haκ, h4 ▸ (mem_tow_none.1 (hG s hs h3).1).2⟩
  -- the function is the restriction of one function
  obtain ⟨H, hH, hH'⟩ := exists_fn (R := fun t y => y ∈ Vs κ ∧
      sep κ (fun s => app (psnd (app G s)) t = y) ∈ U) (FinSeq (Vs κ)) fun t ht => by
    have h3 : sep κ (fun s => t ∈ Vs s) ∈ U := hU.compl.ae_mono
      (hU.ae_gt ((mem_Vs hκO).1 (FinSeq_subset_Vs hU.isLim t ht))) fun s hs h3 =>
        (mem_Vs (hκO.mem hs)).2 h3
    exact hU.exists_const_Vs hN (F := fun s => app (psnd (app G s)) t)
      (hU.compl.ae_mono (hU.compl.ae_and hω h1 h3) fun s hs ⟨⟨h4, _⟩, h5⟩ =>
        (hG s hs h4).2.1.app_mem (mem_FinSeq_Vs h4.2.1.1 ht h5))
  obtain ⟨X, hX, -, hXcl⟩ := (isStatIn_iff.1
    ((isComplJonsson_of_isMeasurable (isMeasurable_iff.2 ⟨U, hU⟩)).2 a ha)).2.2 H
    (hH.isFunc fun t ht => (hH' t ht).1)
  obtain ⟨hXκ, hXa, i, hi, hinj⟩ := (mem_sep (by prove_def)).1 hX
  have h3 := hU.ae_diag hN (R := fun x s => (x ∈ FinSeq (Vs κ) → app (psnd (app G s)) x = app H x) ∧
      (IsOrd x → app i x ∈ s)) fun x hx => by
    refine hU.compl.ae_and hω ?_ ?_
    · by_cases h3 : x ∈ FinSeq (Vs κ)
      · exact hU.compl.ae_mono (hH' x h3).2 fun s _ hs _ => hs
      · exact hU.compl.ae_of_forall fun s _ h => (h3 h).elim
    · by_cases h3 : IsOrd x
      · have h4 := (mem_inter.1 (hi.app_mem (ord_of_mem_Vs hU.isLim h3 hx))).2
        exact hU.compl.ae_mono (hU.ae_gt h4) fun s _ hs _ => hs
      · exact hU.compl.ae_of_forall fun s _ h => (h3 h).elim
  obtain ⟨s, hs, ⟨h4, h5⟩, h6⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hω h1 h3)
  obtain ⟨h7, h8, h9⟩ := hG s hs h4
  rw [h5] at h7 h9
  have hsO := h4.2.1.1.1
  refine h9 (X ∩ Vs s) ((mem_sep (by prove_def)).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2,
    ?_, leC_of (F := app i) (fun ξ hξ => ?_) fun ξ η hξ hη h => ?_⟩) fun t ht => ?_
  · rwa [inter_sUnion_of_mem_Vs hsO (mem_tow_none.1 h7).1]
  · have h10 := (h6 ξ (ord_subset_Vs_self hsO ξ hξ)).2 (hsO.mem hξ)
    exact mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 (hi.app_mem (hκO.trans hξ hs))).1,
      ord_subset_Vs_self hsO _ h10⟩, h10⟩
  · exact hinj ξ η (hκO.trans hξ hs) (hκO.trans hη hs) h
  · have h10 := SetModel.FinSeq_subset (fun z hz => (mem_inter.1 hz).2) t ht
    have h11 := SetModel.FinSeq_subset (fun z hz => (mem_inter.1 hz).1) t ht
    have h12 := (h6 t (FinSeq_subset_Vs h4.2.1.1 t h10)).1
      (SetModel.FinSeq_subset (mem_power.1 hXκ) t h11)
    exact mem_inter.2 ⟨h12 ▸ hXcl t h11, h8.app_mem h10⟩

/-- **Theorem 2.4** (`thm:2.4`). Measurable cardinals are completely Jónsson, and are limits of
completely Jónsson cardinals. The first part is `isComplJonsson_of_isMeasurable`, by end-extensions
of elementary submodels. For the second part, almost all ordinals below `κ` are completely Jónsson
cardinals for a normal ultrafilter on `κ` (`IsMeasOn.ae_isComplJonsson`). -/
theorem theorem2_4 (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l := by
  refine ⟨isComplJonsson_of_isMeasurable hκ, fun β hβ => ?_⟩
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  obtain ⟨D, hD, hN⟩ := hU.exists_isNormalOn
  obtain ⟨l, hl, h1, h2⟩ := hD.compl.exists_of_ae (hD.compl.ae_and hD.omega_subset (hD.ae_gt hβ)
    (hD.ae_isComplJonsson hN))
  exact ⟨l, hl, h1, h2⟩

/-- `κ` is a limit of completely Jónsson cardinals. -/
def IsLimJonsson (κ : V) : Prop :=
  IsLim κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l

/-- A stationary set of subsets of `V_l`, `l < κ`, is a condition of `ℙ_{<κ}`. -/
theorem mem_tow_of_isStatIn_Vs (hκ : IsLim κ) (hlκ : l ∈ κ) {S : V} (hS : S ⊆ power (Vs l))
    (h : IsStatIn (power (Vs l)) (Vs l) S) : S ∈ tow none κ ∧ sUnion S = Vs l := by
  have hU := stat_sUnion h
  exact ⟨mem_tow_none.2 ⟨isTrans_mem_Vs hκ hS (power_mem_Vs hκ (Vs_mem_Vs hκ hlκ)),
    by unfold Stat; rwa [hU]⟩, hU⟩

/-- For a completely Jónsson cardinal `l < κ` and a condition `a ∈ V_l`, the set `jonssonSet l a` is
a condition of `ℙ_{<κ}` below `a`. -/
theorem jonssonSet_mem_tow (hκ : IsLim κ) (hl : IsComplJonsson l) (hlκ : l ∈ κ) {a : V}
    (ha : a ∈ tow none l) : jonssonSet l a ∈ tow none κ ∧ sUnion (jonssonSet l a) = Vs l ∧
      Pr (jonssonSet l a) a := by
  obtain ⟨h1, hU⟩ := mem_tow_of_isStatIn_Vs hκ hlκ
    (fun X hX => ((mem_sep (by prove_def)).1 hX).1) (hl.2 a ha)
  exact ⟨h1, hU, hU.symm ▸ sUnion_subset_Vs_of_mem hl.1.1.1.1 (mem_tow_none.1 ha).1,
    fun X hX => ((mem_sep (by prove_def)).1 hX).2.1⟩

/-- If `|X ∩ l| = l` for a cardinal `l`, then the order type of `X ∩ l` is `l`. -/
theorem ot_inter_eq {X : V} (hl : IsCard l) (h : l ≼ᶜ X ∩ l) : ot (X ∩ l) = l := by
  have h1 : X ∩ l ⊆ l := fun z hz => (mem_inter.1 hz).2
  have hO : ∀ x, x ∈ X ∩ l → IsOrd x := fun x hx => hl.1.mem (h1 x hx)
  refine Subset.antisymm ?_ (hl.subset_of_leC (isOrd_ot hO) (h.trans (leC_ot hO)))
  have h2 := ot_mono (fun x hx => hl.1.mem hx) h1
  rwa [ot_eq_self hl.1.1] at h2

/-- **Theorem 2.5** (`thm:2.5`). If `κ` is a limit of completely Jónsson cardinals and `j` is a
generic elementary embedding derived from forcing with `ℙ_{<κ}`, then `j(λ) = λ` for cofinally many
`λ < κ`. By genericity, for cofinally many completely Jónsson `λ < κ` some element of `G` consists
of sets `X` with `|X ∩ λ| = λ`, and then `ot(X ∩ λ) = λ`, so that `j(λ) = λ` by Exercise 1.13. -/
theorem theorem2_5 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ (uf G).j l = wf G l := by
  intro β hβ
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨c, hc, -, l, hl, hβl, h1, h2, h3⟩ := gen_dense hp (D := fun c => ∃ l, l ∈ κ ∧ β ∈ l ∧
      IsCard l ∧ l ⊆ sUnion c ∧ ∀ X, X ∈ c → l ≼ᶜ X ∩ l) fun b hb _ => by
    obtain ⟨hbκ, hst⟩ := mem_tow_none.1 hb
    obtain ⟨l, hl, h1, h2⟩ := hκ.2 _ (hκ.1.1.union_mem hβ ((mem_Vs hκ.1.1).1 hbκ))
    have hlO := h2.1.1.1.1
    have h3 : b ∈ tow none l := mem_tow_none.2 ⟨(mem_Vs hlO).2 ((isOrd_rk b).mem_of_subset_of_mem
      hlO (fun z hz => mem_union.2 (.inr hz)) h1), hst⟩
    obtain ⟨h4, h5, h6⟩ := jonssonSet_mem_tow hκ.1 h2 hl h3
    refine ⟨_, h4, h6, l, hl, (hκ.1.1.mem hβ).mem_of_subset_of_mem hlO
      (fun z hz => mem_union.2 (.inl hz)) h1, h2.1.1.isCard, h5 ▸ ord_subset_Vs_self hlO,
      fun X hX => ((mem_sep (by prove_def)).1 hX).2.2⟩
  refine ⟨l, hl, hβl, (j_wf_iff_onLevel hc h1.1 h2).2.1.2 ?_⟩
  rw [show sep c (fun X => l = ot (X ∩ l)) = c from ext fun X => ⟨fun hX => ((mem_sep).1 hX).1,
    fun hX => (mem_sep).2 ⟨hX, (ot_inter_eq h1 (h3 X hX)).symm⟩⟩]
  exact ⟨hc, rfl⟩

/-- A regular limit of completely Jónsson cardinals is strongly inaccessible. -/
theorem IsLimJonsson.isInacc (hκ : IsLimJonsson κ) (hr : IsReg κ) : IsInacc κ := by
  refine ⟨hr, ?_, fun γ hγ => ?_⟩
  · obtain ⟨l, hl, -, h1⟩ := hκ.2 _ (empty_mem_lim hκ.1)
    exact hκ.1.1.trans h1.1.2.1 hl
  · obtain ⟨l, hl, h1, h2⟩ := hκ.2 _ hγ
    obtain ⟨μ, hμ, h3⟩ := h2.1.2.2 γ h1
    exact ⟨μ, hκ.1.1.trans hμ hl, h3⟩

/-- **Theorem 2.5** (`thm:2.5-reg`). If moreover `κ` is regular, then `j(κ) = κ`: an element of
`j(κ)` is represented by a function from a condition to `κ`, which is bounded, so it is less than
`j(λ) = λ` for some `λ < κ`. -/
theorem theorem2_5_reg (hκ : IsLimJonsson κ) (hr : IsReg κ) {h : Suits none κ}
    (G : Generic (towF none κ h)) : IsOrdOf G ((uf G).j κ) κ := by
  have hI := hκ.isInacc hr
  intro u
  constructor
  · intro hu
    obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
    have hc : ∀ x : V, IsFn (lam a fun _ => x) a := fun x => isFn_lam a
    have h1 : ∀ x : V, cl G f ∈ (uf G).j x ↔ OnLevel G (sUnion a) (sep a fun A => app f A ∈ x) :=
      fun x => by
        rw [← cl_const ha x, cl_mem_iff_sep ha hf (hc x)]
        rw [show sep a (fun A => app f A ∈ app (lam a fun _ => x) A) =
          sep a fun A => app f A ∈ x from ext fun A => by
            rw [mem_sep, mem_sep]
            exact and_congr_right fun hA => by rw [app_lam hA] ]
    have h2 := (h1 κ).1 hu
    obtain ⟨β, hβ, h3⟩ := hI.smallCard.bounded (hI.sizeLt_of_mem (gen_mem_Vs h2.1)) (F := app f)
      (by prove_def) fun A hA => ((mem_sep).1 hA).2
    obtain ⟨l, hl, hβl, h4⟩ := theorem2_5 hκ G β hβ
    have h5 : cl G f ∈ (uf G).j l := by
      refine (h1 l).2 ?_
      rwa [show sep a (fun A => app f A ∈ l) = sep a fun A => app f A ∈ κ from ext fun A => by
        rw [mem_sep, mem_sep]
        exact and_congr_right fun hA => ⟨fun h6 => hκ.1.1.trans h6 hl, fun h6 =>
          (hκ.1.1.mem hl).trans (h3 A ((mem_sep).2 ⟨hA, h6⟩)) hβl⟩]
    rw [h4] at h5
    obtain ⟨γ, hγ, h6⟩ := (isOrdOf_wf hl _).1 h5
    exact ⟨γ, hκ.1.1.trans hγ hl, h6⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨l, hl, hγl, h4⟩ := theorem2_5 hκ G γ hγ
    refine j_subset_j_iff.2 (hκ.1.1.1 l hl) _ ?_
    rw [h4]
    exact (isOrdOf_wf hl _).2 ⟨γ, hγl, rfl⟩

/-- **Remark 2.6** (`rem:2.6`). If `κ` is a limit of completely Jónsson cardinals and
`G ⊆ ℙ_{<κ}` is a generic filter, then `V_κ` is not an element of `Ult(V, G)`.

Suppose that `f`, with domain `a ∈ G`, represents `V_κ`. Below each condition `b ≤ a` there are a
completely Jónsson cardinal `α` and a condition of sets `X ⊆ V_α` with `X ∩ ⋃ b ∈ b` and
`ot(X ∩ α) = α`. Let `β̄` be the least completely Jónsson cardinal of `f(X ∩ ⋃ a)` above `α`. One of
the sets `b₁`, where `|f(X ∩ ⋃ a) ∩ β̄| ≤ α`, and `b₂`, where this fails, is stationary. Let `β` be
the least completely Jónsson cardinal above `α`. If `b₁` is stationary, then so is the set `c₁` of
the `Y ≺ V_{β+1}` with `Y ∩ V_α ∈ b₁` and `|Y ∩ β| = β > α`. If `b₂` is stationary, then so is the
set `c₂` of the `Y ≺ V_{β+1}` with `Y ∩ V_α ∈ b₂` and `|Y ∩ β| ≤ α`. The function that sends `Y` to
its transitive collapse `Ȳ` represents `V_{β+1}`, so for almost all `Y` the set `Ȳ` is a rank
initial segment of `f(Y ∩ ⋃ a)` with the same completely Jónsson cardinals below its height
(`rankInit_wf`). For such a `Y` the image of `β` under the collapse is `β̄`, and
`|Ȳ ∩ β̄| = |Y ∩ β|` (`RankInit.inter_nextIn`), which contradicts the choice of `b₁` or of `b₂`. By
genericity `G` contains a condition of the form `c₁` or `c₂`. -/
theorem remark2_6 (hκ : IsLimJonsson κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ¬ ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ x, x ∈ Vs κ ∧ z = wf G x := by
  rintro ⟨u, hu⟩
  have hκO := hκ.1.1
  -- complete Jónssonness is computed in each `V_θ`
  obtain ⟨φ, hφ⟩ : ∃ φ : L.BoundedFormula Empty 1, ∀ θ l : V, IsOrd θ → l ∈ θ →
      (RIn (Vs θ) φ (fun _ => l) ↔ IsComplJonsson l) := by
    obtain ⟨φ, hφ⟩ := exists_jonssonFormula.{u}
    refine ⟨φ, fun θ l hθ hl => ?_⟩
    rw [← hφ V θ l hθ (hθ.mem hl) hl]
    exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
  -- a condition of `G` such that no `Ȳ` is a rank initial segment of `f(Y ∩ ⋃ a)`
  obtain ⟨c, hc, hca, β, hβκ, hβc, h1⟩ := gen_dense ha (D := fun c => ∃ β, β ∈ κ ∧
      Vs (succ β) ⊆ sUnion c ∧ ∀ Y, Y ∈ c →
        ¬ RankInit φ (ot (Vs (succ β) ∩ Y)) (app f (Y ∩ sUnion a))) (fun b hb hba => by
    obtain ⟨hbκ, hst⟩ := mem_tow_none.1 hb
    obtain ⟨α, hα, h3, hαJ⟩ := hκ.2 _ ((mem_Vs hκO).1 hbκ)
    have hαO := hκO.mem hα
    have hbα : b ∈ Vs α := (mem_Vs hαO).2 h3
    obtain ⟨l, hl, hαl, hlJ⟩ := hκ.2 α hα
    obtain ⟨β, hβO, ⟨hαβ, hβ, hβκ⟩, hmin⟩ := (hκO.mem hl).exists_least
      (P := fun β => α ∈ β ∧ IsComplJonsson β ∧ β ∈ κ) ⟨hαl, hlJ, hl⟩
    have hβl := hβ.1.1.1
    have hβs : β ∈ succ β := mem_succ.2 (.inr rfl)
    have hsO := hβO.succ
    obtain ⟨h4, h5, h6⟩ := jonssonSet_mem_tow hβl hαJ hαβ (mem_tow_none.2 ⟨hbα, hst⟩)
    obtain ⟨b₁, hb₁, hbs, h10, h11, h12⟩ := exists_split (o := none) ⟨hβl, hβ.1.2.1, nofun⟩ h4
      (D := fun X => app f (X ∩ sUnion a) ∩ nextIn φ (app f (X ∩ sUnion a)) α ≼ᶜ α) (by prove_def)
    rw [h5] at h10
    -- the lift of `d ≤ b₁` to the elementary submodels of `V_{β+1}`
    have key : ∀ d, d ∈ tow none κ → sUnion d = Vs β → Pr d b₁ → (∀ Z, Z ∈ d →
        app f (Z ∩ Vs α ∩ sUnion a) ∩ nextIn φ (app f (Z ∩ Vs α ∩ sUnion a)) α ≠ ot (Z ∩ β)) →
        ∃ c, c ∈ tow none κ ∧ Pr c b ∧ ∃ β, β ∈ κ ∧ Vs (succ β) ⊆ sUnion c ∧ ∀ Y, Y ∈ c →
          ¬ RankInit φ (ot (Vs (succ β) ∩ Y)) (app f (Y ∩ sUnion a)) := fun d hd hdU hdb h13 => by
      have hsub := ord_subset_Vs_self hsO
      obtain ⟨c, hc, hcU, hcd, h14⟩ := exists_elemSub_lift hκ.1 hd
        (Vs_mem_Vs hκ.1 (hκ.1.2.2 β hβκ)) (hdU ▸ Vs_mono hβO hsO (hsO.1 β hβs))
        (hsub α (mem_succ.2 (.inl hαβ))) (hsub β hβs)
      refine ⟨c, hc, ((hcd.trans hdb).trans h11).trans h6, β, hβκ, hcU ▸ Subset.refl _,
        fun Y hY h15 => ?_⟩
      obtain ⟨hYe, hαY, hβY⟩ := h14 Y hY
      have h16 := hcd.2 Y hY
      rw [hdU] at h16
      have h17 := hdb.2 _ h16
      rw [h10] at h17
      have h18 : Y ∩ Vs β ∩ Vs α = Y ∩ Vs α := ext fun z => by
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Vs_mono hαO hβO (hβO.1 α hαβ) z h.2⟩, h.2⟩⟩
      have h19 : Y ∩ Vs α ∩ sUnion a = Y ∩ sUnion a := ext fun z => by
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
          sUnion_subset_Vs_of_mem hαO hbα z (hba.1 z h.2)⟩, h.2⟩⟩
      have h20 := h13 _ h16
      rw [h18, h19, inter_Vs_inter hβO] at h20
      have h21 : α ≼ᶜ Y ∩ α := by
        have h22 := ((mem_sep (by prove_def)).1 (hbs _ h17)).2.2
        rwa [h18, inter_Vs_inter hαO] at h22
      rw [show Vs (succ β) ∩ Y = Y from ext fun z => by
        rw [mem_inter]; exact ⟨fun h => h.2, fun hz => ⟨hYe.1 z hz, hz⟩⟩] at h15
      refine h20 (h15.inter_nextIn (isTrans_Vs hsO) hYe hαY hβY hβO hαβ ((hφ _ _ hsO hβs).2 hβ)
        (fun γ hγ hαγ h22 => hmin γ hγ ⟨hαγ, (hφ _ _ hsO (mem_succ.2 (.inl hγ))).1 h22,
          hκO.trans hγ hβκ⟩) (ot_inter_eq hαJ.1.1.isCard h21))
    have hO : ∀ Z z, z ∈ Z ∩ β → IsOrd z := fun Z z hz => hβO.mem (mem_inter.1 hz).2
    obtain h12 | h12 := h12
    · -- the set `c₁`
      obtain ⟨h14, h15, h16⟩ := jonssonSet_mem_tow hκ.1 hβ hβκ hb₁
      refine key _ h14 h15 h16 fun Z hZ h17 => ?_
      obtain ⟨-, hZ1, hZ2⟩ := (mem_sep (by prove_def)).1 hZ
      rw [h10] at hZ1
      have h18 := h12 _ hZ1
      rw [h17] at h18
      exact mem_irrefl _ (hβ.1.1.isCard.subset_of_leC hαO ((hZ2.trans (leC_ot (hO Z))).trans h18)
        _ hαβ)
    · -- the set `c₂`
      have h14 := isStatIn_traceSet_leC hβO hb₁ (S := α) (leC_of_subset
        (omega_subset_of_isLim hαJ.1.1.1)) (h10 ▸ hαJ.1.Vs_leC)
      obtain ⟨h15, h16⟩ := mem_tow_of_isStatIn_Vs hκ.1 hβκ
        (fun X hX => ((mem_sep (by prove_def)).1 hX).1) h14
      refine key _ h15 h16 ⟨?_, fun Y hY => ((mem_sep (by prove_def)).1 hY).2.1⟩ fun Z hZ h17 => ?_
      · rw [h16]
        exact sUnion_subset_Vs_of_mem hβO (mem_tow_none.1 hb₁).1
      obtain ⟨-, hZ1, hZ2⟩ := (mem_sep (by prove_def)).1 hZ
      rw [h10] at hZ1
      refine h12 _ hZ1 ?_
      rw [h17]
      exact (ot_leC (hO Z)).trans hZ2) (by prove_def)
  -- the function `Y ↦ Ȳ` represents `V_{β+1}`, a rank initial segment of `V_κ`
  have hsκ := hκ.1.2.2 β hβκ
  have hsO := hκO.mem hsκ
  have h2 := rankInit_wf hu (φ := φ) hsκ fun δ hδ =>
    (hφ _ δ hsO hδ).trans (hφ κ δ hκO (hκO.trans hδ hsκ)).symm
  rw [← cl_lift ha hf hc hca, ← ot_eq_self (isTrans_Vs hsO), wf_ot_eq_cl hc hβc] at h2
  have hd₁ : DT fun c : Fin 1 → V => ot (Vs (succ β) ∩ c 0) := by prove_def
  have hd₂ : DT fun d : Fin 1 → V => app f (d 0 ∩ sUnion a) := by prove_def
  have h3 := up_lam_iff (up_rankInit φ) hc (F := ![fun Y => ot (Vs (succ β) ∩ Y),
    fun Y => app f (Y ∩ sUnion a)]) (Fin.forall_fin_two.2 ⟨hd₁, hd₂⟩)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  obtain ⟨Y, hY⟩ := gen_ne_empty (h3.1 h2).1
  obtain ⟨hY, h4⟩ := (mem_sep (by prove_def)).1 hY
  exact h1 Y hY h4

/-- For a completely Jónsson cardinal `l` and `β < l` there is a condition `c` with `⋃ c = V_l`
whose elements `X` satisfy `|X ∩ β| ≤ ℵ_0` and `|X ∩ l| = l`. It forces `β < j(ω₁) < l`. -/
theorem exists_condition_countable (hκ : IsLim κ) (hl : IsComplJonsson l) (hlκ : l ∈ κ) {β : V}
    (hβ : β ∈ l) : ∃ c, c ∈ tow none κ ∧ sUnion c = Vs l ∧
      ∀ X, X ∈ c → X ∩ β ≼ᶜ omega ∧ l ≼ᶜ X ∩ l := by
  have hω := hl.1.2.1
  have hlO := hl.1.1.1.1
  have hc := hl.1.1.isCard
  have hs : Suits (some omega) l := ⟨hl.1.1.1, hω, fun ν hν => by
    obtain rfl := Option.some.inj hν
    exact ⟨isCard_omega, Subset.refl _,
      fun h1 => hc.2 _ hω ((leC_of_subset (ord_subset_Vs_self hlO)).trans h1)⟩⟩
  have hγ := hlO.union_mem hβ hω
  have h0 := ord_subset_Vs_self (hlO.mem hγ)
  have h1 : Fits (some omega) (Vs (β ∪ omega)) := by
    refine ⟨nonempty_iff.2 ⟨_, h0 _ (mem_union.2 (.inr empty_mem_omega))⟩, fun ν hν => ?_⟩
    obtain rfl := Option.some.inj hν
    exact leC_of_subset fun z hz => h0 z (mem_union.2 (.inr hz))
  obtain ⟨h2, h3, -⟩ := mem_tow_some.1 (hs.subs_mem h1 (Vs_mem_Vs hs.lim hγ))
  obtain ⟨h4, h5, -⟩ := jonssonSet_mem_tow hκ hl hlκ (mem_tow_none.2 ⟨h2, h3⟩)
  refine ⟨_, h4, h5, fun X hX => ?_⟩
  obtain ⟨-, h6, h7⟩ := (mem_sep (by prove_def)).1 hX
  rw [hs.sUnion_subs h1] at h6
  exact ⟨(leC_of_subset fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1,
    h0 z (mem_union.2 (.inl (mem_inter.1 hz).2))⟩).trans (mem_pkEq.1 h6).2.1, h7⟩

/-- **Exercise 2.7** (`ex:2.7`). If `δ` is a limit of completely Jónsson cardinals, then `ℙ_{<δ}`
does not have the `δ`-chain condition: it has an antichain of size `δ`. The argument is the same for
regular and singular `δ`. Let `I` be the set of the completely Jónsson cardinals `l < δ` such that
those below `l` are bounded by some `β_l < l`, and let `c_l` be a condition of sets `X ⊆ V_l` with
`|X ∩ β_l| ≤ ℵ_0` and `|X ∩ l| = l`. These conditions force different values of `j(ω₁)`, so they are
pairwise incompatible. By Solovay's splitting theorem there are `l` pairwise incompatible conditions
below `c_l`. -/
theorem exercise2_7 {δ : V} (hδ : IsLimJonsson δ) : ∃ A, IsAnti (tow none δ) A ∧ δ ≼ᶜ A := by
  have hδO := hδ.1.1
  let I : V := sep δ fun l => IsComplJonsson l ∧
    ∃ β, β ∈ l ∧ ∀ m, m ∈ l → IsComplJonsson m → m ⊆ β
  have hI : ∀ l, l ∈ I ↔ l ∈ δ ∧ IsComplJonsson l ∧
    ∃ β, β ∈ l ∧ ∀ m, m ∈ l → IsComplJonsson m → m ⊆ β := fun l => mem_sep
  have hcof : ∀ α, α ∈ δ → ∃ l, l ∈ I ∧ α ∈ l := fun α hα => by
    obtain ⟨l₀, hl₀, h1, h2⟩ := hδ.2 α hα
    obtain ⟨l, hlO, ⟨h3, h4, h5⟩, h6⟩ := (hδO.mem hl₀).exists_least
      (P := fun l => α ∈ l ∧ IsComplJonsson l ∧ l ∈ δ) ⟨h1, h2, hl₀⟩
    refine ⟨l, (hI l).2 ⟨h5, h4, α, h3, fun m hm hmJ => ?_⟩, h3⟩
    exact ((hδO.mem hα).mem_or_subset (hlO.mem hm)).resolve_left fun h7 =>
      h6 m hm ⟨h7, hmJ, hδO.trans hm h5⟩
  -- the conditions and their splittings
  have h1 : ∀ l, l ∈ I → ∃ T, (∀ i, i ∈ l → app T i ∈ tow none δ ∧ ∃ β, β ∈ l ∧
      (∀ m, m ∈ l → IsComplJonsson m → m ⊆ β) ∧ ∀ d, Stat d → Pr d (app T i) →
        ∀ Z, Z ∈ d → Z ∩ β ≼ᶜ omega ∧ l ≼ᶜ Z ∩ l) ∧
      ∀ i, i ∈ l → ∀ j, j ∈ l → ∀ d, Stat d → Pr d (app T i) → Pr d (app T j) → i = j :=
    fun l hl => by
    obtain ⟨hlδ, hlJ, β, hβ, hb⟩ := (hI l).1 hl
    obtain ⟨c, hc, hcU, h1⟩ := exists_condition_countable hδ.1 hlJ hlδ hβ
    obtain ⟨ρ, hρ, hlρ, hρJ⟩ := hδ.2 l hlδ
    obtain ⟨T, h2, h3⟩ := exists_incompatible_below hδ.1 hρJ.1.smallCard hρ hc
      (hcU ▸ ⟨l, hlρ, hlJ.1.Vs_leC⟩) hlρ
    refine ⟨T, fun i hi => ⟨(h2 i hi).1, β, hβ, hb, fun d _ h4 Z hZ => ?_⟩, h3⟩
    have hlO := hlJ.1.1.1.1
    obtain ⟨h5, h6⟩ := h1 _ ((h4.trans (h2 i hi).2).2 Z hZ)
    rw [hcU] at h5 h6
    rw [inter_Vs_inter hlO] at h6
    refine ⟨(leC_of_subset fun z hz => ?_).trans h5, h6⟩
    obtain ⟨h7, h8⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨mem_inter.2 ⟨h7, ord_subset_Vs_self hlO z (hlO.trans h8 hβ)⟩, h8⟩
  obtain ⟨T, -, hT⟩ := exists_fn _ h1
  have h2 : ∀ l l' i i' d, l ∈ I → l' ∈ I → i ∈ l → i' ∈ l' → Stat d → Pr d (app (app T l) i) →
      Pr d (app (app T l') i') → l ∉ l' := fun l l' i i' d hl hl' hi hi' hd h3 h4 hll' => by
    obtain ⟨-, β, hβ, hb, h5⟩ := (hT l' hl').1 i' hi'
    obtain ⟨-, _, _, _, h6⟩ := (hT l hl).1 i hi
    obtain ⟨Z, hZ⟩ := hd.ne_empty
    have hlJ := ((hI l).1 hl).2.1
    refine hlJ.1.1.isCard.2 _ hlJ.1.2.1 (((h6 d hd h3 Z hZ).2.trans
      (leC_of_subset fun z hz => ?_)).trans (h5 d hd h4 Z hZ).1)
    exact mem_inter.2 ⟨(mem_inter.1 hz).1, hb l hll' hlJ z (mem_inter.1 hz).2⟩
  have h3 : ∀ l l' i i' d, l ∈ I → l' ∈ I → i ∈ l → i' ∈ l' → Stat d → Pr d (app (app T l) i) →
      Pr d (app (app T l') i') → l = l' ∧ i = i' := fun l l' i i' d hl hl' hi hi' hd h3 h4 => by
    obtain rfl : l = l' := by
      rcases (hδO.mem ((hI l).1 hl).1).trichotomy (hδO.mem ((hI l').1 hl').1) with h5 | h5 | h5
      · exact (h2 _ _ _ _ d hl hl' hi hi' hd h3 h4 h5).elim
      · exact h5
      · exact (h2 _ _ _ _ d hl' hl hi' hi hd h4 h3 h5).elim
    exact ⟨rfl, (hT l hl).2 i hi i' hi' d hd h3 h4⟩
  -- the antichain
  let P : V := sep (prod I δ) fun p => psnd p ∈ pfst p
  let A : V := repl P fun p => app (app T (pfst p)) (psnd p)
  have hP : ∀ {l i}, l ∈ I → i ∈ l → app (app T l) i ∈ A := fun {l i} hl hi => (mem_repl).2
    ⟨opair l i, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hl, hδO.trans hi ((hI l).1 hl).1⟩, by simpa⟩,
      by simp⟩
  have hA : ∀ a, a ∈ A → ∃ l i, l ∈ I ∧ i ∈ l ∧ a = app (app T l) i := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 ha
    obtain ⟨h4, h5⟩ := (mem_sep).1 hp
    obtain ⟨l, i, hl, -, rfl⟩ := mem_prod.1 h4
    simp only [pfst_opair, psnd_opair] at h5 ⊢
    exact ⟨l, i, hl, h5, rfl⟩
  refine ⟨A, ⟨fun a ha => ?_, fun a ha b hb hab ⟨d, hd, h4, h5⟩ => ?_⟩, ?_⟩
  · obtain ⟨l, i, hl, hi, rfl⟩ := hA a ha
    exact ((hT l hl).1 i hi).1
  · obtain ⟨l, i, hl, hi, rfl⟩ := hA a ha
    obtain ⟨l', i', hl', hi', rfl⟩ := hA b hb
    obtain ⟨rfl, rfl⟩ := h3 _ _ _ _ d hl hl' hi hi' (mem_tow_none.1 hd).2 h4 h5
    exact hab rfl
  · obtain ⟨μ, hμ, h4, h5⟩ := exists_card A
    refine (leC_of_subset ((hμ.1.mem_or_subset hδO).resolve_left fun h6 => ?_)).trans h5
    obtain ⟨l, hl, hμl⟩ := hcof μ h6
    refine ((hI l).1 hl).2.1.1.1.isCard.2 μ hμl (.trans (leC_of (F := app (app T l))
      (fun i hi => hP hl hi) fun i j hi hj hij => ?_) h4)
    have h7 := (mem_tow_none.1 ((hT l hl).1 i hi).1).2
    exact (hT l hl).2 i hi j hj _ h7 (.refl _) (hij ▸ .refl _)

end Larson2012
