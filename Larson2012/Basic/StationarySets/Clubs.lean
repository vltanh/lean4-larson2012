module

public import Larson2012.Basic.StationarySets.Defs
public import SetModel.Determinacy.RealCodes

/-!
# Clubs and stationary sets: basic facts

Closure under countably many functions, the splitting of a stationary set, and the stationarity of
`P(X)` and `[X]^κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

theorem FinSeq_empty_mem {X : V} : (∅ : V) ∈ FinSeq X := empty_mem_FinSeq X

/-- A closed set is nonempty: it contains the value at the empty sequence. -/
theorem app_empty_mem {f A : V} (h : ClosedSeq f A) : app f ∅ ∈ A := h ∅ (empty_mem_FinSeq A)

theorem ne_empty_of_isFunc {f X : V} (hf : IsFunc f (FinSeq X) X) : X ≠ ∅ :=
  nonempty_iff.2 ⟨_, hf.app_mem (empty_mem_FinSeq X)⟩

theorem closedSeq_self {f X : V} (hf : IsFunc f (FinSeq X) X) : ClosedSeq f X :=
  fun _ hs => hf.app_mem hs

/-- The set of the elements of `S` that are closed under `f`. -/
noncomputable def clubOf (S f : V) : V := sep S (ClosedSeq f)

@[defn] protected theorem DT.clubOf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => clubOf (f c) (g c) := by unfold Larson2012.clubOf; prove_def

@[simp] theorem mem_clubOf {S f A : V} : A ∈ clubOf S f ↔ A ∈ S ∧ ClosedSeq f A := by
  rw [clubOf, mem_sep]

theorem isClubIn_clubOf {S X f : V} (hf : IsFunc f (FinSeq X) X) : IsClubIn S X (clubOf S f) :=
  ⟨f, hf, fun _ => mem_clubOf⟩

/-- Stationarity in terms of functions. -/
theorem isStatIn_iff {S X a : V} : IsStatIn S X a ↔ X ≠ ∅ ∧ a ⊆ power X ∧
    ∀ f, IsFunc f (FinSeq X) X → ∃ A, A ∈ a ∧ A ∈ S ∧ ClosedSeq f A := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h f hf => ?_, fun h c hc => ?_⟩
  · obtain ⟨A, h1, h2⟩ := h _ (isClubIn_clubOf hf)
    exact ⟨A, h1, mem_clubOf.1 h2⟩
  · obtain ⟨f, hf, h1⟩ := hc
    obtain ⟨A, h2, h3⟩ := h f hf
    exact ⟨A, h2, (h1 A).2 h3⟩

theorem stat_iff {a : V} : Stat a ↔ sUnion a ≠ ∅ ∧
    ∀ f, IsFunc f (FinSeq (sUnion a)) (sUnion a) → ∃ A, A ∈ a ∧ ClosedSeq f A := by
  rw [Stat, isStatIn_iff]
  refine and_congr_right fun _ => ⟨fun h f hf => ?_, fun h => ⟨fun A hA => ?_, fun f hf => ?_⟩⟩
  · obtain ⟨A, h1, -, h2⟩ := h.2 f hf
    exact ⟨A, h1, h2⟩
  · exact mem_power.2 (subset_sUnion hA)
  · obtain ⟨A, h1, h2⟩ := h f hf
    exact ⟨A, h1, mem_power.2 (subset_sUnion h1), h2⟩

end ZF

section ZFC

variable [IsZFC V]

/-- Closure under countably many functions is closure under one. -/
theorem exists_closedSeq_all {X : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ i, i ∈ (omega : V) → IsFunc (F i) (FinSeq X) X) : ∃ g, IsFunc g (FinSeq X) X ∧
      ∀ A, A ⊆ X → ClosedSeq g A → ∀ i, i ∈ (omega : V) → ClosedSeq (F i) A := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun s y => y ∈ X ∧ ∀ i m, i ∈ (omega : V) →
    m ∈ (omega : V) → dom s = pr i m → y = app (F i) (rst s m)) (FinSeq X) fun s hs => by
      by_cases h2 : ∃ i m, i ∈ (omega : V) ∧ m ∈ (omega : V) ∧ dom s = pr i m
      · obtain ⟨i, m, hi, hm, h2⟩ := h2
        obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
        have h3 : m ⊆ k := by
          rw [← hs.dom_eq, h2]
          exact (isOrd_of_mem_omega (pr_mem hi hm)).1 _ (mem_pr hi hm).2
        refine ⟨app (F i) (rst s m), (h i hi).app_mem (mem_FinSeq.2 ⟨m, hm, hs.rst h3⟩),
          fun i' m' hi' hm' h4 => ?_⟩
        obtain ⟨rfl, rfl⟩ := pr_inj hi hm hi' hm' (h2.symm.trans h4)
        rfl
      · exact ⟨app (F ∅) ∅, (h ∅ empty_mem_omega).app_mem (empty_mem_FinSeq X),
          fun i m hi hm h3 => (h2 ⟨i, m, hi, hm, h3⟩).elim⟩
  refine ⟨g, hg.isFunc fun s hs => (h1 s hs).1, fun A hA hcl i hi s hs => ?_⟩
  -- a sequence of length `pr i m` that extends `s`
  obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
  have h2 := app_empty_mem hcl
  obtain ⟨t, ht, h3⟩ := exists_fn (R := fun l y => y ∈ A ∧ (l ∈ m → y = app s l)) (pr i m)
    fun l _ => by
      by_cases hl : l ∈ m
      · exact ⟨app s l, hs.app_mem hl, fun _ => rfl⟩
      · exact ⟨_, h2, fun h => (hl h).elim⟩
  have h4 : IsFunc t (pr i m) A := ht.isFunc fun l hl => (h3 l hl).1
  have h5 : m ⊆ pr i m := (isOrd_of_mem_omega (pr_mem hi hm)).1 _ (mem_pr hi hm).2
  have h6 : t ∈ FinSeq A := mem_FinSeq.2 ⟨_, pr_mem hi hm, h4⟩
  have h7 : rst t m = s := (h4.rst h5).ext hs fun l hl => by
    rw [h4.app_rst h5 hl]; exact (h3 l (h5 l hl)).2 hl
  have h8 := (h1 t (FinSeq_subset hA t h6)).2 i m hi hm h4.dom_eq
  rw [← h7, ← h8]
  exact hcl t h6

/-- Closure under two functions is closure under one. -/
theorem exists_closedSeq_and {X f g : V} (hf : IsFunc f (FinSeq X) X)
    (hg : IsFunc g (FinSeq X) X) : ∃ h, IsFunc h (FinSeq X) X ∧
      ∀ A, A ⊆ X → ClosedSeq h A → ClosedSeq f A ∧ ClosedSeq g A := by
  obtain ⟨F, hF, h1⟩ := exists_fn (R := fun i y => (i = ∅ → y = f) ∧ (i ≠ ∅ → y = g)) (omega : V)
    fun i _ => by
      by_cases h : i = ∅
      · exact ⟨f, fun _ => rfl, fun h' => (h' h).elim⟩
      · exact ⟨g, fun h' => (h h').elim, fun _ => rfl⟩
  obtain ⟨h, hh, h2⟩ := exists_closedSeq_all (X := X) (F := app F) (by prove_def) fun i hi => by
    by_cases h : i = ∅
    · rw [(h1 i hi).1 h]; exact hf
    · rw [(h1 i hi).2 h]; exact hg
  refine ⟨h, hh, fun A hA hcl => ?_⟩
  have h3 := h2 A hA hcl ∅ empty_mem_omega
  have h4 := h2 A hA hcl (succ ∅) (succ_mem_omega empty_mem_omega)
  rw [(h1 _ empty_mem_omega).1 rfl] at h3
  rw [(h1 _ (succ_mem_omega empty_mem_omega)).2 (succ_ne_empty _)] at h4
  exact ⟨h3, h4⟩

/-- `[X]^κ` contains sets that are closed under a given function and contain a given set of size at
most `κ`, for an infinite cardinal `κ ≤ |X|`. -/
theorem exists_closedSeq_pkEq {f X A κ : V} (hf : IsFunc f (FinSeq X) X) (hA : A ⊆ X)
    (hκ : IsOrd κ) (hω : omega ⊆ κ) (h : A ≼ᶜ κ) (hX : κ ≼ᶜ X) :
    ∃ B, A ⊆ B ∧ B ∈ pkEq X κ ∧ ClosedSeq f B := by
  obtain ⟨i, hi, hinj⟩ := hX
  have h1 : κ ≼ᶜ repl κ (app i) := leC_of (F := app i)
    (fun a ha => (mem_repl (by prove_def)).2 ⟨a, ha, rfl⟩) hinj
  obtain ⟨B, h2, h3, h4, h5⟩ := exists_closedSeq hf (A := A ∪ repl κ (app i)) (fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact hA z hz
    · obtain ⟨a, ha, rfl⟩ := (mem_repl (by prove_def)).1 hz
      exact hi.app_mem ha) hκ hω (union_leC_ord hκ hω h (repl_leC _))
  exact ⟨B, fun z hz => h2 z (mem_union.2 (.inl hz)), mem_pkEq.2 ⟨h3, h5,
    h1.trans (leC_of_subset fun z hz => h2 z (mem_union.2 (.inr hz)))⟩, h4⟩

/-- If a part of a stationary set is not stationary with the same union, then a function on the
union has no closed set in this part. -/
theorem exists_avoid_seq {a : V} (h0 : sUnion a ≠ ∅) {E : V → Prop}
    (hE : DP fun c : Fin 1 → V => E (c 0))
    (h : ¬ (Stat (sep a E) ∧ sUnion (sep a E) = sUnion a)) :
    ∃ f, IsFunc f (FinSeq (sUnion a)) (sUnion a) ∧ ∀ A, A ∈ a → E A → ¬ ClosedSeq f A := by
  have hmem : ∀ x, x ∈ sep a E ↔ x ∈ a ∧ E x := fun x => mem_sep hE
  by_cases hU : sUnion (sep a E) = sUnion a
  · have h1 : ¬ Stat (sep a E) := fun h' => h ⟨h', hU⟩
    rw [stat_iff, hU] at h1
    push Not at h1
    obtain ⟨f, hf, h1⟩ := h1 h0
    exact ⟨f, hf, fun A hA hEA => h1 A ((hmem A).2 ⟨hA, hEA⟩)⟩
  · have h1 : ∃ z, z ∈ sUnion a ∧ z ∉ sUnion (sep a E) := by
      by_contra hcon
      push Not at hcon
      refine hU (Subset.antisymm (fun z hz => ?_) hcon)
      obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 hz
      exact mem_sUnion.2 ⟨x, ((hmem x).1 hx).1, hzx⟩
    obtain ⟨z, hz, hz'⟩ := h1
    refine ⟨lam (FinSeq (sUnion a)) fun _ => z, (isFn_lam _).isFunc fun s hs => ?_,
      fun A hA hEA hcl => hz' (mem_sUnion.2 ⟨A, (hmem A).2 ⟨hA, hEA⟩, ?_⟩)⟩
    · rw [app_lam hs]; exact hz
    · have h2 := app_empty_mem hcl
      rwa [app_lam (empty_mem_FinSeq _)] at h2

/-- If a stationary set is split in two parts, one of them is stationary with the same union. -/
theorem Stat.split {a : V} (h : Stat a) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    (Stat (sep a D) ∧ sUnion (sep a D) = sUnion a) ∨
      (Stat (sep a fun x => ¬ D x) ∧ sUnion (sep a fun x => ¬ D x) = sUnion a) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h0, h⟩ := stat_iff.1 h
  obtain ⟨f, hf, h1⟩ := exists_avoid_seq h0 hD hcon.1
  obtain ⟨g, hg, h2⟩ := exists_avoid_seq h0 hD.not hcon.2
  obtain ⟨k, hk, h3⟩ := exists_closedSeq_and hf hg
  obtain ⟨A, hA, hcl⟩ := h k hk
  obtain ⟨h4, h5⟩ := h3 A (subset_sUnion hA) hcl
  by_cases hDA : D A
  · exact h1 A hA hDA h4
  · exact h2 A hA hDA h5

end ZFC

end Larson2012
