module

public import Larson2012.Sharps.Definability
public import Larson2012.Basic.SetTheory.ElementaryCorrespondence

/-!
# Definability in `L(A)` from finitely many elements of `A` (Section 7)

Let `A` be a set such that the elements of the elements of `A` are elements of `A` or hereditarily
finite.

* `exists_isOD_of_inL`: every element of `L(A)` is ordinal definable from `A` and a finite sequence
  of elements of `A`. This generalizes the fact on `L(ℝ)` that the paper uses.
* `exists_oDLt_least_of_sep`: a class whose intersections with the levels `V_ρ` are sets has a first
  element in the order of the definitions, if it has an ordinal definable element.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A a r s x z : V}

/-- One finite sequence of elements of `A` serves for two. -/
theorem exists_isOD_FinSeq (hr : r ∈ FinSeq A) (hs : s ∈ FinSeq A) :
    ∃ t, t ∈ FinSeq A ∧ IsOD t r ∧ IsOD t s := by
  obtain ⟨u, hu, h1, h2⟩ := exists_merge hr hs
  have key : ∀ {q : V}, q ∈ FinSeq A → (∀ i, i ∈ dom q → ∃ j, j ∈ dom u ∧ app u j = app q i) →
      IsOD u q := fun {q} hq h => by
    obtain ⟨hd, hq⟩ := mem_FinSeq_dom hq
    refine IsOD.of_mem_FinSeq (M := repl (dom u) (app u)) (fun x hx => ?_)
      (mem_FinSeq_of_isFunc hd (hq.isFn.isFunc fun i hi => ?_))
    · obtain ⟨j, hj, rfl⟩ := (mem_repl (by prove_def)).1 hx
      exact .app (.self u) (.ord ((isOrd_of_mem_omega (mem_FinSeq_dom hu).1).mem hj))
    · obtain ⟨j, hj, h3⟩ := h i hi
      exact h3 ▸ mem_repl_of_mem hj (by prove_def)
  exact ⟨u, hu, key hr h1, key hs fun i hi => h2 i hi ((mem_FinSeq_dom hs).2.app_mem hi)⟩

/-- One finite sequence of elements of `A` serves for finitely many sets that are ordinal definable
from `A` and such sequences. -/
theorem exists_isOD_fin : ∀ {k : ℕ} {c : Fin k → V},
    (∀ i, ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) (c i)) →
      ∃ r, r ∈ FinSeq A ∧ ∀ i, IsOD (opair A r) (c i)
  | 0, _, _ => ⟨∅, empty_mem_FinSeq _, fun i => i.elim0⟩
  | k + 1, c, h => by
    obtain ⟨r, hr, h1⟩ := exists_isOD_fin (c := Fin.init c) fun i => h i.castSucc
    obtain ⟨s, hs, h2⟩ := h (Fin.last k)
    obtain ⟨t, ht, h3, h4⟩ := exists_isOD_FinSeq hr hs
    have key : ∀ {q y : V}, IsOD t q → IsOD (opair A q) y → IsOD (opair A t) y := fun hq hy =>
      IsOD.trans (.opair (.of_opair_left (.self A)) (.of_opair_right hq)) hy
    exact ⟨t, ht, Fin.lastCases (key h4 h2) fun i => key h3 (h1 i)⟩

/-- **Every element of `L(A)` is ordinal definable from `A` and a finite sequence of elements of
`A`**, if the elements of the elements of `A` are elements of `A` or hereditarily finite. The proof
is by induction on the levels of `L(A)`: an element of the next level is defined from a formula, the
level and finitely many of its elements. -/
theorem exists_isOD_of_inL (hA : ∀ a, a ∈ A → ∀ x, x ∈ a → x ∈ A ∨ x ∈ Vs (omega : V))
    (h : InL A z) : ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) z := by
  have h0 : ∀ {z : V}, IsOD A z → ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) z := fun h =>
    ⟨∅, empty_mem_FinSeq _, .of_opair_left h⟩
  have hbase : ∀ z, z ∈ tc (upair A A) → ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) z := fun z hz => by
    have h1 : z ∈ upair A A ∪ (A ∪ Vs omega) := tc_subset (fun y hy w hw => ?_)
      (fun w hw => mem_union.2 (.inl hw)) z hz
    · rcases mem_union.1 h1 with h1 | h1
      · rw [mem_upair, or_self] at h1; exact h1 ▸ h0 (.self A)
      · rcases mem_union.1 h1 with h1 | h1
        · have h2 := snoc_mem_FinSeq (empty_mem_FinSeq A) h1
          refine ⟨_, h2, .of_opair_right ?_⟩
          have h3 : IsOD (snoc ∅ z) (app (snoc ∅ z) ∅) := .app (.self _) .empty
          rwa [app_snoc_empty h1] at h3
        · exact h0 (.of_mem_Vs_omega h1)
    · rw [mem_union, mem_union] at hy ⊢
      rcases hy with hy | hy | hy
      · rw [mem_upair, or_self] at hy; exact .inr (.inl (hy ▸ hw))
      · exact .inr (hA y hy w hw)
      · exact .inr (.inr (isTrans_Vs isOrd_omega y hy w hw))
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv A α → ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) z)
    (fun α hα ih z hz => ?_) hα (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hbase z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv A β) fun x => snoc s x ∈ Sat (Lv A β) c := ext fun x => by
      rw [mem_sep]
      exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    have hs' : ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) s :=
      FinSeq_induction_mem (Q := fun s => ∃ r, r ∈ FinSeq A ∧ IsOD (opair A r) s) (h0 .empty)
        (fun s x _ hx ⟨r, hr, h3⟩ => by
          obtain ⟨t, ht, h4⟩ := exists_isOD_fin (c := ![s, x]) fun i => by
            fin_cases i <;> [exact ⟨r, hr, h3⟩; exact ih β hβ x hx]
          exact ⟨t, ht, .op₂ (F := fun _ s x => snoc s x) (by prove_up) (h4 0) (h4 1)⟩) hs
    obtain ⟨r, hr, h3⟩ := hs'
    refine ⟨r, hr, ?_⟩
    rw [h2]
    refine IsOD.of_UT (f := fun _ d =>
      sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
      (c := ![A, β, s, c]) fun i => ?_
    fin_cases i
    · exact .of_opair_left (.self A)
    · exact .ord (hα.mem hβ)
    · exact h3
    · exact .of_mem_Vs_omega hc

/-- **The first element of a class in the order of the definitions.** The class `P` need not be
definable; it suffices that its intersections with the levels `V_ρ` are sets. -/
theorem exists_oDLt_least_of_sep {P : V → Prop} (h : ∃ x : V, P x ∧ IsOD a x)
    (hP : ∀ ρ : V, IsOrd ρ → ∃ S : V, ∀ z : V, z ∈ S ↔ z ∈ Vs ρ ∧ P z) :
    ∃ x : V, P x ∧ IsOD a x ∧ ∀ y : V, P y → ¬ ODLt a y x := by
  obtain ⟨x, hx, α, β, n, hα, hβ, hn, h1⟩ := h
  obtain ⟨S, hS⟩ := hP α hα
  obtain ⟨y, hy, hy', h2⟩ := exists_oDLt_least (S := S) (a := a)
    ⟨x, (hS x).2 ⟨h1.2.1, hx⟩, α, β, n, hα, hβ, hn, h1⟩
  refine ⟨y, ((hS y).1 hy).2, hy', fun z hz h3 => ?_⟩
  obtain ⟨α', β', n', hα', hβ', hn', h4, h5⟩ := h3
  -- the definition of `z` is before the given definition of `x`
  have h6 : LexLt α' β' n' α β n := by
    by_cases hxy : x = y
    · subst hxy; exact h5 _ _ _ hα hβ hn h1
    · obtain ⟨α₁, β₁, n₁, hα₁, hβ₁, hn₁, h7, h8⟩ := h2 x ((hS x).2 ⟨h1.2.1, hx⟩) hxy
      exact (h5 _ _ _ hα₁ hβ₁ hn₁ h7).trans hα hβ (isOrd_of_mem_omega hn) (h8 _ _ _ hα hβ hn h1)
  have h7 : z ∈ S := (hS z).2 ⟨by
    rcases h6 with h6 | ⟨rfl, -⟩
    · exact Vs_mono hα' hα (hα.1 _ h6) _ h4.2.1
    · exact h4.2.1, hz⟩
  have h8 : ODLt a z y := ⟨α', β', n', hα', hβ', hn', h4, h5⟩
  by_cases hzy : z = y
  · subst hzy; exact h8.irrefl
  · exact (h8.trans (h2 z h7 hzy)).irrefl

end Larson2012
