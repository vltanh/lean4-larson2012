module

public import Larson2012.Basic.SetTheory.RegularityProperties
public import Larson2012.External.Solovay.MeasureTrees

/-!
# Outer measure and trees

If the complement of each level of a tree `T` has a small measure, then the set of the `x ∈ 2^ω`
that are not branches of `T` has a small outer measure (`outLe_of_full`): the measure of `T` is
nearly attained on the levels `h_i` of a fast sequence, so that the sequences that leave `T` between
the levels `h_i` and `h_{i+1}` have a measure that decreases fast.

The space `2^ω` itself does not have a small outer measure (`not_outLe_cantor`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The complement of a tree with large levels has a small outer measure.** -/
theorem outLe_of_full {T k B : V} (hk : k ∈ (omega : V)) (hT : IsTr T)
    (h : Full T (prod (pw (succ ∅)) (pw k)))
    (hB : ∀ x, x ∈ B → IsFunc x omega (succ (succ ∅)) ∧ ∃ n, n ∈ (omega : V) ∧ rst x n ∉ T) :
    OutLe k B := by
  have h1 : ∀ i, i ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧
      Stab T (prod (pw (succ (succ i))) (pw k)) m := fun i hi =>
    exists_stab hT ((isFin_pw (succ_mem_omega (succ_mem_omega hi))).prod (isFin_pw hk))
      (opair_mem_prod.2 ⟨zero_mem_pw _, zero_mem_pw _⟩)
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun i m => m ∈ (omega : V) ∧
    Stab T (prod (pw (succ (succ i))) (pw k)) m) omega h1
  obtain ⟨M, hM, h3⟩ := exists_mono_bound fun i hi => (h2 i hi).1
  let S : V := lam omega fun j => sep (pw (app M j)) fun s => s ∉ T ∧
    ∀ i, i ∈ (omega : V) → j = succ i → rst s (app M i) ∈ T
  have hS : ∀ {j}, j ∈ (omega : V) → ∀ s, s ∈ app S j ↔ s ∈ pw (app M j) ∧ s ∉ T ∧
      ∀ i, i ∈ (omega : V) → j = succ i → rst s (app M i) ∈ T := fun hj s => by
    rw [show app S _ = _ from app_lam hj]; exact mem_sep
  refine ⟨M, S, hM, isFn_lam omega, fun j hj => ⟨fun s hs => ((hS hj s).1 hs).1, ?_⟩,
    fun x hx => ?_⟩
  · rcases omega_cases hj with rfl | ⟨i, hi, rfl⟩
    · refine LeC.trans (leC_of_subset fun z hz => ?_) (h _ (hM.app_mem hj))
      obtain ⟨s, y, hs, hy, rfl⟩ := mem_prod.1 hz
      obtain ⟨h4, h5, -⟩ := (hS hj s).1 hs
      exact opair_mem_prod.2 ⟨mem_sdiff.2 ⟨h4, h5⟩, hy⟩
    · refine LeC.trans (leC_of_subset fun z hz => ?_) (((h2 i hi).2.mono hT (h2 i hi).1 (h3 i hi).1)
        _ (hM.app_mem hj) (h3 i hi).2.2)
      obtain ⟨s, y, hs, hy, rfl⟩ := mem_prod.1 hz
      obtain ⟨h4, h5, h6⟩ := (hS hj s).1 hs
      exact opair_mem_prod.2 ⟨(mem_sep).2 ⟨h4, h6 i hi rfl, h5⟩, hy⟩
  · obtain ⟨hx, n, hn, h4⟩ := hB x hx
    have hr : ∀ {m}, m ∈ (omega : V) → rst x (app M m) ∈ pw (app M m) := fun hm =>
      mem_pw.2 (hx.rst (mem_omega_subset (hM.app_mem hm)))
    have h5 : rst x (app M n) ∉ T := fun h5 => h4 (by
      have := hT.2 _ h5 n hn; rwa [rst_rst (h3 n hn).2.1] at this)
    suffices h6 : ∃ i, i ∈ (omega : V) ∧ rst x (app M i) ∈ app S i by
      obtain ⟨i, hi, h6⟩ := h6
      exact ⟨i, hi, (mem_sep).2 ⟨mem_funcs.2 hx, h6⟩⟩
    refine omega_induction (P := fun j => rst x (app M j) ∉ T →
      ∃ i, i ∈ (omega : V) ∧ rst x (app M i) ∈ app S i) (by prove_def) (fun h6 => ?_)
      (fun j hj ih h6 => ?_) hn h5
    · refine ⟨∅, empty_mem_omega, (hS empty_mem_omega _).2 ⟨hr empty_mem_omega, h6,
        fun i _ h => ?_⟩⟩
      exact (notMem_empty i (h ▸ mem_succ.2 (.inr rfl))).elim
    · by_cases h7 : rst x (app M j) ∈ T
      · refine ⟨succ j, succ_mem_omega hj, (hS (succ_mem_omega hj) _).2 ⟨hr (succ_mem_omega hj), h6,
          fun i _ h => ?_⟩⟩
        rw [← succ_inj h, rst_rst (h3 j hj).2.2]; exact h7
      · exact ih h7

/-! ### The measure of the space -/

/-- The measure of `2^ω` is not at most `1/2`: the outer measure given by `OutLe` is not trivial. -/
theorem not_outLe_cantor : ¬ OutLe (succ ∅) (cantor V) := by
  rintro ⟨M, S, hM, -, hS, h⟩
  obtain ⟨x, hx, h1⟩ := exists_avoid hM hS
  obtain ⟨i, hi, h2⟩ := h x (mem_funcs.2 hx)
  exact h1 i hi ((mem_sep).1 h2).2

end Larson2012
