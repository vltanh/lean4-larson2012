module

public import Larson2012.External.Solovay.MeasureTrees
import Larson2012.External.Solovay.LevelMeasure

/-!
# Dense sets of trees of positive measure

A tree `T` of finite sequences of `0` and `1` has positive measure if each of its levels has a
measure of at least `2^{-j}`, for some `j < ω`. If a tree of positive measure is contained in the
union of two trees, then one of the two has positive measure (`exists_thick_of_subset_union`). Let
`D` be a set of trees that is dense below the trees of positive measure. Then for each `k < ω` the
union of finitely many members of `D` has levels whose complements have a measure of at most
`2^{-k}` (`exists_fins_full`). This is the countable chain condition of random forcing in a
quantitative form.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- A tree `T` of finite sequences of `0` and `1` that has positive measure. -/
def PosTr (T : V) : Prop := IsTr T ∧ ∃ j, j ∈ (omega : V) ∧ Thick T (pw j)

@[defn] protected theorem DP.posTr {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => PosTr (f c) := by unfold Larson2012.PosTr; prove_def

theorem IsTr.union {T T' : V} (h : IsTr T) (h' : IsTr T') : IsTr (T ∪ T') :=
  ⟨fun s hs => (mem_union.1 hs).elim (h.1 s) (h'.1 s), fun s hs m hm => mem_union.2
    ((mem_union.1 hs).imp (fun hs => h.2 s hs m hm) fun hs => h'.2 s hs m hm)⟩

theorem IsTr.inter {T T' : V} (h : IsTr T) (h' : IsTr T') : IsTr (T ∩ T') :=
  ⟨fun s hs => h.1 s (mem_inter.1 hs).1, fun s hs m hm => mem_inter.2
    ⟨h.2 s (mem_inter.1 hs).1 m hm, h'.2 s (mem_inter.1 hs).2 m hm⟩⟩

theorem isTr_sUnion {F : V} (h : ∀ T, T ∈ F → IsTr T) : IsTr (sUnion F) :=
  ⟨fun s hs => by obtain ⟨T, hT, hs⟩ := mem_sUnion.1 hs; exact (h T hT).1 s hs, fun s hs m hm => by
    obtain ⟨T, hT, hs⟩ := mem_sUnion.1 hs
    exact mem_sUnion.2 ⟨T, hT, (h T hT).2 s hs m hm⟩⟩

/-- If a tree of positive measure is contained in the union of two trees, then one of them has
positive measure. -/
theorem thick_or_thick {R R₀ R₁ j : V} (h₀ : IsTr R₀) (h₁ : IsTr R₁) (hj : j ∈ (omega : V))
    (h : Thick R (pw j)) (hR : R ⊆ R₀ ∪ R₁) :
    Thick R₀ (pw (succ j)) ∨ Thick R₁ (pw (succ j)) := by
  obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
  by_contra hcon
  obtain ⟨h2, h3⟩ := not_or.1 hcon
  unfold Thick at h2 h3
  push Not at h2 h3
  obtain ⟨n₀, hn₀, h2⟩ := h2
  obtain ⟨n₁, hn₁, h3⟩ := h3
  have hj' := succ_mem_omega hj
  rw [thick_iff hc (isFin_pw hj') (hc.pw_pos hj') hn₀, not_le, hc.pw_succ hj] at h2
  rw [thick_iff hc (isFin_pw hj') (hc.pw_pos hj') hn₁, not_le, hc.pw_succ hj] at h3
  have hm := isOrd_omega.union_mem hn₀ hn₁
  have h4 := mu_anti hc h₀ hn₀ hm fun z hz => mem_union.2 (.inl hz)
  have h5 := mu_anti hc h₁ hn₁ hm fun z hz => mem_union.2 (.inr hz)
  have h6 := mu_mono hc hR hm
  have h7 := mu_union hc (T := R₀) (T' := R₁) hm
  have h8 := mu_nonneg hc (T := R₀ ∩ R₁) hm
  have h9 := (thick_iff hc (isFin_pw hj) (hc.pw_pos hj) hm).1 (h _ hm)
  have h10 : 1 / c (pw j) = 1 / (2 * c (pw j)) + 1 / (2 * c (pw j)) := by
    have := (hc.pw_pos hj).ne'
    field_simp; norm_num
  linarith

/-- **Splitting along a tree.** A tree `S` of positive measure meets a given tree `T` in a tree of
positive measure, or it contains a tree of positive measure that is disjoint from `T` on some
level. -/
theorem PosTr.inter_or {S T : V} (hS : PosTr S) (hT : IsTr T) : PosTr (S ∩ T) ∨
    ∃ S', PosTr S' ∧ S' ⊆ S ∧ ∃ n, n ∈ (omega : V) ∧ ∀ s, s ∈ S' → s ∈ pw n → s ∉ T := by
  obtain ⟨hS, j, hj, h⟩ := hS
  by_cases h1 : Thick (S ∩ T) (pw (succ j))
  · exact .inl ⟨hS.inter hT, _, succ_mem_omega hj, h1⟩
  have h1' := h1
  unfold Thick at h1'
  push Not at h1'
  obtain ⟨n, hn, h2⟩ := h1'
  have h3 := hS.sep_rst (n := n) (Q := fun s => s ∈ T) (by prove_def)
  have h4 := hS.sep_rst (n := n) (Q := fun s => s ∉ T) (by prove_def)
  have hr : ∀ {s}, s ∈ pw n → rst s n = s := fun hs => by
    have := (mem_pw.1 hs).rst_self; exact this
  refine .inr ⟨_, ⟨h4, _, succ_mem_omega hj, (thick_or_thick h3 h4 hj h fun s hs => ?_).resolve_left
    fun h5 => h2 (LeC.trans (h5 n hn) (leC_of_subset (prod_mono (fun s hs => ?_)
      (Subset.refl _))))⟩, fun s hs => ((mem_sep).1 hs).1, n, hn, fun s hs hs' => ?_⟩
  · by_cases h5 : rst s n ∈ T
    · exact mem_union.2 (.inl ((mem_sep).2 ⟨hs, fun _ => h5⟩))
    · exact mem_union.2 (.inr ((mem_sep).2 ⟨hs, fun _ => h5⟩))
  · obtain ⟨h5, h6⟩ := mem_lev.1 hs
    obtain ⟨h5, h7⟩ := (mem_sep).1 h5
    have h8 := h7 (by rw [(mem_pw.1 h6).dom_eq]; exact Subset.refl n)
    rw [hr h6] at h8
    exact mem_lev.2 ⟨mem_inter.2 ⟨h5, h8⟩, h6⟩
  · have h8 := ((mem_sep).1 hs).2 (by rw [(mem_pw.1 hs').dom_eq]; exact Subset.refl n)
    rwa [hr hs'] at h8

/-- A tree of positive measure contains a tree of positive measure with only one node on a given
level. -/
theorem PosTr.exists_single {S n : V} (hS : PosTr S) (hn : n ∈ (omega : V)) :
    ∃ S', PosTr S' ∧ S' ⊆ S ∧ ∀ s, s ∈ S' → s ∈ pw n → ∀ t, t ∈ S' → t ∈ pw n → s = t := by
  refine omega_induction (P := fun n => ∃ S', PosTr S' ∧ S' ⊆ S ∧
    ∀ s, s ∈ S' → s ∈ pw n → ∀ t, t ∈ S' → t ∈ pw n → s = t) (by prove_def) ?_ ?_ hn
  · refine ⟨S, hS, Subset.refl S, fun s _ hs t _ ht => ?_⟩
    rw [pw_zero, mem_upair, or_self] at hs ht
    rw [hs, ht]
  · rintro n hn ⟨S', ⟨hS', j, hj, h⟩, h1, h2⟩
    have hnn : n ∈ succ n := mem_succ.2 (.inr rfl)
    have hsub : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
    have h3 : ∀ a, IsTr (sep S' fun s => succ n ⊆ dom s → app (rst s (succ n)) n = a) := fun a =>
      hS'.sep_rst (Q := fun s => app s n = a) (by prove_def)
    have h4 : ∃ a, Thick (sep S' fun s => succ n ⊆ dom s → app (rst s (succ n)) n = a)
        (pw (succ j)) := by
      refine (thick_or_thick (h3 ∅) (h3 (succ ∅)) hj h fun s hs => ?_).elim (fun h => ⟨_, h⟩)
        fun h => ⟨_, h⟩
      by_cases hd : succ n ⊆ dom s
      · have hs' := (mem_FinSeq_dom (hS'.1 s hs)).2.rst hd
        exact mem_union.2 ((mem_two.1 (hs'.app_mem hnn)).imp
          (fun h => (mem_sep).2 ⟨hs, fun _ => h⟩) fun h => (mem_sep).2 ⟨hs, fun _ => h⟩)
      · exact mem_union.2 (.inl ((mem_sep).2 ⟨hs, fun h => (hd h).elim⟩))
    obtain ⟨a, h4⟩ := h4
    refine ⟨_, ⟨h3 a, _, succ_mem_omega hj, h4⟩, fun s hs => h1 s ((mem_sep).1 hs).1,
      fun s hs hs' t ht ht' => ?_⟩
    obtain ⟨h5, h6⟩ := (mem_sep).1 hs
    obtain ⟨h7, h8⟩ := (mem_sep).1 ht
    have hsF := mem_pw.1 hs'
    have htF := mem_pw.1 ht'
    have h9 := h2 _ (hS'.2 s h5 n hn) (rst_mem_pw hs' hsub) _ (hS'.2 t h7 n hn)
      (rst_mem_pw ht' hsub)
    refine hsF.ext htF fun i hi => ?_
    rcases mem_succ.1 hi with hi | rfl
    · rw [← hsF.app_rst hsub hi, h9, htF.app_rst hsub hi]
    · have h10 := h6 (by rw [hsF.dom_eq]; exact Subset.refl _)
      have h11 := h8 (by rw [htF.dom_eq]; exact Subset.refl _)
      rw [hsF.app_rst (Subset.refl _) hnn] at h10
      rw [htF.app_rst (Subset.refl _) hnn] at h11
      rw [h10, h11]

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Exhaustion.** Let `D` be a set of trees such that every tree of positive measure contains a
tree of positive measure that belongs to `D`. Then the union of finitely many members of `D` has
nearly the full measure. -/
theorem exists_fins_full {D k : V} (hD : ∀ T, T ∈ D → IsTr T)
    (hdense : ∀ T, PosTr T → ∃ T', T' ∈ D ∧ T' ⊆ T ∧ PosTr T') (hk : k ∈ (omega : V)) :
    ∃ F, F ∈ fins D ∧ Full (sUnion F) (pw k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
  let 𝓕 : V := repl (fins D) sUnion
  have h𝓕 : ∀ S, S ∈ 𝓕 ↔ ∃ F, F ∈ fins D ∧ S = sUnion F := fun S => by
    rw [mem_repl]
  have hun : ∀ {S S'}, S ∈ 𝓕 → S' ∈ 𝓕 → S ∪ S' ∈ 𝓕 := fun hS hS' => by
    obtain ⟨F, hF, rfl⟩ := (h𝓕 _).1 hS
    obtain ⟨F', hF', rfl⟩ := (h𝓕 _).1 hS'
    refine (h𝓕 _).2 ⟨F ∪ F', union_mem_fins hF hF', SetModel.ext fun z => ?_⟩
    simp only [mem_union, mem_sUnion]
    constructor
    · rintro (⟨T, h1, h2⟩ | ⟨T, h1, h2⟩) <;> [exact ⟨T, .inl h1, h2⟩; exact ⟨T, .inr h1, h2⟩]
    · rintro ⟨T, h1 | h1, h2⟩ <;> [exact .inl ⟨T, h1, h2⟩; exact .inr ⟨T, h1, h2⟩]
  have h𝓕T : ∀ {S}, S ∈ 𝓕 → IsTr S := fun hS => by
    obtain ⟨F, hF, rfl⟩ := (h𝓕 _).1 hS
    exact isTr_sUnion fun T hT => hD T ((mem_fins.1 hF).1 T hT)
  -- the numbers `η_i`
  have hk1 := succ_mem_omega hk
  have hk2 := succ_mem_omega hk1
  let b : V := pw (succ (succ k))
  let a : V → V := fun i => prod (pw (succ i)) b
  have ha : ∀ {i}, i ∈ (omega : V) → IsFin (a i) := fun hi =>
    (isFin_pw (succ_mem_omega hi)).prod (isFin_pw hk2)
  have hca : ∀ {i}, i ∈ (omega : V) → c (a i) = 2 * c (pw i) * (4 * c (pw k)) := fun hi => by
    rw [hc.prod (isFin_pw (succ_mem_omega hi)) (isFin_pw hk2), hc.pw_succ hi, hc.pw_succ hk1,
      hc.pw_succ hk]; ring
  have hPk := hc.pw_pos hk
  have ha' : ∀ {i}, i ∈ (omega : V) → 0 < c (a i) := fun hi => by
    rw [hca hi]; have := hc.pw_pos hi; positivity
  -- trees of nearly the greatest measure
  obtain ⟨p, -, hp⟩ := exists_fn (R := fun i p => Best 𝓕 (prod (pw (succ i)) b) (pfst p) (psnd p))
    omega fun i hi => by
      obtain ⟨S, q, h1⟩ := exists_best (𝓕 := 𝓕) (ha hi)
        (opair_mem_prod.2 ⟨zero_mem_pw _, zero_mem_pw _⟩)
        ((h𝓕 _).2 ⟨∅, empty_mem_fins D, rfl⟩)
      exact ⟨opair S q, by rw [pfst_opair, psnd_opair]; exact h1⟩
  let S : V → V := fun i => pfst (app p i)
  let r : V → K := fun i => c (psnd (app p i)) / c (a i)
  have hS𝓕 : ∀ {i}, i ∈ (omega : V) → S i ∈ 𝓕 := fun hi => (hp _ hi).1
  have hS : ∀ {i}, i ∈ (omega : V) → IsTr (S i) := fun hi => h𝓕T (hS𝓕 hi)
  have hr : ∀ {i n}, i ∈ (omega : V) → n ∈ (omega : V) → r i ≤ mu c (S i) n := fun hi hn =>
    (mul_leC_iff hc (hp _ hi).2.1 (ha hi) (ha' hi) hn).1 ((hp _ hi).2.2.1 _ hn)
  have hr' : ∀ {i n S'}, i ∈ (omega : V) → n ∈ (omega : V) →
      (¬ prod (succ (psnd (app p i))) (pw n) ≼ᶜ prod (lev S' n) (a i) ↔
        mu c S' n < r i + 1 / c (a i)) := fun hi hn => by
    rw [mul_leC_iff hc (succ_mem_omega (hp _ hi).2.1) (ha hi) (ha' hi) hn, count_succ hc
      (hp _ hi).2.1, not_le, add_div]
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun i n => n ∈ (omega : V) ∧
    ¬ prod (succ (psnd (app p i))) (pw n) ≼ᶜ prod (lev (pfst (app p i) ∪ pfst (app p (succ i))) n)
      (prod (pw (succ i)) b)) omega fun i hi =>
    (hp i hi).2.2.2 _ (hun (hS𝓕 hi) (hS𝓕 (succ_mem_omega hi)))
  obtain ⟨h, hh, h1⟩ := exists_mono_bound fun i hi => (hg i hi).1
  have hU : ∀ {i m}, i ∈ (omega : V) → m ∈ (omega : V) → app h i ⊆ m →
      mu c (S i ∪ S (succ i)) m < r i + 1 / c (a i) := fun {i m} hi hm h2 =>
    (mu_anti hc ((hS hi).union (hS (succ_mem_omega hi))) (hg i hi).1 hm
      (Subset.trans (h1 i hi).1 h2)).trans_lt ((hr' hi (hg i hi).1).1 (hg i hi).2)
  -- the tree of the sequences that avoid all these trees
  let T : V := sep (FinSeq (succ (succ ∅))) fun s => ∀ i, i ∈ (omega : V) → app h i ⊆ dom s →
    rst s (app h i) ∉ pfst (app p i)
  have hT : ∀ s, s ∈ T ↔ s ∈ FinSeq (succ (succ ∅)) ∧ ∀ i, i ∈ (omega : V) → app h i ⊆ dom s →
    rst s (app h i) ∉ S i := fun s => mem_sep
  have hTr : IsTr T := by
    refine ⟨fun s hs => ((hT s).1 hs).1, fun s hs m hm => ?_⟩
    obtain ⟨h2, h3⟩ := (hT s).1 hs
    have h4 : dom (rst s m) ⊆ dom s := fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz; exact mem_dom.2 ⟨y, (mem_rst_iff.1 hy).1⟩
    have h5 : dom (rst s m) ⊆ m := fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz; exact (opair_mem_rst.1 hy).2
    refine (hT _).2 ⟨rst_mem_FinSeq_of_mem_omega h2 hm, fun i hi h6 => ?_⟩
    rw [rst_rst (Subset.trans h6 h5)]
    exact h3 i hi (Subset.trans h6 h4)
  -- the measure of the complement of `T`
  have hTk : Thick T (pw (succ k)) := fun N hN => by
    let X : V := lam omega fun i => sep (pw N) fun s => app h (succ i) ⊆ N ∧
      rst s (app h (succ i)) ∈ pfst (app p (succ i)) ∧
        rst s (app h (succ i)) ∉ pfst (app p i)
    have hX : ∀ {i}, i ∈ (omega : V) → ∀ s, s ∈ app X i ↔ s ∈ pw N ∧ app h (succ i) ⊆ N ∧
        rst s (app h (succ i)) ∈ S (succ i) ∧ rst s (app h (succ i)) ∉ S i := fun hi s => by
      rw [show app X _ = _ from app_lam hi]; exact mem_sep
    have hXN : ∀ {i}, i ∈ (omega : V) → app X i ⊆ pw N := fun hi s hs => ((hX hi s).1 hs).1
    have hXs : ∀ i, i ∈ (omega : V) →
        prod (app X i) (prod (pw (succ i)) b) ≼ᶜ pw N := fun i hi => by
      refine (small_iff hc (ha hi) (ha' hi) hN (hXN hi)).2 ?_
      have hi' := succ_mem_omega hi
      have hm := hh.app_mem hi'
      by_cases h2 : app h (succ i) ⊆ N
      · let Y : V := lev (S i ∪ S (succ i)) (app h (succ i)) \ lev (S i) (app h (succ i))
        have hY : app X i ⊆ lift Y (app h (succ i)) N := fun s hs => by
          obtain ⟨h3, -, h4, h5⟩ := (hX hi s).1 hs
          have h6 := rst_mem_pw h3 h2
          exact mem_lift.2 ⟨h3, mem_sdiff.2 ⟨mem_lev.2 ⟨mem_union.2 (.inr h4), h6⟩,
            fun h7 => h5 (mem_lev.1 h7).1⟩⟩
        have h3 := hc.lift (s := Y) (fun s hs => lev_subset s (mem_sdiff.1 hs).1) h2 hm hN
        have h4 := div_le_div_of_nonneg_right (hc.mono ((isFin_pw hN).subset lift_subset) hY)
          (hc.pw_pos hN).le
        have h5 := hc.add_sdiff (isFin_lev (T := S i ∪ S (succ i)) hm) (s := lev (S i) _)
          fun s hs => mem_lev.2 ⟨mem_union.2 (.inl (mem_lev.1 hs).1), (mem_lev.1 hs).2⟩
        have h6 := hU hi hm (h1 i hi).2.2
        have h7 := hr hi hm
        rw [mu, ← h5, add_div] at h6
        rw [mu] at h7
        linarith
      · rw [show app X i = ∅ from SetModel.ext fun s => ⟨fun hs => (h2 ((hX hi s).1 hs).2.1).elim,
          fun hs => (notMem_empty s hs).elim⟩, hc.empty, zero_div]
        exact (div_pos one_pos (ha' hi)).le
    have h0 : (∅ : V) ∈ omega := empty_mem_omega
    have h2 := union_small hc (isFin_pw hk2) (hc.pw_pos hk2) hN hN (X := X) fun i hi =>
      ⟨hXN (mem_omega_subset hN i hi), hXs i (mem_omega_subset hN i hi)⟩
    let Y : V := sep (pw N) fun s => app h ∅ ⊆ N ∧ rst s (app h ∅) ∈ pfst (app p ∅)
    have hY : ∀ s, s ∈ Y ↔ s ∈ pw N ∧ app h ∅ ⊆ N ∧ rst s (app h ∅) ∈ S ∅ := fun s => mem_sep
    have hYN : Y ⊆ pw N := fun s hs => ((hY s).1 hs).1
    have h3 : c Y / c (pw N) ≤ r ∅ + 1 / c (a ∅) := by
      have hm := hh.app_mem h0
      have h4 := (mu_mono hc (T := S ∅) (T' := S ∅ ∪ S (succ ∅)) (fun z hz => mem_union.2 (.inl hz))
        hm).trans (hU h0 hm (Subset.refl _)).le
      refine le_trans ?_ h4
      by_cases h5 : app h ∅ ⊆ N
      · have h6 := hc.lift (s := lev (S ∅) (app h ∅)) lev_subset h5 hm hN
        rw [mu, ← h6]
        refine div_le_div_of_nonneg_right (hc.mono ((isFin_pw hN).subset lift_subset)
          fun s hs => ?_) (hc.pw_pos hN).le
        obtain ⟨h7, -, h8⟩ := (hY s).1 hs
        exact mem_lift.2 ⟨h7, mem_lev.2 ⟨h8, rst_mem_pw h7 h5⟩⟩
      · rw [show Y = ∅ from SetModel.ext fun s => ⟨fun hs => (h5 ((hY s).1 hs).2.1).elim,
          fun hs => (notMem_empty s hs).elim⟩, hc.empty, zero_div]
        exact mu_nonneg hc hm
    have h4 : r ∅ < 1 - 1 / c (pw k) := by
      obtain ⟨F, hF, h4⟩ := (h𝓕 _).1 (hS𝓕 h0)
      have h5 := hcon F hF
      unfold Full at h5
      push Not at h5
      obtain ⟨n, hn, h5⟩ := h5
      rw [← h4, full_iff hc (isFin_pw hk) hPk hn, not_le] at h5
      exact (hr h0 hn).trans_lt h5
    have h5 : pw N \ T ⊆ Y ∪ bigU N (app X) := fun s hs => by
      obtain ⟨hsN, hsT⟩ := mem_sdiff.1 hs
      have hd := (mem_pw.1 hsN).dom_eq
      have h6 : ∃ i, i ∈ (omega : V) ∧ app h i ⊆ N ∧ rst s (app h i) ∈ S i := by
        by_contra h6
        push Not at h6
        exact hsT ((hT s).2 ⟨mem_FinSeq.2 ⟨N, hN, mem_pw.1 hsN⟩, fun i hi h7 =>
          h6 i hi (hd ▸ h7)⟩)
      obtain ⟨i, hi, h7, h8⟩ := h6
      refine omega_induction (P := fun i => app h i ⊆ N → rst s (app h i) ∈ pfst (app p i) →
        s ∈ Y ∪ bigU N (app X)) (by prove_def) (fun h7 h8 => ?_) (fun i hi ih h7 h8 => ?_) hi h7 h8
      · exact mem_union.2 (.inl ((hY s).2 ⟨hsN, h7, h8⟩))
      · by_cases h9 : rst s (app h (succ i)) ∈ S i
        · refine ih (Subset.trans (h1 i hi).2.2 h7) ?_
          have := (hS hi).2 _ h9 _ (hh.app_mem hi)
          rwa [rst_rst (h1 i hi).2.2] at this
        · refine mem_union.2 (.inr ?_)
          rw [mem_bigU]
          exact ⟨i, Subset.trans (h1 _ (succ_mem_omega hi)).2.1 h7 i (mem_succ.2 (.inr rfl)),
            (hX hi s).2 ⟨hsN, h7, h8, h9⟩⟩
    have hbU : bigU N (app X) ⊆ pw N := fun z hz => by
      rw [mem_bigU] at hz
      obtain ⟨i, hi, hz⟩ := hz
      exact hXN (mem_omega_subset hN i hi) z hz
    have hYf := (isFin_pw hN).subset hYN
    have hbf := (isFin_pw hN).subset hbU
    have h6 := div_le_div_of_nonneg_right ((hc.mono (hYf.union hbf) h5).trans
      (hc.union_le hYf hbf)) (hc.pw_pos hN).le
    have h7 := mu_add_sdiff hc (T := T) hN
    refine (thick_iff hc (isFin_pw hk1) (hc.pw_pos hk1) hN).2 ?_
    rw [add_div] at h6
    rw [hca h0, hc.pw_zero] at h3
    rw [hc.pw_succ hk1, hc.pw_succ hk] at h2
    rw [hc.pw_succ hk]
    have h8 : 1 / (2 * 1 * (4 * c (pw k))) = 1 / c (pw k) / 8 := by field_simp; norm_num
    have h9 : 1 / (2 * (2 * c (pw k))) = 1 / c (pw k) / 4 := by field_simp; norm_num
    have h10 : 1 / (2 * c (pw k)) = 1 / c (pw k) / 2 := by field_simp
    have h11 : 0 < 1 / c (pw k) := div_pos one_pos hPk
    linarith
  -- a tree of `D` inside `T`
  obtain ⟨T', hT'D, hT'T, hT', j, hj, h2⟩ := hdense T ⟨hTr, _, hk1, hTk⟩
  have h3 : S j ∪ T' ∈ 𝓕 := hun (hS𝓕 hj) ((h𝓕 _).2 ⟨upair T' T', singleton_mem_fins hT'D,
    SetModel.ext fun z => by simp [mem_sUnion]⟩)
  obtain ⟨n, hn, h4⟩ := (hp j hj).2.2.2 _ h3
  replace h4 := (hr' hj hn).1 h4
  have hm := isOrd_omega.union_mem hn (hh.app_mem hj)
  have h5 := mu_anti hc (h𝓕T h3) hn hm fun z hz => mem_union.2 (.inl hz)
  have h6 := mu_union hc (T := S j) (T' := T') hm
  have h7 : mu c (S j ∩ T') (n ∪ app h j) = 0 := by
    rw [mu, show lev (S j ∩ T') (n ∪ app h j) = ∅ from SetModel.ext fun s => ⟨fun hs => ?_,
      fun hs => (notMem_empty s hs).elim⟩, hc.empty, zero_div]
    obtain ⟨h7, h8⟩ := mem_lev.1 hs
    obtain ⟨h7, h9⟩ := mem_inter.1 h7
    exact (((hT s).1 (hT'T s h9)).2 j hj (by
      rw [(mem_pw.1 h8).dom_eq]; exact fun z hz => mem_union.2 (.inr hz))
        ((hS hj).2 s h7 _ (hh.app_mem hj))).elim
  have h8 := (thick_iff hc (isFin_pw hj) (hc.pw_pos hj) hm).1 (h2 _ hm)
  have h9 := hr hj hm
  have h10 : 1 / c (a j) ≤ 1 / c (pw j) := by
    rw [div_le_div_iff₀ (ha' hj) (hc.pw_pos hj), one_mul, one_mul, hca hj]
    have h11 : 1 ≤ c (pw k) := by
      rw [← hc.singleton (lam k fun _ => ∅)]
      exact hc.mono (isFin_pw hk) fun z hz => by
        rw [mem_upair, or_self] at hz; exact hz ▸ zero_mem_pw k
    have h12 := hc.pw_pos hj
    nlinarith
  linarith

end Larson2012
