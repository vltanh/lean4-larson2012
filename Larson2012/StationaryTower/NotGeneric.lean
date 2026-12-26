module

public import Larson2012.StationaryTower.GenericUltrapower
public import Larson2012.CompletelyJonsson.Antichains
public import Larson2012.Basic.SetTheory.InjectiveChoice

/-!
# The filters `G_X` need not be generic (Section 1, 1.9)

The paper remarks that the `V`-ultrafilter `G_X` that a generic filter `G` on a stationary tower
induces on `P(X)` is not necessarily `V`-generic for the partial order of the stationary subsets of
`P(X)` modulo nonstationarity. It gives no proof. For the sets `X = V_l`, where `l` is a limit
ordinal and `cof l ≤ κ < l` for an infinite cardinal `κ`, this follows from the size of the
antichains:

* Every closed set in `[X]^κ` has `2^{|X|}` elements (`power_leC_closed`), and there are `2^{|X|}`
  functions from `X^{<ω}` to `X`. A construction of Bernstein sets gives `2^{|X|}` disjoint
  stationary subsets of `[X]^κ` (`exists_disjoint_stat`).
* They extend to a maximal antichain `D` (`exists_isMaxAntiNS`), which has more than `|X|` elements.
* By normality, the set of the `Z ⊆ X ∪ D ∪ {D}` such that `Z ∩ X` is in no element of `D ∩ Z` is
  stationary. This set is a condition of the tower that is incompatible with each element of `D`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ l : V}

/-! ### Many disjoint stationary sets -/

/-- A closed set in `[V_l]^κ` has at least as many elements as `P(V_l)`, if `cof l ≤ κ < l`. A set
`A ⊆ V_l` is determined by its traces on cofinally many levels. They belong to a closed set `H_A` of
size `κ`, and `A` is determined by `H_A` and a subset of `cof l × κ`. -/
theorem power_leC_closed {f : V} (hl : IsLim l) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκl : κ ∈ l)
    (hc : cof l ⊆ κ) (hf : IsFunc f (FinSeq (Vs l)) (Vs l)) :
    power (Vs l) ≼ᶜ sep (pkEq (Vs l) κ) (ClosedSeq f) := by
  obtain ⟨g, hg, h1⟩ := exists_cofinal hl.1
  have hκV : κ ⊆ Vs l := (isTrans_Vs hl.1) κ (ord_mem_Vs hl hκl)
  have hcκ : cof l ≼ᶜ κ := leC_of_subset hc
  -- the closed set `H_A`
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun A x => x ∈ sep (pkEq (Vs l) κ) (ClosedSeq f) ∧
      ∀ i, i ∈ cof l → A ∩ Vs (app g i) ∈ x) (power (Vs l)) fun A _ => by
    obtain ⟨B, h2, h3, h4, h5⟩ := exists_closedSeq_sub hf (Subset.refl _) (closedSeq_self hf)
      (A := κ ∪ repl (cof l) fun i => A ∩ Vs (app g i)) (fun z hz => by
        rcases mem_union.1 hz with hz | hz
        · exact hκV z hz
        · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hz
          exact isTrans_mem_Vs hl (fun w hw => (mem_inter.1 hw).2)
            (Vs_mem_Vs hl (hg.app_mem hi))) hκ.1 hω
      (union_leC_ord hκ.1 hω (.refl κ) ((repl_leC _).trans hcκ))
    exact ⟨B, (mem_sep).2 ⟨mem_pkEq.2 ⟨h3, h5, leC_of_subset fun z hz =>
      h2 z (mem_union.2 (.inl hz))⟩, h4⟩, fun i hi =>
        h2 _ (mem_union.2 (.inr (mem_repl_of_mem hi)))⟩
  -- injections of the elements of `[V_l]^κ` into `κ`
  obtain ⟨e, -, he⟩ := exists_fn (R := fun x e => IsInj e x κ) (pkEq (Vs l) κ) fun x hx =>
    (mem_pkEq.1 hx).2.1
  have hHe : ∀ A, A ∈ power (Vs l) → IsInj (app e (app H A)) (app H A) κ := fun A hA =>
    he _ ((mem_sep).1 (hH A hA).1).1
  have h2 : power (Vs l) ≼ᶜ prod (sep (pkEq (Vs l) κ) (ClosedSeq f)) (power (prod κ κ)) := by
    refine leC_of (F := fun A => opair (app H A)
      (repl (cof l) fun i => opair i (app (app e (app H A)) (A ∩ Vs (app g i)))))
      (fun A hA => opair_mem_prod.2 ⟨(hH A hA).1, mem_power.2 fun z hz => ?_⟩)
      fun A A' hA hA' h3 => ?_
    · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hz
      exact opair_mem_prod.2 ⟨hc i hi, (hHe A hA).1.app_mem ((hH A hA).2 i hi)⟩
    · obtain ⟨h4, h5⟩ := opair_inj.1 h3
      have h6 : ∀ i, i ∈ cof l → A ∩ Vs (app g i) = A' ∩ Vs (app g i) := fun i hi => by
        have h7 : opair i (app (app e (app H A)) (A ∩ Vs (app g i))) ∈
            repl (cof l) fun i => opair i (app (app e (app H A')) (A' ∩ Vs (app g i))) :=
          h5 ▸ mem_repl_of_mem hi
        obtain ⟨j, -, h8⟩ := (mem_repl).1 h7
        obtain ⟨rfl, h9⟩ := opair_inj.1 h8
        rw [← h4] at h9
        exact (hHe A hA).2 _ _ ((hH A hA).2 i hi) (h4 ▸ (hH A' hA').2 i hi) h9
      have h7 : ∀ {A A' : V}, A ⊆ Vs l → (∀ i, i ∈ cof l →
          A ∩ Vs (app g i) = A' ∩ Vs (app g i)) → A ⊆ A' := fun hA h6 z hz => by
        obtain ⟨i, hi, h8⟩ := h1 _ (hl.2.2 _ ((mem_Vs hl.1).1 (hA z hz)))
        have h9 : z ∈ Vs (app g i) :=
          (mem_Vs (hl.1.mem (hg.app_mem hi))).2 (h8 _ (mem_succ.2 (.inr rfl)))
        exact (mem_inter.1 (h6 i hi ▸ mem_inter.2 ⟨hz, h9⟩)).1
      exact Subset.antisymm (h7 (mem_power.1 hA) h6)
        (h7 (mem_power.1 hA') fun i hi => (h6 i hi).symm)
  have hκκ : power (prod κ κ) ≼ᶜ power κ := power_leC (square_leC_ord hκ.1 hω)
  have hωκ : (omega : V) ≼ᶜ power κ := (leC_of_subset hω).trans (leC_power_self κ)
  have h3 : power κ ⊆ Vs l := (isTrans_Vs hl.1) _ (power_mem_Vs hl (ord_mem_Vs hl hκl))
  rcases leC_total (sep (pkEq (Vs l) κ) (ClosedSeq f)) (power κ) with h4 | h4
  · exact (not_power_leC (Vs l) (((h2.trans (prod_leC h4 hκκ)).trans (square_leC hωκ)).trans
      (leC_of_subset h3))).elim
  · exact (h2.trans (prod_leC (.refl _) (hκκ.trans h4))).trans (square_leC (hωκ.trans h4))

/-- **Disjoint stationary sets.** If `cof l ≤ κ < l`, then there are `2^{|V_l|}` pairwise disjoint
stationary subsets of `[V_l]^κ`. For the pairs `(f, B)` of a function `f : V_l^{<ω} → V_l` and a set
`B ⊆ V_l`, different sets `x_{f,B}` that are closed under `f` are chosen. The stationary sets are
the sets `{x_{f,B} : f}`. -/
theorem exists_disjoint_stat (hl : IsLim l) (hκ : IsCard κ) (hω : omega ⊆ κ) (hκl : κ ∈ l)
    (hc : cof l ⊆ κ) : ∃ E, (∀ e, e ∈ E → e ⊆ pkEq (Vs l) κ ∧ IsStatIn (power (Vs l)) (Vs l) e) ∧
      (∀ e e' z, e ∈ E → e' ∈ E → z ∈ e → z ∈ e' → e = e') ∧ power (Vs l) ≼ᶜ E := by
  have hκV : κ ⊆ Vs l := (isTrans_Vs hl.1) κ (ord_mem_Vs hl hκl)
  have hωV : (omega : V) ≼ᶜ Vs l := leC_of_subset (Subset.trans hω hκV)
  have hne : Vs l ≠ ∅ := nonempty_iff.2 ⟨∅, hκV _ (hω _ empty_mem_omega)⟩
  let Φ : V := sep (power (prod (FinSeq (Vs l)) (Vs l))) fun f => IsFunc f (FinSeq (Vs l)) (Vs l)
  have hΦ : ∀ f, f ∈ Φ ↔ IsFunc f (FinSeq (Vs l)) (Vs l) := fun f => by
    refine (mem_sep).trans (and_iff_right_of_imp fun hf => mem_power.2 fun p hp => ?_)
    obtain ⟨s, hs, rfl⟩ := hf.isFn.mem_iff.1 hp
    exact opair_mem_prod.2 ⟨hs, hf.app_mem hs⟩
  -- there are not more pairs than elements of a closed set
  have h1 : prod Φ (power (Vs l)) ≼ᶜ power (Vs l) := by
    obtain ⟨μ, hμ, h1, h2, h3⟩ := exists_infinite_card hωV
    have h4 : prod (FinSeq (Vs l)) (Vs l) ≼ᶜ Vs l :=
      (prod_leC ((FinSeq_leC_of_leC_ord h2 hμ.1 h1).trans h3) (.refl _)).trans (square_leC hωV)
    exact (prod_leC ((leC_of_subset fun f hf => ((mem_sep).1 hf).1).trans (power_leC h4))
      (.refl _)).trans (square_leC (hωV.trans (leC_power_self _)))
  obtain ⟨x, -, hx, hinj⟩ := exists_injective_choice (P := prod Φ (power (Vs l)))
    (C := fun p => sep (pkEq (Vs l) κ) (ClosedSeq (pfst p))) fun p hp => by
      obtain ⟨f, B, hf, -, rfl⟩ := mem_prod.1 hp
      rw [pfst_opair]
      exact h1.trans (power_leC_closed hl hκ hω hκl hc ((hΦ f).1 hf))
  have hx' : ∀ f B, f ∈ Φ → B ∈ power (Vs l) →
      app x (opair f B) ∈ pkEq (Vs l) κ ∧ ClosedSeq f (app x (opair f B)) := fun f B hf hB => by
    have h2 := hx _ (opair_mem_prod.2 ⟨hf, hB⟩)
    rw [pfst_opair] at h2
    exact (mem_sep).1 h2
  have hd : ∀ B B' z, B ∈ power (Vs l) → B' ∈ power (Vs l) →
      z ∈ (repl Φ fun f => app x (opair f B)) → z ∈ (repl Φ fun f => app x (opair f B')) →
        B = B' := fun B B' z hB hB' h2 h3 => by
    obtain ⟨f, hf, rfl⟩ := (mem_repl).1 h2
    obtain ⟨f', hf', h4⟩ := (mem_repl).1 h3
    exact (opair_inj.1 (hinj _ _ (opair_mem_prod.2 ⟨hf, hB⟩) (opair_mem_prod.2 ⟨hf', hB'⟩) h4)).2
  have hst : ∀ B, B ∈ power (Vs l) → (repl Φ fun f => app x (opair f B)) ⊆ pkEq (Vs l) κ ∧
      IsStatIn (power (Vs l)) (Vs l) (repl Φ fun f => app x (opair f B)) := fun B hB => by
    have h2 : (repl Φ fun f => app x (opair f B)) ⊆ pkEq (Vs l) κ := fun z hz => by
      obtain ⟨f, hf, rfl⟩ := (mem_repl).1 hz
      exact (hx' f B hf hB).1
    refine ⟨h2, isStatIn_iff.2 ⟨hne, Subset.trans h2 (pkEq_subset _ _), fun f hf => ?_⟩⟩
    have h3 := hx' f B ((hΦ f).2 hf) hB
    exact ⟨_, mem_repl_of_mem ((hΦ f).2 hf), pkEq_subset _ _ _ h3.1, h3.2⟩
  refine ⟨repl (power (Vs l)) fun B => repl Φ fun f => app x (opair f B), fun e he => ?_,
    fun e e' z he he' hz hz' => ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := (mem_repl).1 he
    exact hst B hB
  · obtain ⟨B, hB, rfl⟩ := (mem_repl).1 he
    obtain ⟨B', hB', rfl⟩ := (mem_repl).1 he'
    rw [hd B B' z hB hB' hz hz']
  · refine leC_of (F := fun B => repl Φ fun f => app x (opair f B))
      (fun B hB => mem_repl_of_mem hB) fun B B' hB hB' he => ?_
    obtain ⟨z, hz⟩ := (hst B hB).2.stat.1.ne_empty
    exact hd B B' z hB hB' hz (he ▸ hz)

/-! ### Maximal antichains of stationary sets -/

/-- `D` is a maximal antichain in the partial order of the stationary subsets of `S` modulo
nonstationarity, where `S` is `P(X)` or `[X]^κ`: two different elements of `D` have a nonstationary
intersection, and every stationary subset of `S` has a stationary intersection with some element of
`D`. -/
def IsMaxAntiNS (S X D : V) : Prop :=
  (∀ d, d ∈ D → d ⊆ S ∧ IsStatIn S X d) ∧
  (∀ d d', d ∈ D → d' ∈ D → d ≠ d' → ¬ IsStatIn S X (d ∩ d')) ∧
  ∀ b, b ⊆ S → IsStatIn S X b → ∃ d, d ∈ D ∧ IsStatIn S X (b ∩ d)

/-- Every antichain of stationary subsets of `S` is contained in a maximal one. -/
theorem exists_isMaxAntiNS {S X E : V} (h1 : ∀ d, d ∈ E → d ⊆ S ∧ IsStatIn S X d)
    (h2 : ∀ d d', d ∈ E → d' ∈ E → d ≠ d' → ¬ IsStatIn S X (d ∩ d')) :
    ∃ D, E ⊆ D ∧ IsMaxAntiNS S X D := by
  -- the stationary sets that are incompatible with all elements of `E`
  let T : V := sep (power S) fun b => IsStatIn S X b ∧ ∀ e, e ∈ E → ¬ IsStatIn S X (b ∩ e)
  have hT : ∀ b, b ∈ T ↔ b ⊆ S ∧ IsStatIn S X b ∧ ∀ e, e ∈ E → ¬ IsStatIn S X (b ∩ e) :=
    fun b => by rw [show b ∈ T ↔ _ from mem_sep, mem_power]
  -- two stationary sets are compatible if they have a common stationary subset
  let U : V → V := fun b => sep (power b) fun c => IsStatIn S X c
  have hU : ∀ b c, c ∈ U b ↔ c ⊆ b ∧ IsStatIn S X c := fun b c => by
    rw [show c ∈ U b ↔ _ from mem_sep, mem_power]
  have hUd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => U (f c) := fun hf => by
    simp only [U]; prove_def
  have hself : ∀ b, b ∈ T → b ∈ U b := fun b hb =>
    (hU b b).2 ⟨Subset.refl b, ((hT b).1 hb).2.1⟩
  obtain ⟨A, hA, h3, h4⟩ := exists_max_disjoint (repl T U) fun W hW => by
    obtain ⟨b, hb, rfl⟩ := (mem_repl).1 hW
    exact ⟨b, hself b hb⟩
  have hD : ∀ d, d ∈ (E ∪ sep T fun b => U b ∈ A) ↔ d ∈ E ∨ d ∈ T ∧ U d ∈ A := fun d => by
    rw [mem_union, mem_sep]
  refine ⟨E ∪ sep T fun b => U b ∈ A, fun d hd => mem_union.2 (.inl hd), fun d hd => ?_,
    fun d d' hd hd' hne hs => ?_, fun b hb hbs => ?_⟩
  · rcases (hD d).1 hd with hd | ⟨hd, -⟩
    · exact h1 d hd
    · exact ⟨((hT d).1 hd).1, ((hT d).1 hd).2.1⟩
  · rcases (hD d).1 hd with hd | ⟨hd, hdA⟩
    · rcases (hD d').1 hd' with hd' | ⟨hd', -⟩
      · exact h2 d d' hd hd' hne hs
      · have h5 : d ∩ d' = d' ∩ d := ext fun z => by rw [mem_inter, mem_inter, and_comm]
        exact ((hT d').1 hd').2.2 d hd (h5 ▸ hs)
    · rcases (hD d').1 hd' with hd' | ⟨hd', hdA'⟩
      · exact ((hT d).1 hd).2.2 d' hd' hs
      · have h5 := h3 (U d) (U d') (d ∩ d') hdA hdA'
          ((hU _ _).2 ⟨fun z hz => (mem_inter.1 hz).1, hs⟩)
          ((hU _ _).2 ⟨fun z hz => (mem_inter.1 hz).2, hs⟩)
        exact hne (Subset.antisymm ((hU _ _).1 (h5 ▸ hself d hd)).1
          ((hU _ _).1 (h5.symm ▸ hself d' hd')).1)
  · by_cases h5 : ∃ e, e ∈ E ∧ IsStatIn S X (b ∩ e)
    · obtain ⟨e, he, h6⟩ := h5
      exact ⟨e, (hD e).2 (.inl he), h6⟩
    · push Not at h5
      obtain ⟨W, hW, c, hc, hcW⟩ := h4 (U b) (mem_repl_of_mem ((hT b).2 ⟨hb, hbs, h5⟩))
      obtain ⟨d, hd, rfl⟩ := (mem_repl).1 (hA W hW)
      obtain ⟨h6, h7⟩ := (hU b c).1 hc
      refine ⟨d, (hD d).2 (.inr ⟨hd, hW⟩), h7.mono (fun z hz => mem_inter.2 ⟨h6 z hz,
        ((hU d c).1 hcW).1 z hz⟩) fun z hz => hbs.2.1 z (mem_inter.1 hz).1⟩

/-! ### Generic filters that miss a maximal antichain -/

/-- Let `D` be a set of more than `|X|` pairwise incompatible stationary subsets of `S = P(X)`, or
`S = [X]^κ`, and let `Y = X ∪ D ∪ {D}`. Then the set of the `Z ⊆ Y` with `D ∈ Z` and `Z ∩ X ∈ S`
such that `Z ∩ X` is in no element of `D ∩ Z` is stationary.

Otherwise some function `f` on `Y` has no closed set in it. Let `W ⊇ X` be closed under `f` with
`|W| = |X|`, and let `d₀ ∈ D \ W`. For almost all `Z ⊆ W` with `Z ∩ X ∈ d₀` there is some
`d ∈ D ∩ Z` with `Z ∩ X ∈ d`. By normality the same `d ∈ D ∩ W` is suitable for stationarily many
`Z`, so `d ∩ d₀` is stationary. -/
theorem isStatIn_missSet_of_large (h : Suits o α) {X D : V} (hX : X ∈ Vs α) (hωX : omega ≼ᶜ X)
    (hD : ∀ d, d ∈ D → d ⊆ subs o X ∧ IsStatIn (subs o X) X d)
    (hD' : ∀ d d', d ∈ D → d' ∈ D → d ≠ d' → ¬ IsStatIn (subs o X) X (d ∩ d'))
    (hDX : ¬ D ≼ᶜ X) :
    IsStatIn (power (X ∪ (D ∪ upair D D))) (X ∪ (D ∪ upair D D))
      (sep (missSet (subs o (X ∪ (D ∪ upair D D))) D) fun Z => Z ∩ X ∈ subs o X) := by
  have hY : ∀ z, z ∈ X ∪ (D ∪ upair D D) ↔ z ∈ X ∨ z ∈ D ∨ z = D := fun z => by simp
  generalize X ∪ (D ∪ upair D D) = Y at hY ⊢
  have hXY : X ⊆ Y := fun z hz => (hY z).2 (.inl hz)
  have hst : ∀ d, d ∈ D → Stat d ∧ sUnion d = X := fun d hd =>
    ((isStatIn_iff_power (subs_subset _ _) (hD d hd).1).1 (hD d hd).2).stat
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨D, (hY D).2 (.inr (.inr rfl))⟩, fun Z hZ =>
    subs_subset _ _ Z (mem_missSet.1 ((mem_sep).1 hZ).1).1, fun f hf => ?_⟩
  by_contra hcon
  obtain ⟨g₁, hg₁, h1⟩ := exists_closedSeq_mem ((hY D).2 (.inr (.inr rfl)))
  obtain ⟨g, hg, h2⟩ := exists_closedSeq_and hf hg₁
  -- a closed set `W ⊇ X` of the size of `X`
  obtain ⟨μ, hμ, h3, h4, h5⟩ := exists_infinite_card hωX
  obtain ⟨W, hXW, hWY, hW, hWμ⟩ := exists_closedSeq_sub hg (Subset.refl Y) (closedSeq_self hg) hXY
    hμ.1 h3 h4
  obtain ⟨d₀, hd₀, hd₀W⟩ : ∃ d₀, d₀ ∈ D ∧ d₀ ∉ W := by
    by_contra h6
    push Not at h6
    exact hDX ((leC_of_subset h6).trans (hWμ.trans h5))
  obtain ⟨h6, h7⟩ := hst d₀ hd₀
  have hd₀t : d₀ ∈ tow o α := mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans (hD d₀ hd₀).1
    (subs_subset _ _)) (power_mem_Vs h.lim hX), h6, h7.symm ▸ (hD d₀ hd₀).1⟩
  obtain ⟨h8, h9⟩ := (h.isStatIn_lift hd₀t (Y := W) (h7.symm ▸ hXW)).stat
  rw [h7] at h8 h9
  -- closure under `g` for the subsets of `W`
  have hFW : FinSeq W ⊆ FinSeq Y := FinSeq_subset hWY
  have hgW : IsFunc (rst g (FinSeq W)) (FinSeq W) W := (hg.rst hFW).isFn.isFunc fun s hs => by
    rw [hg.app_rst hFW hs]; exact hW s hs
  obtain ⟨d, hdW, h10, h11⟩ := h8.exists_const (g := rst g (FinSeq W)) (h9.symm ▸ hgW)
    (R := fun d Z => d ∈ D ∧ Z ∩ X ∈ d) (by prove_def) fun Z hZ hcl => by
      obtain ⟨hZW, hZX⟩ := (mem_sep).1 hZ
      have h12 : Z ⊆ W := mem_power.1 (subs_subset _ _ Z hZW)
      have h13 : ClosedSeq g Z := fun s hs => by
        rw [← hg.app_rst hFW (FinSeq_subset h12 s hs)]; exact hcl s hs
      obtain ⟨h14, h15⟩ := h2 Z (Subset.trans h12 hWY) h13
      by_contra h16
      refine hcon ⟨Z, (mem_sep).2 ⟨mem_missSet.2 ⟨subs_mono hWY Z hZW, h1 Z h15,
        fun d hd hdZ hZd => h16 ⟨d, hdZ, hd, ?_⟩⟩, (hD d₀ hd₀).1 _ hZX⟩,
        mem_power.2 (Subset.trans h12 hWY), h14⟩
      rwa [(hst d hd).2] at hZd
  rw [h9] at hdW h11
  obtain ⟨Z, hZ⟩ := h10.ne_empty
  have hd : d ∈ D := ((mem_sep).1 hZ).2.1
  refine hD' d d₀ hd hd₀ (fun he => hd₀W (he ▸ hdW))
    ((isStatIn_iff_power (subs_subset _ _) fun z hz => (hD d hd).1 z (mem_inter.1 hz).1).2 ?_)
  have h12 := h10
  rw [Stat, h11] at h12
  refine (lemma1_3_1 (h7 ▸ (stat_iff.1 h6).1) hXW h12).mono
    (fun z hz => ?_) fun z hz => subs_subset _ _ z ((hD d hd).1 z (mem_inter.1 hz).1)
  obtain ⟨Z, hZ, rfl⟩ := (mem_repl).1 hz
  obtain ⟨h13, -, h14⟩ := (mem_sep).1 hZ
  exact mem_inter.2 ⟨h14, ((mem_sep).1 h13).2⟩

/-- **Remark 1.9** (`rem:1.9-generic`). The filters `G_X` are not necessarily `V`-generic for the
partial order of the stationary subsets of `P(X)`, or of `[X]^κ`, modulo nonstationarity. Let
`X = V_l`, where `l < α` is a limit ordinal and `cof l ≤ κ < l` for an infinite cardinal `κ`. Then
there are a maximal antichain `D` of this partial order and a condition `a` of the tower such that,
for each generic filter `G` that contains `a`, the filter `G_X` is defined and contains no element
of `D`. In fact `G` contains no element of `D`. A `V`-generic filter for the partial order contains
an element of each maximal antichain in `V`, so `G_X` is not `V`-generic.

The paper gives no proof. The argument is that `D` can have more than `|X|` elements, by a
construction of Bernstein sets, and that the set `a` of the `Z ⊆ X ∪ D ∪ {D}` for which `Z ∩ X` is
in no element of `D ∩ Z` is then stationary, by normality. As in Exercise 2.9, this set is
incompatible with each element of `D`. -/
theorem remark1_9_not_generic (h : Suits o α) (hl : IsLim l) (hlα : l ∈ α) (hκ : IsCard κ)
    (hω : omega ⊆ κ) (hc : cof l ⊆ κ) (hκl : κ ∈ l) (ho : o = none ∨ o = some κ) :
    ∃ D a, IsMaxAntiNS (subs o (Vs l)) (Vs l) D ∧ a ∈ tow o α ∧
      ∀ G : Generic (towF o α h), a ∈ G → (∀ d, d ∈ D → d ∉ G) ∧
        ∃ hX : subs o (Vs l) ∈ G, ∀ d, d ∈ D → d ∉ (ufAt G (Vs l) hX).J := by
  have hX : Vs l ∈ Vs α := Vs_mem_Vs h.lim hlα
  have hκV : κ ⊆ Vs l := (isTrans_Vs hl.1) κ (ord_mem_Vs hl hκl)
  have hωX : (omega : V) ≼ᶜ Vs l := leC_of_subset (Subset.trans hω hκV)
  have hne : Vs l ≠ ∅ := nonempty_iff.2 ⟨∅, hκV _ (hω _ empty_mem_omega)⟩
  have hS : pkEq (Vs l) κ ⊆ subs o (Vs l) := by
    rcases ho with rfl | rfl
    · exact pkEq_subset _ _
    · exact Subset.refl _
  obtain ⟨E, hE, hE', hEX⟩ := exists_disjoint_stat hl hκ hω hκl hc
  obtain ⟨D, hED, hD⟩ := exists_isMaxAntiNS (S := subs o (Vs l)) (X := Vs l) (E := E)
    (fun d hd => ⟨Subset.trans (hE d hd).1 hS, (isStatIn_iff_power (subs_subset _ _)
      (Subset.trans (hE d hd).1 hS)).2 (hE d hd).2⟩) fun d d' hd hd' hdd hs => by
        obtain ⟨z, hz⟩ := ((isStatIn_iff_power (subs_subset _ _) fun z hz =>
          hS z ((hE d hd).1 z (mem_inter.1 hz).1)).1 hs).stat.1.ne_empty
        exact hdd (hE' d d' z hd hd' (mem_inter.1 hz).1 (mem_inter.1 hz).2)
  have hDX : ¬ D ≼ᶜ Vs l := fun h1 =>
    not_power_leC _ ((hEX.trans (leC_of_subset hED)).trans h1)
  have hst := isStatIn_missSet_of_large h hX hωX hD.1 hD.2.1 hDX
  have hY : ∀ z, z ∈ Vs l ∪ (D ∪ upair D D) ↔ z ∈ Vs l ∨ z ∈ D ∨ z = D := fun z => by simp
  have hYα : Vs l ∪ (D ∪ upair D D) ∈ Vs α := by
    have h1 : D ∈ Vs α := isTrans_mem_Vs h.lim (y := power (power (Vs l))) (fun d hd =>
      mem_power.2 (Subset.trans (hD.1 d hd).1 (subs_subset _ _)))
        (power_mem_Vs h.lim (power_mem_Vs h.lim hX))
    exact union_mem_Vs h.lim hX (union_mem_Vs h.lim h1 (upair_mem_Vs h.lim h1 h1))
  generalize Vs l ∪ (D ∪ upair D D) = Y at hst hY hYα
  obtain ⟨h1, h2⟩ := hst.stat
  have hXY : Vs l ⊆ Y := fun z hz => (hY z).2 (.inl hz)
  have hsub : (sep (missSet (subs o Y) D) fun Z => Z ∩ Vs l ∈ subs o (Vs l)) ⊆
      missSet (subs o Y) D := fun Z hZ => ((mem_sep).1 hZ).1
  have hst' : IsStatIn (power Y) Y (missSet (subs o Y) D) :=
    hst.mono hsub (Subset.trans (missSet_subset _ _) (subs_subset _ _))
  refine ⟨D, _, hD, mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans (Subset.trans hsub
    (missSet_subset _ _)) (subs_subset _ _)) (power_mem_Vs h.lim hYα), h1, ?_⟩, fun G ha => ?_⟩
  · rw [h2]; exact Subset.trans hsub (missSet_subset _ _)
  have h3 : ∀ d, d ∈ D → d ∉ G := fun d hd hdG => by
    obtain ⟨c, hc, h4, h5⟩ := gen_dir ha hdG
    have h6 := ((isStatIn_iff_power (subs_subset _ _) (hD.1 d hd).1).1 (hD.1 d hd).2).stat.2
    exact not_pr_missSet hst' hd ((hY d).2 (.inr (.inl hd))) (h6.symm ▸ hXY) (gen_stat hc)
      (h4.trans (.of_subset hsub (h2.trans hst'.stat.2.symm))) h5
  exact ⟨h3, (gen_of_inter ha hne (h2.symm ▸ hXY) (Subset.refl _) fun Z hZ =>
    ((mem_sep).1 hZ).2).1, fun d hd hdJ => h3 d hd hdJ.1⟩

/-- **Remark 1.9** (`rem:1.9-generic`) for `X = V_{κ+ω}`, where `κ` is an infinite cardinal and
`κ + ω < α`: the filters `G_X` of the full tower and of the size-`κ` tower are not necessarily
`V`-generic for the partial order of the stationary subsets of `P(X)`, or of `[X]^κ`, modulo
nonstationarity. For `κ = ω` this is the case of `X = V_{ω+ω}` for the full tower and for the
countable tower. -/
theorem remark1_9_not_generic_add_omega (h : Suits o α) (hκ : IsCard κ) (hω : omega ⊆ κ)
    (hl : l = lst fun l => IsLim l ∧ κ ∈ l) (hlα : l ∈ α) (ho : o = none ∨ o = some κ) :
    ∃ D a, IsMaxAntiNS (subs o (Vs l)) (Vs l) D ∧ a ∈ tow o α ∧
      ∀ G : Generic (towF o α h), a ∈ G → (∀ d, d ∈ D → d ∉ G) ∧
        ∃ hX : subs o (Vs l) ∈ G, ∀ d, d ∈ D → d ∉ (ufAt G (Vs l) hX).J := by
  obtain ⟨l', h1, h2, h3⟩ := exists_add_omega hκ.1
  have h4 := (lst_spec (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩).2.1
  have h5 := lst_subset (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩
  rw [← hl] at h4 h5
  obtain ⟨hlim, hκl⟩ := h4
  have h6 : ∀ k, k ∈ (omega : V) → addN κ k ∈ l := fun k hk =>
    omega_induction (P := fun k => addN κ k ∈ l) (by unfold addN; prove_def) (by rwa [addN_zero])
      (fun k _ ih => by rw [addN_succ]; exact hlim.2.2 _ ih) hk
  have hdt : DT fun c : Fin 1 → V => addN κ (c 0) := by unfold addN; prove_def
  have h7 : cof l ⊆ omega := cof_subset_of_cofinal (f := lam omega (addN κ)) isOrd_omega
    ((isFn_lam _ hdt).isFunc fun k hk => by rw [app_lam hk hdt]; exact h6 k hk) fun β hβ => by
      obtain ⟨k, hk, h8, -⟩ := h3 β (h5 β hβ)
      exact ⟨k, hk, by rwa [app_lam hk hdt]⟩
  exact remark1_9_not_generic h hlim hlα hκ hω (Subset.trans h7 hω) hκl ho

end Larson2012
