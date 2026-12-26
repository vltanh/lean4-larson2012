module

public import Larson2012.Basic.SetTheory.SeqHull
public import Larson2012.CompletelyJonsson.StationaryLifts
public import Larson2012.External.Presat.Measurable
public import Larson2012.Wellfoundedness.CapturingEmbeddings

/-!
# Semi-proper sets at strongly compact cardinals

Let `κ` be strongly compact, and let `D` be a predense subset of the tower on `V_κ`. The module
proves that `D` is semi-proper (`IsStronglyCompact.isSemiProperFor`), which is the remark after
Exercise 3.15.

Suppose that the set `a` of the bad elementary submodels of `V_{κ+1}` is stationary. A `κ`-complete
ultrafilter on the subsets of `V_{κ+1}` of size less than `κ` gives such a set `S`, with
`S ∩ V_κ = V_β` for some `β < κ`, for which the elements of `a` that are subsets of `S` form a
stationary set `a_S` of subsets of `S` (`exists_stat_badSet_subsets`). Otherwise choose for each `S`
a function `F_S` on its finite sequences without a closed set in `a_S`. The value of a composition
of `F_S` at a sequence of elements of `V_{κ+1}`, if it belongs to a fixed `V_ρ` with `ρ < κ`, does
not depend on `S`, for almost all `S`. So there is `X ∈ a` that contains these values, and for
almost all `S ⊇ X` the closure `X'` of `X` under `F_S` has the same elements in `V_ρ` as `X`, where
`ρ` is the rank of `X ∩ V_κ`. The set `X'` is bad because `X` is bad: a contradiction.

An injection of `S` in `V_κ` maps `a_S` to a condition. It is compatible with some `b ∈ D`, and this
gives a set `Y ≺ V_{κ+1}` that captures `b` with `Y ∩ S ∈ a_S`. Since `S ∩ V_κ` is an initial
segment, `Y` end-extends `Y ∩ S` below `κ`, so that `Y ∩ S` is not bad.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ D g : V} {o : Option V}

/-! ### Complete ultrafilters from strong compactness
-/

/-- If `κ` is strongly compact and any fewer than `κ` elements of the family `E` of subsets of `I`
have a common element, then `E` is contained in a `κ`-complete ultrafilter on `I`. -/
theorem IsStronglyCompact.exists_isComplUF {I E : V} (hκ : IsStronglyCompact κ)
    (hE : ∀ A, A ∈ E → A ⊆ I)
    (h : ∀ e, e ⊆ E → SizeLt e κ → ∃ s, s ∈ I ∧ ∀ A, A ∈ e → s ∈ A) :
    ∃ U, E ⊆ U ∧ IsComplUF U κ I := by
  have hS := hκ.1.smallCard hκ.2.1
  let F : V := sep (power I) fun A => ∃ e, e ⊆ E ∧ SizeLt e κ ∧ ∀ s, s ∈ I →
    (∀ B, B ∈ e → s ∈ B) → s ∈ A
  have hF : ∀ A, A ∈ F ↔ A ⊆ I ∧ ∃ e, e ⊆ E ∧ SizeLt e κ ∧ ∀ s, s ∈ I →
      (∀ B, B ∈ e → s ∈ B) → s ∈ A := fun A => by rw [mem_sep (by prove_def), mem_power]
  have hEF : E ⊆ F := fun A hA => (hF A).2 ⟨hE A hA, upair A A, fun z hz => by
    rw [mem_upair, or_self] at hz
    exact hz ▸ hA, hS.singleton A, fun s _ hs => hs A (by simp)⟩
  refine (hκ.2.2 I F (fun A hA => ((hF A).1 hA).1)
    ((hF I).2 ⟨Subset.refl _, ∅, fun z hz => (notMem_empty z hz).elim,
      hS.of_countable (leC_of_subset fun z hz => (notMem_empty z hz).elim), fun s hs _ => hs⟩)
    (fun h0 => ?_) (fun A B hA hAB hB => ?_) fun γ f hγ hf => ?_).imp
      fun U hU => ⟨Subset.trans hEF hU.1, hU.2⟩
  · obtain ⟨-, e, h1, h2, h3⟩ := (hF _).1 h0
    obtain ⟨s, hs, h4⟩ := h e h1 h2
    exact notMem_empty _ (h3 s hs h4)
  · obtain ⟨-, e, h1, h2, h3⟩ := (hF _).1 hA
    exact (hF _).2 ⟨hB, e, h1, h2, fun s hs h4 => hAB s (h3 s hs h4)⟩
  · obtain ⟨r, -, hr⟩ := exists_fn (R := fun ξ e => e ⊆ E ∧ SizeLt e κ ∧ ∀ s, s ∈ I →
      (∀ B, B ∈ e → s ∈ B) → s ∈ app f ξ) γ fun ξ hξ => ((hF _).1 (hf.app_mem hξ)).2
    refine (hF _).2 ⟨fun s hs => ((mem_sep (by prove_def)).1 hs).1, bigU γ (app r), fun z hz => ?_,
      hS.bigU ⟨γ, hγ, .refl _⟩ (by prove_def) fun ξ hξ => (hr ξ hξ).2.1, fun s hs h1 =>
        (mem_sep (by prove_def)).2 ⟨hs, fun ξ hξ => (hr ξ hξ).2.2 s hs fun B hB =>
          h1 B ((mem_bigU (by prove_def)).2 ⟨ξ, hξ, hB⟩)⟩⟩
    obtain ⟨ξ, hξ, hz⟩ := (mem_bigU (by prove_def)).1 hz
    exact (hr ξ hξ).1 z hz

/-- A strongly compact cardinal is measurable. -/
theorem IsStronglyCompact.isMeasurable (hκ : IsStronglyCompact κ) : IsMeasurable κ := by
  have hS := hκ.1.smallCard hκ.2.1
  let E : V := repl κ fun α => sep κ fun s => α ∈ s
  obtain ⟨U, hU, h1⟩ : ∃ U, E ⊆ U ∧ IsComplUF U κ κ := by
    refine hκ.exists_isComplUF (fun A hA => ?_) fun e he heκ => ?_
    · obtain ⟨α, -, rfl⟩ := (mem_repl (by prove_def)).1 hA
      exact fun s hs => ((mem_sep (by prove_def)).1 hs).1
    · obtain ⟨r, -, hr⟩ := exists_fn (R := fun A α => α ∈ κ ∧ A = sep κ fun s => α ∈ s) e
        fun A hA => (mem_repl (by prove_def)).1 (he A hA)
      obtain ⟨β, hβ, h1⟩ := hS.bounded heκ (F := app r) (by prove_def) fun A hA => (hr A hA).1
      refine ⟨β, hβ, fun A hA => ?_⟩
      rw [(hr A hA).2]
      exact (mem_sep (by prove_def)).2 ⟨hβ, h1 A hA⟩
  refine ⟨hκ.1.isCard, hκ.2.1, U, h1, fun ξ hξ h2 => ?_⟩
  have h3 : sep κ (fun s => ξ ∈ s) ∈ U := hU _ (mem_repl_of_mem hξ (by prove_def))
  refine (h1.ae_not_iff (hκ.1.1.1.1 _ hκ.2.1) (P := fun s => ξ ∈ s)).1
    (h1.mono _ _ h2 (fun s hs => ?_) fun s hs => ((mem_sep (by prove_def)).1 hs).1) h3
  rw [mem_upair, or_self] at hs
  exact (mem_sep (by prove_def)).2 ⟨hs ▸ hξ, hs ▸ mem_irrefl _⟩

/-! ### Small closed sets whose part in `V_κ` is an initial segment
-/

theorem _root_.SetModel.SmallCard.sizeLt_seqHull {Y A : V} (hκ : SmallCard κ)
    (hg : IsFunc g (FinSeq Y) Y) (hA : A ⊆ Y) (hAκ : SizeLt A κ) : SizeLt (seqHull g Y A) κ := by
  obtain ⟨α, hα, h1⟩ := hAκ
  have h2 := hκ.isOrd.union_mem hα hκ.2.1
  exact ⟨_, h2, seqHull_leC hg hA (hκ.isOrd.mem h2) (fun z hz => mem_union.2 (.inr hz))
    (h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz)))⟩

/-- Every subset `t` of `V_{κ+1}` of size less than `κ` is contained in a set `S` of size less than
`κ` that is closed under a given function and satisfies `S ∩ V_κ = V_β` for some `β < κ`. -/
theorem exists_closed_inter_eq_Vs {t : V} (hκ : IsInacc κ)
    (hg : IsFunc g (FinSeq (Vs (succ κ))) (Vs (succ κ))) (ht : t ⊆ Vs (succ κ))
    (htκ : SizeLt t κ) : ∃ S, S ⊆ Vs (succ κ) ∧ SizeLt S κ ∧ ClosedSeq g S ∧ t ⊆ S ∧
      ∃ β, β ∈ κ ∧ S ∩ Vs κ = Vs β := by
  have hS := hκ.smallCard
  have hl := hκ.1.1
  have hWW : Vs κ ⊆ Vs (succ κ) := Vs_mono hl.1 hl.1.succ fun z hz => mem_succ.2 (.inl hz)
  have hVs : ∀ {β}, β ∈ κ → Vs β ⊆ Vs κ := fun hβ => isTrans_Vs hl.1 _ (Vs_mem_Vs hl hβ)
  have h1 : ∀ {β}, β ∈ κ → t ∪ Vs β ⊆ Vs (succ κ) := fun hβ z hz =>
    (mem_union.1 hz).elim (ht z) fun hz => hWW z (hVs hβ z hz)
  have h2 : ∀ {β}, β ∈ κ → SizeLt (seqHull g (Vs (succ κ)) (t ∪ Vs β)) κ := fun hβ =>
    hS.sizeLt_seqHull hg (h1 hβ) (hS.union htκ (hκ.sizeLt_Vs hβ))
  obtain ⟨C, hC, hCl, h3⟩ := hκ.exists_closed_lim
    (θ := fun β => rk (seqHull g (Vs (succ κ)) (t ∪ Vs β) ∩ Vs κ)) (by prove_def) fun β hβ =>
      (mem_Vs hl.1).1 (hS.mem_Vs (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (h2 hβ))
        fun z hz => (mem_inter.1 hz).2)
  refine ⟨seqHull g (Vs (succ κ)) (t ∪ Vs C), seqHull_subset, h2 hC, closedSeq_seqHull hg,
    fun z hz => subset_seqHull (h1 hC) z (mem_union.2 (.inl hz)), C, hC, ext fun z => ?_⟩
  rw [mem_inter]
  refine ⟨fun ⟨hz, hzκ⟩ => ?_, fun hz => ⟨subset_seqHull (h1 hC) z (mem_union.2 (.inr hz)),
    hVs hC z hz⟩⟩
  -- finitely many elements of `V_C` belong to some `V_β` with `β < C`
  obtain ⟨s, hs, hz⟩ := exists_mem_seqHull_ran hg (h1 hC) hz
  have h4 : ran s ∩ Vs C ∈ Vs C := by
    obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 hs
    exact fins_subset_Vs hCl _ (mem_fins_of_subset (fins_of_subset (ran_mem_fins hk hsk)
      fun z hz => (mem_inter.1 hz).1) fun z hz => (mem_inter.1 hz).2)
  have hβ := (mem_Vs hCl.1).1 h4
  have h5 : ran s ⊆ t ∪ Vs (rk (ran s ∩ Vs C)) := fun y hy => by
    refine mem_union.2 ((mem_union.1 (ran_subset_of_mem_FinSeq hs y hy)).imp_right fun hyC => ?_)
    exact subset_Vs_rk _ y (mem_inter.2 ⟨hy, hyC⟩)
  exact (mem_Vs hCl.1).2 (hCl.1.trans (rk_mem (mem_inter.2
    ⟨seqHull_mono hg h5 (h1 (hl.1.trans hβ hC)) z hz, hzκ⟩)) (h3 _ hβ))

/-! ### A small set with a stationary set of bad subsets
-/

theorem endExtends_inter_Vs {X Y : V} (h : X ⊆ Y)
    (h' : ∀ z, z ∈ Y → z ∈ Vs κ → z ∈ Vs (rk (X ∩ Vs κ)) → z ∈ X) :
    EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) := by
  have h1 : X ∩ Vs κ ⊆ Y ∩ Vs κ := fun z hz =>
    mem_inter.2 ⟨h z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  refine ⟨h1, ext fun z => ⟨fun hz => mem_inter.2 ⟨h1 z hz, subset_Vs_rk _ z hz⟩, fun hz => ?_⟩⟩
  obtain ⟨h2, h3⟩ := mem_inter.1 hz
  obtain ⟨h4, h5⟩ := mem_inter.1 h2
  exact mem_inter.2 ⟨h' z h4 h5 h3, h5⟩

/-- If `X'` extends `X` and has the same elements below the rank of `X ∩ V_κ`, and `X'` belongs to
`sp(D)`, then `X` belongs to `sp(D)`. -/
theorem mem_sp_of_subset {X X' : V} (hXκ : SizeLt X κ) (hXe : IsElemSub X (Vs (succ κ)))
    (hDX : D ∈ X) (h : X ⊆ X') (h' : ∀ z, z ∈ X' → z ∈ Vs (rk (X ∩ Vs κ)) → z ∈ X)
    (hs : X' ∈ sp κ D) : X ∈ sp κ D := by
  obtain ⟨-, -, -, Y, h1, h2, h3, h4⟩ := mem_sp.1 hs
  refine mem_sp.2 ⟨⟨hXe.1, hXκ⟩, hXe, hDX, Y, h1, Subset.trans h h2,
    endExtends_inter_Vs (Subset.trans h h2) fun z hz hzκ hzρ => h' z ?_ hzρ, h4⟩
  have h5 : X ∩ Vs κ ⊆ X' ∩ Vs κ := fun z hz =>
    mem_inter.2 ⟨h z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  have h6 := Vs_mono (isOrd_rk _) (isOrd_rk _) (rk_mono h5) z hzρ
  exact (mem_inter.1 (h3.2 ▸ mem_inter.2 ⟨mem_inter.2 ⟨hz, hzκ⟩, h6⟩ : z ∈ X' ∩ Vs κ)).1

/-- Let `U` be a fine `κ`-complete ultrafilter on a set `I` of elementary submodels `S` of
`V_{κ+1}`. If the bad submodels form a stationary set, then for some `S ∈ I` the bad submodels that
are subsets of `S` form a stationary set of subsets of `S`. -/
theorem exists_stat_badSet_subsets {I U : V} (hκ : IsInacc κ) (hU : IsComplUF U κ I)
    (hI : ∀ S, S ∈ I → S ⊆ Vs (succ κ) ∧ ClosedSeq g S)
    (hfine : ∀ z, z ∈ Vs (succ κ) → sep I (fun S => z ∈ S) ∈ U)
    (hgE : ∀ A, A ⊆ Vs (succ κ) → ClosedSeq g A → IsElemSub A (Vs (succ κ)))
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ)
    (ha : IsStatIn (power (Vs (succ κ))) (Vs (succ κ)) (badSet o κ D)) :
    ∃ S, S ∈ I ∧ ∀ F, IsFunc F (FinSeq S) S → ∃ X, X ∈ badSet o κ D ∧ X ⊆ S ∧ ClosedSeq F X := by
  by_contra hcon
  push Not at hcon
  have hS := hκ.smallCard
  have hl := hκ.1.1
  have hωκ : omega ⊆ κ := hl.1.1 _ hS.2.1
  have hWW : Vs κ ⊆ Vs (succ κ) := Vs_mono hl.1 hl.1.succ fun z hz => mem_succ.2 (.inl hz)
  -- a function `F_S` for each `S ∈ I`
  obtain ⟨r, -, hr⟩ := exists_fn (R := fun S F => IsFunc F (FinSeq S) S ∧
      (∀ A, A ⊆ S → ClosedSeq F A → ClosedSeq g A) ∧
      ∀ X, X ∈ badSet o κ D → X ⊆ S → ¬ ClosedSeq F X) I fun S hSI => by
    obtain ⟨F, hF, h2⟩ := hcon S hSI
    obtain ⟨F', hF', h3⟩ := exists_closedSeq_and hF
      (show IsFunc (lam (FinSeq S) (app g)) (FinSeq S) S from (isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]; exact (hI S hSI).2 s hs)
    refine ⟨F', hF', fun A hA hcl s hs => ?_, fun X hX hXS hcl => h2 X hX hXS (h3 X hXS hcl).1⟩
    have h4 := (h3 A hA hcl).2 s hs
    rwa [app_lam (FinSeq_subset hA s hs)] at h4
  -- an enumeration of the closure under `F_S` of the range of a finite sequence
  obtain ⟨e, -, he⟩ := exists_fn (R := fun p e => psnd p ∈ FinSeq (pfst p) →
      ∀ y, y ∈ seqHull (app r (pfst p)) (pfst p) (ran (psnd p)) →
        ∃ k, k ∈ (omega : V) ∧ app e k = y) (prod I (FinSeq (Vs (succ κ)))) fun p hp => by
    obtain ⟨S, s, hSI, -, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    by_cases hs : s ∈ FinSeq S
    · obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 hs
      obtain ⟨e, -, -, h2⟩ := exists_enum_omega ∅ (seqHull_leC (hr S hSI).1
        (ran_subset_of_mem_FinSeq hs) isOrd_omega (Subset.refl _)
        (fins_leC_omega (ran_mem_fins hk hsk)))
      exact ⟨e, fun _ => h2⟩
    · exact ⟨∅, fun h => (hs h).elim⟩
  -- the values in `V_κ` that are taken almost everywhere
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 (isStatIn_iff.1 ha).1
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun p y => y ∈ Vs (succ κ) ∧ ∀ y', y' ∈ Vs κ →
      sep I (fun S => app (app e (opair S (pfst p))) (psnd p) = y') ∈ U → y' = y)
      (prod (FinSeq (Vs (succ κ))) omega) fun p _ => by
    by_cases h2 : ∃ y, y ∈ Vs κ ∧
        sep I (fun S => app (app e (opair S (pfst p))) (psnd p) = y) ∈ U
    · obtain ⟨y, hy, h3⟩ := h2
      refine ⟨y, hWW y hy, fun y' _ h4 => ?_⟩
      obtain ⟨S, -, h5, h6⟩ := hU.exists_of_ae (hU.ae_and hωκ h4 h3)
      exact h5.symm.trans h6
    · exact ⟨x₀, hx₀, fun y' hy' h4 => (h2 ⟨y', hy', h4⟩).elim⟩
  obtain ⟨G, hG, h2⟩ := exists_closedSeq_all (X := Vs (succ κ))
    (F := fun k => lam (FinSeq (Vs (succ κ))) fun s => app f (opair s k)) (by prove_def)
    fun k hk => (isFn_lam _).isFunc fun s hs => by
      rw [app_lam hs]; exact (hf _ (opair_mem_prod.2 ⟨hs, hk⟩)).1
  -- a bad submodel `X` that contains these values
  obtain ⟨X, hX, -, hXG⟩ := (isStatIn_iff.1 ha).2.2 G hG
  obtain ⟨hXo, hXκ, hXe, hDX, hXt, hXs⟩ := mem_badSet.1 hX
  have hXW := hXe.1
  have hXf : ∀ s, s ∈ FinSeq X → ∀ k, k ∈ (omega : V) → app f (opair s k) ∈ X :=
    fun s hs k hk => by
      have h3 := h2 X hXW hXG k hk s hs
      rwa [app_lam (FinSeq_subset hXW s hs)] at h3
  have hρ : rk (X ∩ Vs κ) ∈ κ := (mem_Vs hl.1).1 (hS.mem_Vs (SmallCard.subset
    (fun z hz => (mem_inter.1 hz).1) hXκ) fun z hz => (mem_inter.1 hz).2)
  have hVρ : Vs (rk (X ∩ Vs κ)) ⊆ Vs κ := isTrans_Vs hl.1 _ (Vs_mem_Vs hl hρ)
  have hXF : SizeLt (FinSeq X) κ := by
    obtain ⟨α, hα, h3⟩ := hXκ
    have h4 := hl.1.union_mem hα hS.2.1
    exact ⟨_, h4, FinSeq_leC_of_leC_ord (h3.trans (leC_of_subset fun z hz =>
      mem_union.2 (.inl hz))) (hl.1.mem h4) fun z hz => mem_union.2 (.inr hz)⟩
  have h3 := hU.ball (hS.prod hXF hS.omega_lt) (R := fun p S =>
      app (app e (opair S (pfst p))) (psnd p) ∈ Vs (rk (X ∩ Vs κ)) →
        app (app e (opair S (pfst p))) (psnd p) ∈ X) fun p hp => by
    obtain ⟨s, k, hs, hk, rfl⟩ := mem_prod.1 hp
    rcases hU.ae_or_not (fun S => app (app e (opair S (pfst (opair s k)))) (psnd (opair s k)) ∈
      Vs (rk (X ∩ Vs κ))) with h4 | h4
    · obtain ⟨y, hy, h5⟩ := hU.exists_const hωκ (hκ.sizeLt_Vs hρ) h4
      refine hU.ae_mono h5 fun S _ h6 _ => ?_
      rw [h6, (hf _ (opair_mem_prod.2 ⟨FinSeq_subset hXW s hs, hk⟩)).2 y (hVρ y hy) h5]
      exact hXf s hs k hk
    · exact hU.ae_mono h4 fun S _ h5 h6 => (h5 h6).elim
  obtain ⟨S, hSI, hXS, h4⟩ := hU.exists_of_ae (hU.ae_and hωκ (hU.ball hXκ (R := fun z S => z ∈ S)
    fun z hz => hfine z (hXW z hz)) h3)
  -- the closure of `X` under `F_S` is bad
  obtain ⟨h5, h6, h7⟩ := hr S hSI
  have hXX := subset_seqHull (f := app r S) hXS
  have hHS : seqHull (app r S) S X ⊆ S := seqHull_subset
  have hHc := closedSeq_seqHull (S := X) h5
  refine h7 (seqHull (app r S) S X) (mem_badSet.2 ⟨?_, hS.sizeLt_seqHull h5 hXS hXκ,
    hgE _ (Subset.trans hHS (hI S hSI).1) (h6 _ hHS hHc), hXX D hDX, ?_, fun h8 =>
      hXs (mem_sp_of_subset hXκ hXe hDX hXX (fun z hz hzρ => ?_) h8)⟩) hHS hHc
  · cases o with
    | none => exact mem_power.2 (Subset.trans hHS (hI S hSI).1)
    | some γ =>
      obtain ⟨-, h8, h9⟩ := mem_pkEq.1 hXo
      exact mem_pkEq.2 ⟨Subset.trans hHS (hI S hSI).1,
        seqHull_leC h5 hXS (ho γ rfl).1.1 (ho γ rfl).2 h8, h9.trans (leC_of_subset hXX)⟩
  · cases o with
    | none => trivial
    | some γ =>
      exact LeC.trans hXt (leC_of_subset fun z hz =>
        mem_inter.2 ⟨hXX z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)
  · obtain ⟨s, hs, h9⟩ := exists_mem_seqHull_ran h5 hXS hz
    have hsS := FinSeq_subset hXS s hs
    have h10 := he (opair S s) (opair_mem_prod.2 ⟨hSI, FinSeq_subset hXW s hs⟩)
    rw [pfst_opair, psnd_opair] at h10
    obtain ⟨k, hk, rfl⟩ := h10 hsS z h9
    have h11 := h4 (opair s k) (opair_mem_prod.2 ⟨hs, hk⟩)
    rw [pfst_opair, psnd_opair] at h11
    exact h11 hzρ

/-! ### The remark after Exercise 3.15
-/

/-- A set of size less than `κ` has an injection in `V_κ` that is the identity on a given transitive
element of `V_κ`. -/
theorem exists_inj_Vs_fixing {S T : V} (hκ : IsLim κ) (hSκ : SizeLt S κ) (hT : IsTrans T)
    (hTκ : T ∈ Vs κ) : ∃ e, (∀ z, z ∈ S → app e z ∈ Vs κ) ∧
      (∀ z, z ∈ S → ∀ z', z' ∈ S → app e z = app e z' → z = z') ∧
      ∀ z, z ∈ S → z ∈ T → app e z = z := by
  obtain ⟨α, hα, i, hi, hinj⟩ := hSκ
  have hne : ∀ y, opair T y ∉ T := fun y h => by
    have h1 : upair T T ∈ T := hT _ h _ (by simp [opair])
    exact mem_irrefl T (hT _ h1 _ (by simp))
  obtain ⟨e, -, he⟩ := exists_fn (R := fun z y => (z ∈ T → y = z) ∧
      (z ∉ T → y = opair T (app i z))) S fun z _ => by
    by_cases h : z ∈ T
    · exact ⟨z, fun _ => rfl, fun h' => (h' h).elim⟩
    · exact ⟨_, fun h' => (h h').elim, fun _ => rfl⟩
  refine ⟨e, fun z hz => ?_, fun z hz z' hz' h => ?_, fun z hz hzT => (he z hz).1 hzT⟩
  · by_cases h : z ∈ T
    · rw [(he z hz).1 h]; exact isTrans_Vs hκ.1 _ hTκ z h
    · rw [(he z hz).2 h]
      exact opair_mem_Vs hκ hTκ (ord_mem_Vs hκ (hκ.1.trans (hi.app_mem hz) hα))
  · by_cases h1 : z ∈ T <;> by_cases h2 : z' ∈ T
    · rwa [(he z hz).1 h1, (he z' hz').1 h2] at h
    · rw [(he z hz).1 h1, (he z' hz').2 h2] at h
      exact (hne _ (h ▸ h1)).elim
    · rw [(he z hz).2 h1, (he z' hz').1 h2] at h
      exact (hne _ (h ▸ h2)).elim
    · rw [(he z hz).2 h1, (he z' hz').2 h2] at h
      exact hinj z z' hz hz' (opair_inj.1 h).2

/-- If `Y` is closed under a function `e` on `S` and under a right inverse of it, then the trace of
`Y` on `e[S]` is the image of its trace on `S`. -/
theorem inter_repl_app {S Y e e' : V}
    (he' : ∀ y, y ∈ repl S (app e) → app e' y ∈ S ∧ app e (app e' y) = y)
    (h1 : ∀ z, z ∈ Y → z ∈ S → app e z ∈ Y)
    (h2 : ∀ y, y ∈ Y → y ∈ repl S (app e) → app e' y ∈ Y) :
    Y ∩ repl S (app e) = repl (Y ∩ S) (app e) := ext fun y => by
  rw [mem_inter, mem_repl (x := Y ∩ S) (by prove_def)]
  refine ⟨fun ⟨hy, hyS⟩ => ⟨_, mem_inter.2 ⟨h2 y hy hyS, (he' y hyS).1⟩, (he' y hyS).2.symm⟩,
    fun ⟨z, hz, h⟩ => ?_⟩
  obtain ⟨hzY, hzS⟩ := mem_inter.1 hz
  exact h ▸ ⟨h1 z hzY hzS, mem_repl_of_mem hzS (by prove_def)⟩

/-- **After Exercise 3.15**, for both kinds of towers. -/
theorem IsStronglyCompact.isSemiProperFor (hκ : IsStronglyCompact κ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ κ) (hD : PredenseIn o κ D) :
    IsSemiProperFor o κ D := by
  by_contra hcon
  have hκi := hκ.isMeasurable.isInacc
  have hS := hκi.smallCard
  have hl := hκi.1.1
  have hWW : Vs κ ⊆ Vs (succ κ) := Vs_mono hl.1 hl.1.succ fun z hz => mem_succ.2 (.inl hz)
  have hγκ : ∀ γ, o = some γ → γ ∈ κ := fun γ hγ => (ho γ hγ).2.2
  obtain ⟨ha, haU⟩ := stat_badSet (fun z hz => (mem_tow.1 (hD.1 z hz)).1) hγκ hcon
  rw [Stat, haU] at ha
  obtain ⟨g, hg, hgE⟩ := remark1_2_mem (isStatIn_iff.1 ha).1
  obtain ⟨γ₀, hγ₀, hγ₁⟩ : ∃ γ₀, γ₀ ∈ κ ∧ ∀ γ, o = some γ → γ = γ₀ := by
    cases o with
    | none => exact ⟨∅, empty_mem_lim hl, fun γ h => by cases h⟩
    | some γ => exact ⟨γ, hγκ γ rfl, fun γ' h => (Option.some.inj h).symm⟩
  have hγV : γ₀ ⊆ Vs κ := fun z hz => ord_mem_Vs hl (hl.1.trans hz hγ₀)
  -- the ultrafilter
  let I : V := sep (power (Vs (succ κ))) fun S => SizeLt S κ ∧ ClosedSeq g S ∧ γ₀ ⊆ S ∧
    ∃ β, β ∈ κ ∧ S ∩ Vs κ = Vs β
  have hI : ∀ S, S ∈ I ↔ S ⊆ Vs (succ κ) ∧ SizeLt S κ ∧ ClosedSeq g S ∧ γ₀ ⊆ S ∧
      ∃ β, β ∈ κ ∧ S ∩ Vs κ = Vs β := fun S => by rw [mem_sep (by prove_def), mem_power]
  obtain ⟨U, hEU, hU⟩ : ∃ U, repl (Vs (succ κ)) (fun z => sep I fun S => z ∈ S) ⊆ U ∧
      IsComplUF U κ I := by
    refine hκ.exists_isComplUF (fun A hA => ?_) fun E hE hEκ => ?_
    · obtain ⟨z, -, rfl⟩ := (mem_repl (by prove_def)).1 hA
      exact fun S hS => ((mem_sep (by prove_def)).1 hS).1
    · obtain ⟨r, -, hr⟩ := exists_fn (R := fun A z => z ∈ Vs (succ κ) ∧ A = sep I fun S => z ∈ S) E
        fun A hA => (mem_repl (by prove_def)).1 (hE A hA)
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := exists_closed_inter_eq_Vs (t := repl E (app r) ∪ γ₀) hκi hg
        (fun z hz => by
          rcases mem_union.1 hz with hz | hz
          · obtain ⟨A, hA, rfl⟩ := (mem_repl (by prove_def)).1 hz
            exact (hr A hA).1
          · exact hWW z (hγV z hz))
        (hS.union (SmallCard.repl (by prove_def) hEκ) ⟨γ₀, hγ₀, .refl _⟩)
      have h6 := (hI S).2 ⟨h1, h2, h3, fun z hz => h4 z (mem_union.2 (.inr hz)), h5⟩
      refine ⟨S, h6, fun A hA => ?_⟩
      rw [(hr A hA).2]
      exact (mem_sep (by prove_def)).2 ⟨h6, h4 _ (mem_union.2 (.inl
        (mem_repl_of_mem hA (by prove_def))))⟩
  -- the set `S` and the injection
  obtain ⟨S, hSI, hSa⟩ := exists_stat_badSet_subsets hκi hU
    (fun S hS => ⟨((hI S).1 hS).1, ((hI S).1 hS).2.2.1⟩)
    (fun z hz => hEU _ (mem_repl_of_mem hz (by prove_def))) hgE
    (fun γ hγ => ⟨(ho γ hγ).1, (ho γ hγ).2.1⟩) ha
  obtain ⟨hSW, hSκ, hSg, hγS, β, hβ, hSβ⟩ := (hI S).1 hSI
  have hS0 : S ≠ ∅ := nonempty_iff.2 ⟨_, app_empty_mem hSg⟩
  obtain ⟨e, he, hinj, hid⟩ := exists_inj_Vs_fixing hl hSκ (hl.1.mem hγ₀).1 (ord_mem_Vs hl hγ₀)
  obtain ⟨e', -, he'⟩ := exists_fn (R := fun y x => x ∈ S ∧ app e x = y) (repl S (app e))
    fun y hy => ((mem_repl (by prove_def)).1 hy).imp fun x hx => ⟨hx.1, hx.2.symm⟩
  let S' : V := repl S (app e)
  have heS : ∀ {z}, z ∈ S → app e z ∈ S' := fun hz => mem_repl_of_mem hz (by prove_def)
  have hS'V : S' ⊆ Vs κ := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact he z hz
  have hS'κ : S' ∈ Vs κ := hS.mem_Vs (SmallCard.repl (by prove_def) hSκ) hS'V
  -- the image `c` of the set of the bad submodels that are subsets of `S`
  let c : V := repl (sep (badSet o κ D) fun X => X ⊆ S) fun X => repl X (app e)
  have hc : ∀ x, x ∈ c ↔ ∃ X, X ∈ badSet o κ D ∧ X ⊆ S ∧ x = repl X (app e) := fun x => by
    rw [mem_repl (by prove_def)]
    exact exists_congr fun X => by rw [mem_sep (by prove_def), and_assoc]
  have hcS : IsStatIn (power S') S' c := by
    refine isStatIn_iff.2 ⟨nonempty_iff.2 ((nonempty_iff.1 hS0).imp' (app e) fun z => heS),
      fun x hx => ?_, fun F hF => ?_⟩
    · obtain ⟨X, -, hXS, rfl⟩ := (hc x).1 hx
      exact mem_power.2 fun y hy => by
        obtain ⟨z, hz, rfl⟩ := (mem_repl (by prove_def)).1 hy
        exact heS (hXS z hz)
    · have hST : S ⊆ S ∪ S' := fun z hz => mem_union.2 (.inl hz)
      have hST' : S' ⊆ S ∪ S' := fun z hz => mem_union.2 (.inr hz)
      have hT0 : S ∪ S' ≠ ∅ := nonempty_iff.2 ((nonempty_iff.1 hS0).imp hST)
      obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_inter hST' hF
      obtain ⟨f₂, hf₂, h2⟩ := exists_seq_of_app (X := S ∪ S') (Z := S) (g := e) hT0
        fun z hz _ => hST' _ (heS hz)
      obtain ⟨f₃, hf₃, h3⟩ := exists_seq_of_app (X := S ∪ S') (Z := S') (g := e') hT0
        fun y hy _ => hST _ (he' y hy).1
      obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf₂ hf₃
      obtain ⟨f, hf, h5⟩ := exists_closedSeq_and hf₁ hf₄
      obtain ⟨G, hG, h6⟩ := exists_closedSeq_lift hS0 hST hf
      obtain ⟨X, hX, hXS, hXG⟩ := hSa G hG
      obtain ⟨B, hB, hBf, -, hBX, -⟩ := h6 X hXS hXG
      obtain ⟨h7, h8⟩ := h5 B hB hBf
      obtain ⟨h9, h10⟩ := h4 B hB h8
      have h11 := inter_repl_app he' (h2 B hB h9) (h3 B hB h10)
      rw [hBX] at h11
      exact ⟨repl X (app e), (hc _).2 ⟨X, hX, hXS, rfl⟩,
        mem_power.2 fun z hz => (mem_inter.1 (h11 ▸ hz)).2, h11 ▸ h1 B h7⟩
  obtain ⟨hcs, hcU⟩ := hcS.stat
  have hsize : ∀ {X}, X ⊆ S → X ≼ᶜ repl X (app e) := fun hX =>
    leC_of (F := app e) (fun z hz => mem_repl_of_mem hz (by prove_def)) fun z z' hz hz' h =>
      hinj z (hX z hz) z' (hX z' hz') h
  have hcT : c ∈ tow o κ := by
    refine mem_tow.2 ⟨isTrans_mem_Vs hl hcS.2.1 (power_mem_Vs hl hS'κ), hcs, fun x hx => ?_⟩
    have hx' := hcS.2.1 x hx
    rw [hcU]
    cases o with
    | none => exact hx'
    | some γ =>
      obtain ⟨X, hX, hXS, rfl⟩ := (hc x).1 hx
      obtain ⟨-, h1, h2⟩ := mem_pkEq.1 (mem_badSet.1 hX).1
      exact mem_pkEq.2 ⟨mem_power.1 hx', (repl_leC X (by prove_def)).trans h1,
        h2.trans (hsize hXS)⟩
  obtain ⟨b, hb, d, hd, hdc, hdb⟩ := hD.2 c hcT fun γ hγ => by
    obtain rfl := hγ₁ γ hγ
    subst hγ
    have h1 : ∀ {X z}, X ⊆ S → z ∈ X → z ∈ γ → z ∈ repl X (app e) := fun {X z} hX hz hzγ => by
      rw [← hid z (hX z hz) hzγ]; exact mem_repl_of_mem hz (by prove_def)
    rw [Pr, sUnion_pkEq_self, hcU]
    refine ⟨fun z hz => h1 (Subset.refl _) (hγS z hz) hz, fun x hx => ?_⟩
    obtain ⟨X, hX, hXS, rfl⟩ := (hc x).1 hx
    exact mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, leC_of_subset fun z hz => (mem_inter.1 hz).2,
      LeC.trans (mem_badSet.1 hX).2.2.2.2.1 (leC_of_subset fun z hz => mem_inter.2
        ⟨h1 hXS (mem_inter.1 hz).1 (mem_inter.1 hz).2, (mem_inter.1 hz).2⟩)⟩
  -- a set `Y` that captures `b`
  have hbV := (mem_tow.1 (hD.1 b hb)).1
  have hW0 := (isStatIn_iff.1 ha).1
  obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_const (hWW b hbV)
  obtain ⟨f₂, hf₂, h2⟩ := exists_seq_of_app (X := Vs (succ κ)) (Z := S) (g := e) hW0
    fun z hz _ => hWW _ (he z hz)
  obtain ⟨f₃, hf₃, h3⟩ := exists_seq_of_app (X := Vs (succ κ)) (Z := S') (g := e') hW0
    fun y hy _ => hSW _ (he' y hy).1
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf₂ hf₃
  obtain ⟨f₅, hf₅, h5⟩ := exists_closedSeq_and hf₁ hf₄
  obtain ⟨f, hf, h6⟩ := exists_closedSeq_and hg hf₅
  have hdT := mem_tow.1 hd
  obtain ⟨Y, hY, hYd, hYf⟩ := hdT.2.1.exists_closed_trace (U := Vs (succ κ))
    (fun z hz => hWW z (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl hdT.1) z hz)) hf
  obtain ⟨h7, h8⟩ := h6 Y hY hYf
  obtain ⟨h9, h10⟩ := h5 Y hY h8
  obtain ⟨h11, h12⟩ := h4 Y hY h10
  have h13 : Y ∩ sUnion c ∈ c := by rw [← inter_inter_of hdc.1]; exact hdc.2 _ hYd
  have h14 : Y ∩ sUnion b ∈ b := by rw [← inter_inter_of hdb.1]; exact hdb.2 _ hYd
  rw [hcU, inter_repl_app he' (h2 Y hY h11) (h3 Y hY h12)] at h13
  obtain ⟨X, hX, hXS, hYX⟩ := (hc _).1 h13
  have hXY : Y ∩ S = X := by
    have h15 : ∀ {A B z}, A ⊆ S → B ⊆ S → repl A (app e) = repl B (app e) → z ∈ A → z ∈ B :=
      fun {A B z} hA hB h hz => by
        obtain ⟨z', hz', h16⟩ := (mem_repl (by prove_def)).1
          (h ▸ mem_repl_of_mem (F := app e) hz (by prove_def))
        rwa [hinj z (hA z hz) z' (hB z' hz') h16]
    have h16 : Y ∩ S ⊆ S := fun z hz => (mem_inter.1 hz).2
    exact ext fun z => ⟨h15 h16 hXS hYX, h15 hXS h16 hYX.symm⟩
  obtain ⟨-, hXκ, hXe, hDX, -, hXs⟩ := mem_badSet.1 hX
  refine hXs (mem_sp.2 ⟨⟨hXe.1, hXκ⟩, hXe, hDX, Y, hgE Y hY h7, fun z hz =>
    (mem_inter.1 (hXY.symm ▸ hz)).1, endExtends_inter_Vs (fun z hz =>
      (mem_inter.1 (hXY.symm ▸ hz)).1) fun z hz _ hzρ => ?_, b, hb, h1 Y h9, h14⟩)
  -- the elements of `Y` below the rank of `X ∩ V_κ` belong to `S`
  have h15 : rk (X ∩ Vs κ) ⊆ β := rk_subset (hl.1.mem hβ) fun y hy =>
    (mem_Vs (hl.1.mem hβ)).1 (hSβ ▸ mem_inter.2 ⟨hXS y (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩)
  have h16 := Vs_mono (isOrd_rk _) (hl.1.mem hβ) h15 z hzρ
  rw [← hSβ] at h16
  exact hXY ▸ mem_inter.2 ⟨hz, (mem_inter.1 h16).1⟩

end Larson2012
