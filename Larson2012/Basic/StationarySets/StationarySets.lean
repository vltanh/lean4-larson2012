module

public import Larson2012.Basic.StationarySets.ClosedSequences

/-!
# Stationary sets: projections, lifts and normality

* `IsStatIn.proj`, `IsStatIn.lift`, `IsStatIn.lift_pkEq`: the projection lemma, downward and upward,
  for the subsets of `P(X)` and of `[X]^κ`.
* `Stat.of_pr`: a set that contains the projections of the elements of a stationary set is
  stationary.
* `isStatIn_iff_power`, `IsStatIn.to_power`, `Stat.isStatIn`: stationarity in `P(X)` and in a
  subset of `P(X)`.
* `Stat.club`: the elements of a stationary set in a club form a stationary set.
* `Stat.fodor`: normality. `Stat.exists_const`: normality for a relation that holds on a club.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {a b X : V}

/-- A set that is stationary in some `S ⊆ P(X)` is stationary in `P(X)`. -/
theorem IsStatIn.to_power {S : V} (h : IsStatIn S X a) : IsStatIn (power X) X a := by
  obtain ⟨h1, h2, h3⟩ := isStatIn_iff.1 h
  refine isStatIn_iff.2 ⟨h1, h2, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h3 f hf
  exact ⟨A, hA, h2 A hA, hcl⟩

/-- A stationary set is stationary in every `S` that contains it. -/
theorem Stat.isStatIn {S : V} (h : Stat a) (hS : a ⊆ S) : IsStatIn S (sUnion a) a := by
  obtain ⟨h1, h2, h3⟩ := isStatIn_iff.1 h
  refine isStatIn_iff.2 ⟨h1, h2, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h3 f hf
  exact ⟨A, hA, hS A hA, hcl⟩

theorem Stat.ne_empty (h : Stat a) : ∃ A, A ∈ a := by
  obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h).1
  obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
  exact ⟨A, hA⟩

/-- The union of a set of subsets of `X` that contains the traces on `X` of the elements of `a`. -/
theorem sUnion_eq_of_pr (h : X ⊆ sUnion a) (hb : b ⊆ power X)
    (h' : ∀ A, A ∈ a → A ∩ X ∈ b) : sUnion b = X := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (hb A hA) z hz
  · obtain ⟨A, hA, hzA⟩ := mem_sUnion.1 (h z hz)
    exact mem_sUnion.2 ⟨_, h' A hA, mem_inter.2 ⟨hzA, hz⟩⟩

end ZF

section ZFC

variable [IsZFC V] {X Y a b κ : V}

/-- For a set of elements of `S`, being stationary in `S` is being stationary in `P(X)`. -/
theorem isStatIn_iff_power {S X a : V} (hS : S ⊆ power X) (ha : a ⊆ S) :
    IsStatIn S X a ↔ IsStatIn (power X) X a := by
  simp only [isStatIn_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun f _ => ?_
  exact exists_congr fun A => ⟨fun h => ⟨h.1, hS _ h.2.1, h.2.2⟩, fun h => ⟨h.1, ha _ h.1, h.2.2⟩⟩

theorem IsStatIn.mono {S X a b : V} (h : IsStatIn S X a) (hab : a ⊆ b) (hb : b ⊆ power X) :
    IsStatIn S X b :=
  ⟨h.1, hb, fun c hc => by
    obtain ⟨A, h1, h2⟩ := h.2.2 c hc
    exact ⟨A, hab A h1, h2⟩⟩

/-- A stationary subset of `P(X)` has the union `X`. -/
theorem IsStatIn.sUnion_eq (h : IsStatIn (power X) X a) : sUnion a = X := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (h.2.1 A hA) z hz
  · obtain ⟨A, hA, -, hcl⟩ := (isStatIn_iff.1 h).2.2 (lam (FinSeq X) fun _ => z)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz)
    have h1 := app_empty_mem hcl
    rw [app_lam (empty_mem_FinSeq X)] at h1
    exact mem_sUnion.2 ⟨A, hA, h1⟩

/-- A stationary subset of `P(X)` is stationary in the sense of `Stat`, with the union `X`. -/
theorem IsStatIn.stat {X a : V} (h : IsStatIn (power X) X a) : Stat a ∧ sUnion a = X := by
  have h1 := h.sUnion_eq
  exact ⟨by rw [Stat, h1]; exact h, h1⟩

/-! ### The projection lemma -/

/-- **The projection lemma**, downward: the traces on `X ⊆ Y` of the elements of a stationary subset
of `P(Y)` form a stationary subset of `P(X)`. A function on the finite sequences of elements of `X`
is extended to those of `Y`. -/
theorem IsStatIn.proj (hX : X ≠ ∅) (hXY : X ⊆ Y) (ha : IsStatIn (power Y) Y a) :
    IsStatIn (power X) X (repl a fun B => B ∩ X) := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  refine isStatIn_iff.2 ⟨hX, fun A hA => ?_, fun f hf => ?_⟩
  · obtain ⟨B, -, rfl⟩ := (mem_repl).1 hA
    exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  · -- an extension of `f` to the finite sequences of elements of `Y`
    obtain ⟨B, hB, -, hcl⟩ := (isStatIn_iff.1 ha).2.2
      (lam (FinSeq Y) fun s => if s ∈ FinSeq X then app f s else x₀)
      ((isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]
        split_ifs with h
        exacts [hXY _ (hf.app_mem h), hXY _ hx₀])
    refine ⟨B ∩ X, (mem_repl).2 ⟨B, hB, rfl⟩,
      mem_power.2 fun z hz => (mem_inter.1 hz).2, fun s hs => ?_⟩
    have h1 : s ∈ FinSeq X := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
    have h2 := hcl s (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    rw [app_lam (FinSeq_subset hXY s h1), ite_eq_left h1] at h2
    exact mem_inter.2 ⟨h2, hf.app_mem h1⟩

/-- **The projection lemma**, upward: for a stationary subset `a` of `P(X)` and `X ⊆ Y`, the set of
the subsets of `Y` with a trace in `a` is stationary in `P(Y)`. -/
theorem IsStatIn.lift (hXY : X ⊆ Y) (ha : IsStatIn (power X) X a) :
    IsStatIn (power Y) Y (sep (power Y) fun B => B ∩ X ∈ a) := by
  obtain ⟨hX, -, ha⟩ := isStatIn_iff.1 ha
  refine isStatIn_iff.2 ⟨ne_empty_of_subset hX hXY, fun B hB => ((mem_sep).1 hB).1, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_lift hX hXY hf
  obtain ⟨A, hA, hAX, hcl⟩ := ha g hg
  obtain ⟨B, hB, h2, -, h3, -⟩ := h1 A (mem_power.1 hAX) hcl
  exact ⟨B, (mem_sep).2 ⟨mem_power.2 hB, h3 ▸ hA⟩, mem_power.2 hB, h2⟩

/-- **The projection lemma**, upward for `[X]^κ`, where `κ` is an infinite cardinal. -/
theorem IsStatIn.lift_pkEq (hκ : IsCard κ) (hω : omega ⊆ κ) (hXY : X ⊆ Y)
    (ha : IsStatIn (pkEq X κ) X a) :
    IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) := by
  obtain ⟨hX, -, ha⟩ := isStatIn_iff.1 ha
  refine isStatIn_iff.2 ⟨ne_empty_of_subset hX hXY,
    fun B hB => mem_power.2 (mem_pkEq.1 ((mem_sep).1 hB).1).1, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_lift hX hXY hf
  obtain ⟨A, hA, hAX, hcl⟩ := ha g hg
  obtain ⟨hAX, h2, h3⟩ := mem_pkEq.1 hAX
  obtain ⟨B, hB, h4, h5, h6, h7⟩ := h1 A hAX hcl
  have h8 : B ∈ pkEq Y κ := mem_pkEq.2 ⟨hB, h7 κ hκ.1 hω h2, h3.trans (leC_of_subset h5)⟩
  exact ⟨B, (mem_sep).2 ⟨h8, h6 ▸ hA⟩, h8, h4⟩

/-- A set that contains the projections of the elements of a stationary set is stationary. -/
theorem Stat.of_pr (ha : Stat a) (h : Pr a b) (hb : sUnion b ≠ ∅) : Stat b := by
  obtain ⟨-, -, h1⟩ := isStatIn_iff.1 (ha.proj hb h.1)
  refine stat_iff.2 ⟨hb, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h1 f hf
  obtain ⟨B, hB, rfl⟩ := (mem_repl (by prove_def)).1 hA
  exact ⟨_, h.2 B hB, hcl⟩

/-! ### Normality -/

/-- The closed elements of a stationary set form a stationary set with the same union. -/
theorem Stat.club {a g : V} (ha : Stat a) (hg : IsFunc g (FinSeq (sUnion a)) (sUnion a)) :
    Stat (sep a (ClosedSeq g)) ∧ sUnion (sep a (ClosedSeq g)) = sUnion a := by
  refine IsStatIn.stat (isStatIn_iff.2 ⟨(stat_iff.1 ha).1, fun Z hZ =>
    mem_power.2 (subset_sUnion ((mem_sep).1 hZ).1), fun f hf => ?_⟩)
  obtain ⟨k, hk, h1⟩ := exists_closedSeq_and hf hg
  obtain ⟨A, hA, h2⟩ := (stat_iff.1 ha).2 k hk
  obtain ⟨h3, h4⟩ := h1 A (subset_sUnion hA) h2
  exact ⟨A, (mem_sep).2 ⟨hA, h4⟩, mem_power.2 (subset_sUnion hA), h3⟩

/-- **Normality** of the stationary sets, which generalizes Fodor's lemma: a function `f` on a
stationary set `a` with `f(X) ∈ X` for all `X ∈ a` is constant on a stationary set. -/
theorem Stat.fodor {f : V} (ha : Stat a) (h : ∀ A, A ∈ a → app f A ∈ A) :
    ∃ z, z ∈ sUnion a ∧ IsStatIn (power (sUnion a)) (sUnion a) (sep a fun A => app f A = z) := by
  classical
  obtain ⟨h0, ha⟩ := stat_iff.1 ha
  obtain ⟨z₀, hz₀⟩ := nonempty_iff.1 h0
  by_contra hcon
  push Not at hcon
  -- the functions `g z`, and the function `h` with `h(z, y) = g z (y)`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun z g => IsFunc g (FinSeq (sUnion a)) (sUnion a) ∧
      ∀ A, A ∈ a → app f A = z → ¬ ClosedSeq g A) (sUnion a) fun z hz => by
    have h1 := hcon z hz
    rw [isStatIn_iff] at h1
    push Not at h1
    obtain ⟨g, hg, h1⟩ := h1 h0 fun A hA => mem_power.2 (subset_sUnion ((mem_sep).1 hA).1)
    exact ⟨g, hg, fun A hA hAz => h1 A ((mem_sep).2 ⟨hA, hAz⟩) (mem_power.2 (subset_sUnion hA))⟩
  obtain ⟨A, hA, hcl⟩ := ha (lam (FinSeq (sUnion a)) fun t => if t = ∅ then z₀ else
    app (app g (app t (sUnion (dom t)))) (rst t (sUnion (dom t))))
    ((isFn_lam _).isFunc fun t ht => by
      rw [app_lam ht]
      split_ifs with h1
      · exact hz₀
      · obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
        rcases omega_cases hk with rfl | ⟨m, hm, rfl⟩
        · exact (h1 (eq_empty_of_isFunc_empty ht)).elim
        · have hm' : m ∈ succ m := by simp
          rw [ht.dom_eq, sUnion_succ (isOrd_of_mem_omega hm).1]
          exact (hg _ (ht.app_mem hm')).1.app_mem
            (mem_FinSeq.2 ⟨m, hm, ht.rst fun z hz => mem_succ.2 (.inl hz)⟩))
  -- a contradiction for `z = f(A)`
  have hAU := subset_sUnion hA
  refine (hg _ (hAU _ (h A hA))).2 A hA rfl fun s hs => ?_
  have h2 := snoc_mem_FinSeq hs (h A hA)
  have h3 := hcl _ h2
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have h4 := isFunc_snoc hs (h A hA)
  have h5 : snoc s (app f A) ≠ ∅ :=
    nonempty_iff.2 ⟨_, (opair_mem_snoc hs).2 (.inr ⟨rfl, rfl⟩)⟩
  rwa [app_lam (FinSeq_subset hAU _ h2), ite_eq_right h5, h4.dom_eq,
    sUnion_succ (isOrd_of_mem_omega hk).1, app_snoc_last hs (h A hA), hs.rst_snoc (h A hA)] at h3

/-- **Normality** for a relation that holds on a club: if every closed set `Z` of the stationary set
`a` has an element `z` with `R z Z`, then the same `z` is suitable for stationarily many
`Z ∈ a`. -/
theorem Stat.exists_const {a g : V} (ha : Stat a) (hg : IsFunc g (FinSeq (sUnion a)) (sUnion a))
    {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ Z, Z ∈ a → ClosedSeq g Z → ∃ z, z ∈ Z ∧ R z Z) :
    ∃ z, z ∈ sUnion a ∧ Stat (sep a (R z)) ∧ sUnion (sep a (R z)) = sUnion a := by
  have hR' : ∀ {n : ℕ} {f k : (Fin n → V) → V}, DT f → DT k → DP fun c => R (f c) (k c) :=
    fun hf hk => DP.comp₂ hR hf hk
  obtain ⟨h2, h3⟩ := ha.club hg
  obtain ⟨f, hf, h4⟩ := exists_fn (R := fun Z z => z ∈ Z ∧ R z Z) (sep a (ClosedSeq g))
    (fun Z hZ => h Z ((mem_sep).1 hZ).1 ((mem_sep).1 hZ).2) (by prove_def)
  obtain ⟨z, hz, h5⟩ := h2.fodor fun Z hZ => (h4 Z hZ).1
  rw [h3] at hz h5
  have h6 := (h5.mono (b := sep a (R z)) (fun Z hZ => by
    obtain ⟨h6, h7⟩ := (mem_sep).1 hZ
    exact (mem_sep (by prove_def)).2 ⟨((mem_sep).1 h6).1, h7 ▸ (h4 Z h6).2⟩)
      fun Z hZ => mem_power.2 (subset_sUnion ((mem_sep (by prove_def)).1 hZ).1)).stat
  exact ⟨z, hz, h6⟩

end ZFC

end Larson2012
