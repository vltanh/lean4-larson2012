module

public import Larson2012.Tower
public import Larson2012.StationaryTower.StationarySets
public import Larson2012.Basic.SetTheory.CardinalArithmetic

/-!
# Stationary sets: clubs, normality, and lifts

* `Stat.club`: the elements of a stationary set in a club form a stationary set.
* `Stat.exists_const`: normality for a relation that holds on a club.
* `Suits.lift_mem`, `Suits.exists_lift`: the lift of a condition of a tower to a larger set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V}

/-! ### Closure functions and stationary sets -/

/-- Some function has only closed sets that contain a given element. -/
theorem exists_closedSeq_mem {X x : V} (hx : x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, ClosedSeq f A → x ∈ A :=
  ⟨lam (FinSeq X) fun _ => x, (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hx,
    fun A hA => by
      have h := app_empty_mem hA
      rwa [app_lam (F := fun _ => x) (empty_mem_FinSeq X)] at h⟩

/-- For a function on the finite sequences of elements of `X ⊆ Y` there is one on the finite
sequences of elements of `Y` such that the traces on `X` of its closed sets are closed. -/
theorem exists_closedSeq_inter {X Y f : V} (hXY : X ⊆ Y) (hf : IsFunc f (FinSeq X) X) :
    ∃ g, IsFunc g (FinSeq Y) Y ∧ ∀ A, ClosedSeq g A → ClosedSeq f (A ∩ X) := by
  obtain ⟨g, hg, h⟩ := exists_fn (R := fun s y => y ∈ X ∧ (s ∈ FinSeq X → y = app f s)) (FinSeq Y)
    fun s _ => by
      by_cases hs : s ∈ FinSeq X
      · exact ⟨app f s, hf.app_mem hs, fun _ => rfl⟩
      · exact ⟨app f ∅, hf.app_mem (empty_mem_FinSeq X), fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => hXY _ (h s hs).1, fun A hA s hs => ?_⟩
  have h1 : s ∈ FinSeq X := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
  have h2 := h s (FinSeq_subset hXY s h1)
  rw [← h2.2 h1]
  exact mem_inter.2 ⟨hA s (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs), h2.1⟩

/-- For a set of elements of `S`, being stationary in `S` is being stationary in `P(X)`. -/
theorem isStatIn_iff_power {S X a : V} (hS : S ⊆ power X) (ha : a ⊆ S) :
    IsStatIn S X a ↔ IsStatIn (power X) X a := by
  simp only [isStatIn_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun f _ => ?_
  exact exists_congr fun A => ⟨fun h => ⟨h.1, hS _ h.2.1, h.2.2⟩, fun h => ⟨h.1, ha _ h.1, h.2.2⟩⟩

/-- A stationary subset of `P(X)` is stationary in the sense of `Stat`, with the union `X`. -/
theorem IsStatIn.stat {X a : V} (h : IsStatIn (power X) X a) : Stat a ∧ sUnion a = X := by
  have h1 := stat_sUnion h
  exact ⟨by rw [Stat, h1]; exact h, h1⟩

theorem IsStatIn.mono {S X a b : V} (h : IsStatIn S X a) (hab : a ⊆ b) (hb : b ⊆ power X) :
    IsStatIn S X b :=
  ⟨h.1, hb, fun c hc => by
    obtain ⟨A, h1, h2⟩ := h.2.2 c hc
    exact ⟨A, hab A h1, h2⟩⟩

/-- The closed elements of a stationary set form a stationary set with the same union. -/
theorem Stat.club {a g : V} (ha : Stat a) (hg : IsFunc g (FinSeq (sUnion a)) (sUnion a)) :
    Stat (sep a (ClosedSeq g)) ∧ sUnion (sep a (ClosedSeq g)) = sUnion a := by
  refine IsStatIn.stat (isStatIn_iff.2 ⟨(stat_iff.1 ha).1, fun Z hZ =>
    mem_power.2 (subset_sUnion ((mem_sep).1 hZ).1), fun f hf => ?_⟩)
  obtain ⟨k, hk, h1⟩ := exists_closedSeq_and hf hg
  obtain ⟨A, hA, h2⟩ := (stat_iff.1 ha).2 k hk
  obtain ⟨h3, h4⟩ := h1 A (subset_sUnion hA) h2
  exact ⟨A, (mem_sep).2 ⟨hA, h4⟩, mem_power.2 (subset_sUnion hA), h3⟩

/-- A function whose closed sets contain the natural numbers. -/
theorem exists_closedSeq_omega {X : V} (hX : omega ⊆ X) : ∃ g, IsFunc g (FinSeq X) X ∧
    ∀ A, A ⊆ X → ClosedSeq g A → omega ⊆ A := by
  obtain ⟨g, hg, h⟩ := exists_closedSeq_all (X := X) (F := fun i => lam (FinSeq X) fun _ => i)
    (by prove_def) fun i hi => (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hX i hi
  refine ⟨g, hg, fun A hA hcl i hi => ?_⟩
  have h1 := app_empty_mem (h A hA hcl i hi)
  rwa [app_lam (F := fun _ => i) (empty_mem_FinSeq X)] at h1

/-- For a function `f` on a subset of `X` with values in `X` there is one on the finite sequences of
elements of `X` whose closed sets are closed under `f`. -/
theorem exists_closedSeq_app {X W f : V} (hW : W ⊆ X) (hX : X ≠ ∅) (hf : IsFunc f W X) :
    ∃ g, IsFunc g (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq g A → ∀ x, x ∈ A → x ∈ W → app f x ∈ A := by
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨g, hg, h⟩ := exists_fn (R := fun s y => y ∈ X ∧ (app s ∅ ∈ W → y = app f (app s ∅)))
    (FinSeq X) fun s _ => by
      by_cases hs : app s ∅ ∈ W
      · exact ⟨_, hf.app_mem hs, fun _ => rfl⟩
      · exact ⟨x₀, hx₀, fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => (h s hs).1, fun A hA hcl x hx hxW => ?_⟩
  have h0 : IsFunc (∅ : V) ∅ A :=
    ⟨fun p hp => (notMem_empty p hp).elim, fun a ha => (notMem_empty a ha).elim⟩
  have h1 : snoc ∅ x ∈ FinSeq A := snoc_mem_FinSeq (empty_mem_FinSeq A) hx
  have h2 : app (snoc ∅ x) ∅ = x := app_snoc_last h0 hx
  have h3 := (h _ (FinSeq_subset hA _ h1)).2 (h2.symm ▸ hxW)
  rw [h2] at h3
  exact h3 ▸ hcl _ h1

/-- **Normality** for a relation that holds on a club: if every closed set `Z` of the stationary set
`a` has an element `z` with `R z Z`, then the same `z` is suitable for stationary many `Z ∈ a`. -/
theorem Stat.exists_const {a g : V} (ha : Stat a) (hg : IsFunc g (FinSeq (sUnion a)) (sUnion a))
    {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ Z, Z ∈ a → ClosedSeq g Z → ∃ z, z ∈ Z ∧ R z Z) :
    ∃ z, z ∈ sUnion a ∧ Stat (sep a (R z)) ∧ sUnion (sep a (R z)) = sUnion a := by
  have hR' : ∀ {n : ℕ} {f k : (Fin n → V) → V}, DT f → DT k → DP fun c => R (f c) (k c) :=
    fun hf hk => DP.comp₂ hR hf hk
  obtain ⟨h2, h3⟩ := ha.club hg
  obtain ⟨f, hf, h4⟩ := exists_fn (R := fun Z z => z ∈ Z ∧ R z Z) (sep a (ClosedSeq g))
    (fun Z hZ => h Z ((mem_sep).1 hZ).1 ((mem_sep).1 hZ).2) (by prove_def)
  obtain ⟨z, hz, h5⟩ := lemma1_4 h2 hf fun Z hZ => (h4 Z hZ).1
  rw [h3] at hz h5
  have h6 := (h5.mono (b := sep a (R z)) (fun Z hZ => by
    obtain ⟨h6, h7⟩ := (mem_sep).1 hZ
    exact (mem_sep (by prove_def)).2 ⟨((mem_sep).1 h6).1, h7 ▸ (h4 Z h6).2⟩)
      fun Z hZ => mem_power.2 (subset_sUnion ((mem_sep (by prove_def)).1 hZ).1)).stat
  exact ⟨z, hz, h6⟩

/-! ### Levels of the cumulative hierarchy -/

section Levels

variable {β D d : V}

theorem mem_Vs_succ_of_subset (hβ : IsOrd β) (h : D ⊆ Vs β) : D ∈ Vs (succ β) := by
  rw [Vs_succ hβ]; exact mem_power.2 h

theorem Vs_subset_succ (hβ : IsOrd β) : Vs β ⊆ Vs (succ β) :=
  Vs_mono hβ hβ.succ fun _ h => mem_succ.2 (.inl h)

theorem sUnion_subset_Vs (hβ : IsOrd β) (h : d ∈ Vs β) : sUnion d ⊆ Vs β := fun z hz => by
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact isTrans_Vs hβ y (isTrans_Vs hβ d h y hy) z hz

theorem omega_leC_Vs (hβ : IsOrd β) (hω : omega ⊆ β) : omega ≼ᶜ Vs β :=
  leC_of_subset fun z hz => (mem_Vs hβ).2 (by
    rw [rk_ord (isOrd_of_mem_omega hz)]; exact hω z hz)

/-- A set that injects into `V_β` has size less than `|V_{β+1}|`. -/
theorem not_Vs_succ_leC (hβ : IsOrd β) {X : V} (h : X ≼ᶜ Vs β) : ¬ Vs (succ β) ≼ᶜ X := fun h' => by
  rw [Vs_succ hβ] at h'
  exact not_power_leC _ (h'.trans h)

/-- An infinite set has the size of an infinite cardinal. -/
theorem exists_infinite_card {c : V} (hc : omega ≼ᶜ c) :
    ∃ μ, IsCard μ ∧ omega ⊆ μ ∧ c ≼ᶜ μ ∧ μ ≼ᶜ c := by
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card c
  exact ⟨μ, hμ, (hμ.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 μ h (hc.trans h1), h1, h2⟩

theorem singleton_leC {x κ : V} (hω : omega ⊆ κ) : upair x x ≼ᶜ κ :=
  leC_of (F := fun _ => ∅) (fun _ _ => hω _ empty_mem_omega) fun a b ha hb _ => by
    rw [mem_upair, or_self] at ha hb; rw [ha, hb]

/-- The closure of a subset `A` of a closed set `X` under a function: it is contained in `X`. -/
theorem exists_closedSeq_sub {f X Y A κ : V} (hf : IsFunc f (FinSeq Y) Y) (hXY : X ⊆ Y)
    (hX : ClosedSeq f X) (hA : A ⊆ X) (hκ : IsOrd κ) (hω : omega ⊆ κ) (h : A ≼ᶜ κ) :
    ∃ B, A ⊆ B ∧ B ⊆ X ∧ ClosedSeq f B ∧ B ≼ᶜ κ := by
  have h1 : FinSeq X ⊆ FinSeq Y := FinSeq_subset hXY
  have h2 : ∀ {s}, s ∈ FinSeq X → app (rst f (FinSeq X)) s = app f s := fun hs =>
    hf.app_rst h1 hs
  obtain ⟨B, h3, h4, h5, h6⟩ := exists_closedSeq (f := rst f (FinSeq X)) (X := X)
    ((hf.rst h1).isFn.isFunc fun s hs => by rw [h2 hs]; exact hX s hs) hA hκ hω h
  exact ⟨B, h3, h4, fun s hs => by
    have := h5 s hs
    rwa [h2 (FinSeq_subset h4 s hs)] at this, h6⟩

end Levels

/-! ### Lifts of conditions -/

theorem pkEq_subset (X κ : V) : pkEq X κ ⊆ power X := fun _ hA => mem_power.2 (mem_pkEq.1 hA).1

/-- The lift of a condition of a tower to a larger set is stationary. -/
theorem Suits.isStatIn_lift (h : Suits o α) {a Y : V} (ha : a ∈ tow o α) (hY : sUnion a ⊆ Y) :
    IsStatIn (power Y) Y (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) := by
  obtain ⟨-, h2, h3⟩ := mem_tow.1 ha
  cases o with
  | none => exact lemma1_3_2 hY h2
  | some κ =>
    obtain ⟨h4, h5, -⟩ := h.size κ rfl
    have h6 : κ ≼ᶜ sUnion a := by
      obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h2).1
      obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
      exact (mem_pkEq.1 (h3 A hA)).2.2.trans (leC_of_subset (subset_sUnion hA))
    exact (isStatIn_iff_power (pkEq_subset _ _) fun X hX => ((mem_sep).1 hX).1).1
      (lemma1_3_3 h4 h5 h6 hY ((isStatIn_iff_power (pkEq_subset _ _) h3).2 h2))

/-- The lift of a condition of a tower to a larger set is a condition below it. -/
theorem Suits.lift_mem (h : Suits o α) {a Y : V} (ha : a ∈ tow o α) (hY : sUnion a ⊆ Y)
    (hYα : Y ∈ Vs α) : (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) ∈ tow o α ∧
      sUnion (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) = Y ∧
      Pr (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) a := by
  have hs : (sep (subs o Y) fun X => X ∩ sUnion a ∈ a) ⊆ subs o Y := fun X hX => ((mem_sep).1 hX).1
  obtain ⟨h1, h2⟩ := (h.isStatIn_lift ha hY).stat
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans hs (subs_subset _ _))
    (power_mem_Vs h.lim hYα), h1, by rw [h2]; exact hs⟩, h2, by rw [h2]; exact hY,
    fun X hX => ((mem_sep).1 hX).2⟩

/-- Every condition `e` of a tower has a condition below it whose union is `⋃ e ∪ Y`. -/
theorem Suits.exists_lift (h : Suits o α) {e Y : V} (he : e ∈ tow o α) (hY : Y ∈ Vs α) :
    ∃ b, b ∈ tow o α ∧ sUnion b = sUnion e ∪ Y ∧ Pr b e :=
  ⟨_, h.lift_mem he (fun _ hz => mem_union.2 (.inl hz))
    (union_mem_Vs h.lim (sUnion_mem_Vs h.lim (mem_tow.1 he).1) hY)⟩

/-- If the trace of `Z` on `U` has the size that the tower asks for, then so has the trace on a
larger set `W`. -/
theorem inter_mem_subs {Z U W E : V} (hZ : Z ∈ subs o E) (hU : U ⊆ W) (h : Z ∩ U ∈ subs o U) :
    Z ∩ W ∈ subs o W := by
  cases o with
  | none => exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  | some κ =>
    refine mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2,
      (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (mem_pkEq.1 hZ).2.1,
      (mem_pkEq.1 h).2.2.trans (leC_of_subset fun z hz => ?_)⟩
    exact mem_inter.2 ⟨(mem_inter.1 hz).1, hU z (mem_inter.1 hz).2⟩

theorem upair_mem_fins {X x y : V} (hx : x ∈ X) (hy : y ∈ X) : upair x y ∈ fins X := by
  rw [show upair x y = upair x x ∪ upair y y from ext fun z => by simp]
  exact union_mem_fins (singleton_mem_fins hx) (singleton_mem_fins hy)

end Larson2012
