module

public import Larson2012.Basic.SetTheory.SeqHull
public import Larson2012.StationaryTower.StationarySets
public import Larson2012.Basic.StationaryTower.Defs
public import SetModel.SetTheory.Club

/-!
# Splitting a condition into many incompatible conditions

Let `c` be a stationary set and let `ρ` be a regular cardinal above `|⋃ c|`. For a stationary set
`S ⊆ ρ` of ordinals of countable cofinality the set of the `X ⊆ Y` with `X ∩ ⋃ c ∈ c` and
`sup (X ∩ ρ) ∈ S` is stationary (`isStatIn_supLift`), where `⋃ c ∪ ρ ⊆ Y`. With Solovay's splitting
of `ρ ∩ cof(ω)` into disjoint stationary sets, a condition splits into `ζ` pairwise incompatible
conditions for each `ζ < ρ` (`exists_incompatible_below`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- A finite subset of `W ∪ α`, `α ≠ 0`, is contained in `W ∪ (β + 1)` for some `β < α`. -/
theorem exists_subset_union_succ {W α t : V} (hα : IsOrd α) (h0 : ∃ β, β ∈ α)
    (ht : t ∈ fins (W ∪ α)) : ∃ β, β ∈ α ∧ t ⊆ W ∪ succ β := by
  refine fins_induction (P := fun t => ∃ β, β ∈ α ∧ t ⊆ W ∪ succ β) ?_ ?_ ht
  · obtain ⟨β, hβ⟩ := h0
    exact ⟨β, hβ, fun z hz => (notMem_empty z hz).elim⟩
  · rintro s x - hx ⟨β, hβ, h1⟩
    have key : ∃ γ, γ ∈ α ∧ x ∈ W ∪ succ γ := by
      rcases mem_union.1 hx with hx | hx
      · exact ⟨β, hβ, mem_union.2 (.inl hx)⟩
      · exact ⟨x, hx, mem_union.2 (.inr (by simp))⟩
    obtain ⟨γ, hγ, h2⟩ := key
    have h3 : ∀ δ, δ ∈ α → δ ⊆ β ∪ γ → succ δ ⊆ succ (β ∪ γ) := fun δ hδ h z hz => by
      have h4 := hα.mem (hα.union_mem hβ hγ)
      rcases mem_succ.1 hz with hz | rfl
      · exact mem_succ.2 (.inl (h z hz))
      · exact mem_succ.2 (((hα.mem hδ).mem_or_subset h4).imp_right (Subset.antisymm h))
    refine ⟨_, hα.union_mem hβ hγ, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact mem_union.2 ((mem_union.1 (h1 z hz)).imp_right
        (h3 β hβ (fun _ h => mem_union.2 (.inl h)) z))
    · rw [mem_upair, or_self] at hz
      subst hz
      exact mem_union.2 ((mem_union.1 h2).imp_right
        (h3 γ hγ (fun _ h => mem_union.2 (.inr h)) z))

end ZF

variable [IsZFC V] {ρ S W Y c : V}

/-- For a stationary set `S` of ordinals below the regular cardinal `ρ`, a set `W ⊆ Y` with
`|W| < ρ` and a function `f : Y^{<ω} → Y` there is a closed set `M ⊇ W` with `M ∩ ρ ∈ S`. -/
theorem exists_closed_inter_mem (hρ : SmallCard ρ) {f : V} (hf : IsFunc f (FinSeq Y) Y)
    (hW : W ⊆ Y) (hWρ : SizeLt W ρ) (hρY : ρ ⊆ Y) (hS : StatO ρ S) :
    ∃ M, W ⊆ M ∧ M ⊆ Y ∧ ClosedSeq f M ∧ M ∩ ρ ∈ S ∧ M ∩ ρ ∈ ρ ∧ M ∩ ρ ≠ ∅ := by
  have hO := hρ.isOrd
  have hWs : ∀ α, α ∈ ρ → W ∪ α ⊆ Y := fun α hα z hz => (mem_union.1 hz).elim (hW z) fun hz =>
    hρY z (hO.trans hz hα)
  have h1 : ∀ β, β ∈ ρ → SizeLt (seqHull f Y (W ∪ succ β)) ρ := fun β hβ => by
    obtain ⟨κ, hκ, h2⟩ := hWρ
    have h3 := hO.union_mem (hO.union_mem hκ (hρ.succ_mem hβ)) hρ.2.1
    have h4 : ∀ z, z ∈ omega → z ∈ κ ∪ succ β ∪ omega := fun z hz => mem_union.2 (.inr hz)
    refine ⟨_, h3, seqHull_leC hf (hWs _ (hρ.succ_mem hβ)) (hO.mem h3) h4
      (union_leC_ord (hO.mem h3) h4 (h2.trans (leC_of_subset fun z hz => ?_))
        (leC_of_subset fun z hz => ?_))⟩ <;> simp [hz]
  let F : V → V := fun β => bigU (seqHull f Y (W ∪ succ β) ∩ ρ) succ ∪ succ β
  obtain ⟨α, hαS, hαρ, h0, h2⟩ := hS (lam ρ F) ((isFn_lam _).isFunc fun β hβ => by
    rw [app_lam hβ]
    exact hO.union_mem (hρ.sup_mem (F := fun x => x) (SizeLt.mono (leC_of_subset fun z hz =>
      (mem_inter.1 hz).1) (h1 β hβ)) (.var 0) fun x hx => (mem_inter.1 hx).2) (hρ.succ_mem hβ))
  have hαO := hO.mem hαρ
  have h3 : ∀ β, β ∈ α → F β ∈ α := fun β hβ => by
    have := h2 β hβ
    rwa [app_lam (hO.trans hβ hαρ)] at this
  have h4 : seqHull f Y (W ∪ α) ∩ ρ = α := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => mem_inter.2
      ⟨subset_seqHull (hWs α hαρ) z (mem_union.2 (.inr hz)), hO.trans hz hαρ⟩
    obtain ⟨hz, hzρ⟩ := mem_inter.1 hz
    obtain ⟨s, hs, hzs⟩ := exists_mem_seqHull_ran hf (hWs α hαρ) hz
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    obtain ⟨β, hβ, h4⟩ := exists_subset_union_succ hαO h0 (ran_mem_fins hk hs)
    refine hαO.trans ?_ (h3 β hβ)
    exact mem_union.2 (.inl ((mem_bigU (by prove_def)).2 ⟨z, mem_inter.2 ⟨seqHull_mono hf h4
      (hWs _ (hρ.succ_mem (hO.trans hβ hαρ))) z hzs, hzρ⟩, by simp⟩))
  refine ⟨seqHull f Y (W ∪ α), Subset.trans (fun z hz => mem_union.2 (.inl hz))
    (subset_seqHull (hWs α hαρ)), seqHull_subset, closedSeq_seqHull hf, ?_⟩
  rw [h4]
  exact ⟨hαS, hαρ, nonempty_iff.2 h0⟩

/-- A function on the finite sequences of elements of `X` all of whose closed subsets contain a
given countable set `a ⊆ X`. -/
theorem exists_closedSeq_countable {X a : V} (ha : a ≼ᶜ omega) (haX : a ⊆ X) (h0 : a ≠ ∅) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq f A → a ⊆ A := by
  obtain ⟨i, hi, hinj⟩ := ha
  obtain ⟨y₀, hy₀⟩ := nonempty_iff.1 h0
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun n y => y ∈ a ∧ ∀ z, z ∈ a → app i z = n → z = y) omega
    fun n _ => by
      by_cases h : ∃ y, y ∈ a ∧ app i y = n
      · obtain ⟨y, hy, rfl⟩ := h
        exact ⟨y, hy, fun z hz h => hinj z y hz hy h⟩
      · exact ⟨y₀, hy₀, fun z hz h' => (h ⟨z, hz, h'⟩).elim⟩
  obtain ⟨k, hk, h1⟩ := exists_closedSeq_all (X := X)
    (F := fun n => lam (FinSeq X) fun _ => app g n) (by prove_def) fun n hn =>
      (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact haX _ (hg n hn).1
  refine ⟨k, hk, fun A hA hcl y hy => ?_⟩
  have h2 := app_empty_mem (h1 A hA hcl _ (hi.app_mem hy))
  rwa [app_lam (empty_mem_FinSeq X), ← (hg _ (hi.app_mem hy)).2 y hy rfl] at h2

/-- The set of the `X ⊆ Y` with `X ∩ ⋃ c ∈ c` and `sup (X ∩ ρ) ∈ S`. -/
noncomputable def supLift {V : Type u} [L.Structure V] [IsZF V] (Y c ρ S : V) : V :=
  sep (power Y) fun X => X ∩ sUnion c ∈ c ∧ sUnion (X ∩ ρ) ∈ S

@[defn] protected theorem DT.supLift {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
    {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun d => supLift (f d) (g d) (h d) (k d) := by unfold Larson2012.supLift; prove_def

theorem mem_supLift {X : V} :
    X ∈ supLift Y c ρ S ↔ X ⊆ Y ∧ X ∩ sUnion c ∈ c ∧ sUnion (X ∩ ρ) ∈ S := by
  rw [supLift, mem_sep, mem_power]

/-- Let `c` be a stationary set with `|⋃ c| < ρ` and let `S ⊆ ρ` be a stationary set of ordinals of
countable cofinality. Then the set of the `X ⊆ Y` with `X ∩ ⋃ c ∈ c` and `sup (X ∩ ρ) ∈ S` is
stationary: for a function `f` on the finite sequences of elements of `Y` take a closed set `M ⊇ ⋃
c` with `M ∩ ρ = α ∈ S`, and a closed subset of `M` with trace in `c` that contains a countable
cofinal subset of `α`. -/
theorem isStatIn_supLift (hρ : SmallCard ρ) (hc : Stat c) (hcρ : SizeLt (sUnion c) ρ)
    (hS : StatO ρ S) (hSc : S ⊆ cofw ρ) (hcY : sUnion c ⊆ Y) (hρY : ρ ⊆ Y) :
    IsStatIn (power Y) Y (supLift Y c ρ S) := by
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨_, hρY _ hρ.2.1⟩, fun X hX =>
    mem_power.2 (mem_supLift.1 hX).1, fun f hf => ?_⟩
  obtain ⟨M, hcM, hMY, hfM, hα, hαρ, h0⟩ := exists_closed_inter_mem hρ hf hcY hcρ hρY hS
  obtain ⟨-, a, haω, haα, h1⟩ := mem_cofw.1 (hSc _ hα)
  obtain ⟨β₀, hβ₀⟩ := nonempty_iff.1 h0
  obtain ⟨k, hk, h2⟩ := exists_closedSeq_countable haω
    (Subset.trans haα fun z hz => (mem_inter.1 hz).1)
    (nonempty_iff.2 (let ⟨η, hη, _⟩ := h1 β₀ hβ₀; ⟨η, hη⟩))
  have h3 := FinSeq_subset hMY
  have h4 : ∀ {s}, s ∈ FinSeq M → app (rst f (FinSeq M)) s = app f s := fun hs => hf.app_rst h3 hs
  obtain ⟨m, hm, h5⟩ := exists_closedSeq_and ((hf.rst h3).isFn.isFunc fun s hs => by
    rw [h4 hs]; exact hfM s hs) hk
  obtain ⟨B, hB, hBM, hBm⟩ := (isStatIn_iff.1 (lemma1_3_2 hcM hc)).2.2 m hm
  rw [mem_power] at hBM
  obtain ⟨h6, h7⟩ := h5 B hBM hBm
  have h8 : sUnion (B ∩ ρ) = M ∩ ρ := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨hy, hyρ⟩ := mem_inter.1 hy
      exact (hρ.isOrd.mem hαρ).trans hz (mem_inter.2 ⟨hBM y hy, hyρ⟩)
    · intro hz
      obtain ⟨η, hη, hz⟩ := h1 z hz
      exact ⟨η, mem_inter.2 ⟨h2 B hBM h7 η hη, (mem_inter.1 (haα η hη)).2⟩, hz⟩
  refine ⟨B, mem_supLift.2 ⟨Subset.trans hBM hMY, ((mem_sep).1 hB).2, by rwa [h8]⟩,
    mem_power.2 (Subset.trans hBM hMY), fun s hs => ?_⟩
  rw [← h4 (FinSeq_subset hBM s hs)]
  exact h6 s hs

/-- **Splitting a condition.** Let `c ∈ ℙ_{<δ}` be a condition with `|⋃ c| < ρ`, where `ρ < δ` is a
regular cardinal. For each `ζ < ρ` there are `ζ` pairwise incompatible conditions below `c`. -/
theorem exists_incompatible_below {δ ζ : V} (hδ : IsLim δ) (hρ : SmallCard ρ) (hρδ : ρ ∈ δ)
    (hc : c ∈ tow none δ) (hcρ : SizeLt (sUnion c) ρ) (hζ : ζ ∈ ρ) :
    ∃ T, (∀ i, i ∈ ζ → app T i ∈ tow none δ ∧ Pr (app T i) c) ∧
      ∀ i, i ∈ ζ → ∀ j, j ∈ ζ → ∀ d, Stat d → Pr d (app T i) → Pr d (app T j) → i = j := by
  obtain ⟨S, hS, h1⟩ := exists_splitting hρ hζ
  obtain ⟨hcδ, hst⟩ := mem_tow_none.1 hc
  have hY := union_mem_Vs hδ (sUnion_mem_Vs hδ hcδ) (ord_mem_Vs hδ hρδ)
  have hcY : sUnion c ⊆ sUnion c ∪ ρ := fun z hz => mem_union.2 (.inl hz)
  have hρY : ρ ⊆ sUnion c ∪ ρ := fun z hz => mem_union.2 (.inr hz)
  have h2 : ∀ i, i ∈ ζ → Stat (supLift (sUnion c ∪ ρ) c ρ (app S i)) ∧
      sUnion (supLift (sUnion c ∪ ρ) c ρ (app S i)) = sUnion c ∪ ρ := fun i hi =>
    (isStatIn_supLift hρ hst hcρ (hS i hi).2 (hS i hi).1 hcY hρY).stat
  refine ⟨lam ζ fun i => supLift (sUnion c ∪ ρ) c ρ (app S i), fun i hi => ?_,
    fun i hi j hj d hd h3 h4 => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 i hi
    rw [app_lam hi]
    exact ⟨mem_tow_none.2 ⟨isTrans_mem_Vs hδ (fun X hX => mem_power.2 (mem_supLift.1 hX).1)
      (power_mem_Vs hδ hY), h3⟩, h4.symm ▸ hcY, fun X hX => (mem_supLift.1 hX).2.1⟩
  · rw [app_lam hi] at h3
    rw [app_lam hj] at h4
    obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 hd).1
    obtain ⟨Z, hZ, -⟩ := mem_sUnion.1 hx
    have h5 := (mem_supLift.1 (h3.2 Z hZ)).2.2
    have h6 := (mem_supLift.1 (h4.2 Z hZ)).2.2
    rw [(h2 i hi).2] at h5
    rw [(h2 j hj).2] at h6
    exact h1 i hi j hj _ h5 h6

end Larson2012
