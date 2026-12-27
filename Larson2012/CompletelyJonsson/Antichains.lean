module

public import Larson2012.CompletelyJonsson.MeasurableHulls
public import Larson2012.Basic.StationaryTower.Conditions
public import Larson2012.Basic.SetTheory.StationaryOrdinals
public import Larson2012.Basic.SetTheory.Levels
public import Larson2012.StationaryTower.StationarySets
public import SetModel.Determinacy.ContinuouslyIllfounded

/-!
# Antichains in stationary towers (Section 2, 2.8 to 2.10)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ δ : V}

/-- **Example 2.8** (`ex:2.8-stat`). Let `κ` be an infinite cardinal and let `I` be a set of
measurable cardinals above `κ` such that no member of `I` is a limit of members of `I`. For each
`λ ∈ I`, let `A_λ` be a stationary subset of `λ` whose points have the cofinality of `κ`. Then, for
every regular cardinal `ρ > κ`, the set of the elementary submodels `X` of `V_ρ` of size `κ` with
`sup(X ∩ λ) ∈ A_λ` for all `λ ∈ I ∩ X` is stationary.

Departure from the paper: the end-extension is iterated for the least `λ ∈ I ∩ X` with
`sup(X ∩ λ) ∉ A_λ`, and Fodor's lemma shows that the iteration stops before the stage `κ⁺`
(`IsHullSetting.exists_good`). The reason is that the paper describes the end-extension for one `λ`
and does not say how to obtain `sup(X ∩ λ) ∈ A_λ` for all `λ ∈ I ∩ X` at once: an extension for one
`λ` can add larger elements of `I` to `X`. -/
theorem example2_8_stat {I A ρ : V} (hκ : IsCard κ) (hω : omega ⊆ κ)
    (hI : ∀ l, l ∈ I → κ ∈ l ∧ IsMeasurable l)
    (hd : ∀ l, l ∈ I → ∃ β, β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β)
    (hA : ∀ l, l ∈ I → (∀ β, β ∈ app A l → β ∈ l ∧ cof β = cof κ) ∧
      ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ β ∈ app A l)
    (hρ : IsReg ρ) (hκρ : κ ∈ ρ) :
    IsStatIn (pkEq (Vs ρ) κ) (Vs ρ) (sep (pkEq (Vs ρ) κ) fun X => IsElemSub X (Vs ρ) ∧
      ∀ l, l ∈ I → l ∈ X → sUnion (X ∩ l) ∈ app A l) := by
  have hκV : κ ⊆ Vs ρ := fun ξ hξ => (mem_Vs hρ.1.1).2 (by
    rw [rk_ord (hκ.1.mem hξ)]; exact hρ.1.1.trans hξ hκρ)
  have hne : Vs ρ ≠ ∅ := nonempty_iff.2 ⟨∅, hκV _ (hω _ empty_mem_omega)⟩
  obtain ⟨g, hg, h1⟩ := remark1_2_mem hne
  refine isStatIn_iff.2 ⟨hne, fun X hX => pkEq_subset _ _ X ((mem_sep).1 hX).1, fun f hf => ?_⟩
  obtain ⟨F, hF, h2⟩ := exists_closedSeq_and hf hg
  obtain ⟨X, h3, h4, h5⟩ := exists_closedSeq_sup_mem hκ hω hI hd (fun l hl β hβ =>
    ((hA l hl).1 β hβ).2) (fun l hl => (hA l hl).2) (isTrans_Vs hρ.1.1) hκV hF
  have hXV := (mem_pkEq.1 h3).1
  obtain ⟨h6, h7⟩ := h2 X hXV h4
  exact ⟨X, (mem_sep).2 ⟨h3, h1 X hXV h7, h5⟩, h3, h6⟩

/-- A set `M` of ordinals has as many elements that are not limits of elements of `M` as it has
elements: each element that is not the largest one is mapped to the next one, and the largest one
to the least one. -/
theorem leC_sep_not_limit {M : V} (hM : ∀ l, l ∈ M → IsOrd l ∧ ∅ ∈ l) :
    M ≼ᶜ sep M fun l => ∃ β, β ∈ l ∧ ∀ m, m ∈ M → m ∈ l → m ⊆ β := by
  let F : V → V := fun l => lst fun m => m ∈ M ∧ (l ∈ m ∨ ∀ m', m' ∈ M → l ∉ m')
  have h1 : ∀ l, l ∈ M → F l ∈ M ∧ (l ∈ F l ∨ ∀ m', m' ∈ M → l ∉ m') ∧
      ∀ m, m ∈ M → (l ∈ m ∨ ∀ m', m' ∈ M → l ∉ m') → F l ⊆ m := fun l hl => by
    have h2 : ∃ m, m ∈ M ∧ (l ∈ m ∨ ∀ m', m' ∈ M → l ∉ m') := by
      by_cases h : ∃ m, m ∈ M ∧ l ∈ m
      · obtain ⟨m, hm, hlm⟩ := h; exact ⟨m, hm, .inl hlm⟩
      · exact ⟨l, hl, .inr fun m hm hlm => h ⟨m, hm, hlm⟩⟩
    obtain ⟨m, hm, h3⟩ := h2
    obtain ⟨-, h4, -⟩ := lst_spec (hM m hm).1
      (P := fun m => m ∈ M ∧ (l ∈ m ∨ ∀ m', m' ∈ M → l ∉ m')) ⟨hm, h3⟩
    exact ⟨h4.1, h4.2, fun m hm h5 => lst_subset (hM m hm).1
      (P := fun m => m ∈ M ∧ (l ∈ m ∨ ∀ m', m' ∈ M → l ∉ m')) ⟨hm, h5⟩⟩
  have h2 : ∀ l l', l ∈ M → l' ∈ M → l ∈ l' → F l ≠ F l' := fun l l' hl hl' h he => by
    obtain ⟨h3, h4, h5⟩ := h1 l hl
    obtain ⟨-, h7, h8⟩ := h1 l' hl'
    have h9 : l ∈ F l := h4.resolve_right fun h6 => h6 l' hl' h
    rcases h7 with h7 | h7
    · exact mem_irrefl _ (h5 l' hl' (.inl h) _ (he ▸ h7))
    · exact mem_irrefl _ (h8 l hl (.inr h7) _ (he ▸ h9))
  refine leC_of (F := F) (fun l hl => ?_) (fun l l' hl hl' h => ?_) (by prove_def)
  · obtain ⟨h3, h4, h5⟩ := h1 l hl
    refine (mem_sep).2 ⟨h3, ?_⟩
    rcases h4 with h4 | h4
    · refine ⟨l, h4, fun m hm hml => ?_⟩
      exact ((hM l hl).1.mem_or_subset (hM m hm).1).resolve_left fun h6 =>
        mem_irrefl _ (h5 m hm (.inl h6) _ hml)
    · exact ⟨∅, (hM _ h3).2, fun m hm hml => (mem_irrefl _ (h5 m hm (.inr h4) _ hml)).elim⟩
  · rcases (hM l hl).1.trichotomy (hM l' hl').1 with h3 | h3 | h3
    · exact (h2 l l' hl hl' h3 h).elim
    · exact h3
    · exact (h2 l' l hl' hl h3 h.symm).elim

/-- The set `b_l` of Example 2.8 at the level `θ`: the set of the elementary submodels `X` of `V_θ`
of size `κ` for which `l` is the least `m ∈ I ∩ X` with `sup (X ∩ m) ∉ A_m`. -/
noncomputable def leastMissSet (κ I A θ l : V) : V :=
  sep (pkEq (Vs θ) κ) fun X => IsElemSub X (Vs θ) ∧ l ∈ X ∧ sUnion (X ∩ l) ∉ app A l ∧
    ∀ m, m ∈ I → m ∈ l → m ∈ X → sUnion (X ∩ m) ∈ app A m

@[defn] protected theorem DT.leastMissSet {n : ℕ} {f g h k p : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) (hh : DT h) (hk : DT k) (hp : DT p) :
    DT fun c => leastMissSet (f c) (g c) (h c) (k c) (p c) := by
  unfold Larson2012.leastMissSet; prove_def

theorem mem_leastMissSet {κ I A θ l X : V} : X ∈ leastMissSet κ I A θ l ↔ X ∈ pkEq (Vs θ) κ ∧
    IsElemSub X (Vs θ) ∧ l ∈ X ∧ sUnion (X ∩ l) ∉ app A l ∧
      ∀ m, m ∈ I → m ∈ l → m ∈ X → sUnion (X ∩ m) ∈ app A m := by rw [leastMissSet, mem_sep]

/-- No set has its traces in the sets `b_l` and `b_{l'}` for two different `l, l' ∈ I`. -/
theorem eq_of_mem_leastMissSet {I A θ θ' l l' Z : V} (hθ : IsOrd θ) (hθ' : IsOrd θ') (hl : l ∈ I)
    (hl' : l' ∈ I) (hlθ : l ∈ θ) (hlθ' : l' ∈ θ') (h1 : Z ∩ Vs θ ∈ leastMissSet κ I A θ l)
    (h2 : Z ∩ Vs θ' ∈ leastMissSet κ I A θ' l') : l = l' := by
  have h3 : ∀ {θ l m : V}, IsOrd θ → l ∈ θ → m ⊆ l → m ⊆ Vs θ := fun hθ hl hm ξ hξ => by
    have h4 := hθ.trans (hm _ hξ) hl
    rwa [mem_Vs hθ, rk_ord (hθ.mem h4)]
  have h4 : ∀ {θ θ' l l' : V}, IsOrd θ → IsOrd θ' → l ∈ I → l ∈ θ → l' ∈ θ' → l ∈ l' →
      Z ∩ Vs θ ∈ leastMissSet κ I A θ l → Z ∩ Vs θ' ∉ leastMissSet κ I A θ' l' := by
    intro θ θ' l l' hθ hθ' hl hlθ hlθ' h h1 h2
    have ho := hθ'.mem hlθ'
    obtain ⟨-, -, h5, h6, -⟩ := mem_leastMissSet.1 h1
    obtain ⟨-, -, -, -, h7⟩ := mem_leastMissSet.1 h2
    have h8 := h7 l hl h (mem_inter.2 ⟨(mem_inter.1 h5).1, by
      rw [mem_Vs hθ', rk_ord (ho.mem h)]; exact hθ'.trans h hlθ'⟩)
    rw [inter_inter_of (h3 hθ hlθ (Subset.refl l))] at h6
    rw [inter_inter_of (h3 hθ' hlθ' (ho.1 l h))] at h8
    exact h6 h8
  rcases (hθ.mem hlθ).trichotomy (hθ'.mem hlθ') with h5 | h5 | h5
  · exact (h4 hθ hθ' hl hlθ hlθ' h5 h1 h2).elim
  · exact h5
  · exact (h4 hθ' hθ hl' hlθ' hlθ h5 h2 h1).elim

/-- **Example 2.8** (`ex:2.8-antichain`). Let `κ`, `I` and `A` be as in `example2_8_stat`, and let
each `A_λ` also be costationary in the points of `λ` with the cofinality of `κ`. For `λ ∈ I` let
`b_λ` be the set of the elementary submodels `X` of `V_θ` of size `κ` for which `λ` is the least
`m ∈ I ∩ X` with `sup(X ∩ m) ∉ A_m`. Then the sets `b_λ` are stationary and pairwise incompatible.

The ordinal `θ > λ` is arbitrary, and it can depend on `λ`. The paper has `θ = λ⁺`. For `θ = λ + 1`
the set `b_λ` is in `V_α` for each limit ordinal `α > λ`. The proof of stationarity is that of
`example2_8_stat` for the sets `A_m`, `m ≠ λ`, and the complement of `A_λ`. -/
theorem example2_8_antichain {I A : V} (hκ : IsCard κ) (hω : omega ⊆ κ)
    (hI : ∀ l, l ∈ I → κ ∈ l ∧ IsMeasurable l)
    (hd : ∀ l, l ∈ I → ∃ β, β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β)
    (hA : ∀ l, l ∈ I → (∀ β, β ∈ app A l → β ∈ l ∧ cof β = cof κ) ∧
      ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ β ∈ app A l)
    (hA' : ∀ l, l ∈ I → ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ cof β = cof κ ∧ β ∉ app A l) :
    (∀ l θ, l ∈ I → IsOrd θ → l ∈ θ →
      IsStatIn (pkEq (Vs θ) κ) (Vs θ) (leastMissSet κ I A θ l)) ∧
    ∀ l l' θ θ', l ∈ I → l' ∈ I → IsOrd θ → IsOrd θ' → l ∈ θ → l' ∈ θ' → l ≠ l' →
      ¬ ∃ c, Stat c ∧ Pr c (leastMissSet κ I A θ l) ∧ Pr c (leastMissSet κ I A θ' l') := by
  have hU : ∀ l θ, l ∈ I → IsOrd θ → l ∈ θ →
      IsStatIn (pkEq (Vs θ) κ) (Vs θ) (leastMissSet κ I A θ l) := fun l θ hl hθ hlθ => by
    have hlV : l ∈ Vs θ := by rwa [mem_Vs hθ, rk_ord (hθ.mem hlθ)]
    have hκθ : κ ⊆ Vs θ := fun ξ hξ => by
      rw [mem_Vs hθ, rk_ord (hκ.1.mem hξ)]
      exact hθ.trans hξ (hθ.trans (hI l hl).1 hlθ)
    have hne : Vs θ ≠ ∅ := nonempty_iff.2 ⟨l, hlV⟩
    refine isStatIn_iff.2 ⟨hne, fun X hX => pkEq_subset _ _ X (mem_leastMissSet.1 hX).1,
      fun f hf => ?_⟩
    obtain ⟨g₁, hg₁, h1⟩ := exists_closedSeq_mem hlV
    obtain ⟨g₂, hg₂, h2⟩ := remark1_2_mem hne
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_and hg₁ hg₂
    obtain ⟨F, hF, h4⟩ := exists_closedSeq_and hf hg
    -- the sets `A_m` with `A_l` replaced by its complement
    obtain ⟨B, -, hB⟩ := exists_fn (R := fun m y =>
        (m = l → y = sep l fun β => cof β = cof κ ∧ β ∉ app A l) ∧ (m ≠ l → y = app A m)) I
      fun m _ => by
        by_cases hm : m = l
        · exact ⟨_, fun _ => rfl, fun h => (h hm).elim⟩
        · exact ⟨_, fun h => (hm h).elim, fun _ => rfl⟩
    have hc : ∀ m, m ∈ I → ∀ β, β ∈ app B m → cof β = cof κ := fun m hm β hβ => by
      by_cases hml : m = l
      · rw [(hB m hm).1 hml] at hβ
        exact ((mem_sep).1 hβ).2.1
      · rw [(hB m hm).2 hml] at hβ
        exact ((hA m hm).1 β hβ).2
    have hs : ∀ m, m ∈ I → ∀ C, IsClubOrd C m → ∃ β, β ∈ C ∧ β ∈ app B m := fun m hm C hC => by
      by_cases hml : m = l
      · rw [(hB m hm).1 hml]
        subst hml
        obtain ⟨β, h5, h6⟩ := hA' m hm C hC
        exact ⟨β, h5, (mem_sep).2 ⟨hC.1 β h5, h6⟩⟩
      · rw [(hB m hm).2 hml]
        exact (hA m hm).2 C hC
    obtain ⟨X, h5, h6, h7⟩ := exists_closedSeq_sup_mem hκ hω hI hd hc hs (isTrans_Vs hθ) hκθ hF
    have hXV := (mem_pkEq.1 h5).1
    obtain ⟨h8, h9⟩ := h4 X hXV h6
    obtain ⟨h10, h11⟩ := h3 X hXV h9
    have hlX := h1 X h10
    have h12 := h7 l hl hlX
    rw [(hB l hl).1 rfl] at h12
    refine ⟨X, mem_leastMissSet.2 ⟨h5, h2 X hXV h11, hlX, ((mem_sep).1 h12).2.2,
      fun m hm hml hmX => ?_⟩, h5, h8⟩
    have h13 := h7 m hm hmX
    rwa [(hB m hm).2 fun h => mem_irrefl l (h ▸ hml)] at h13
  have hUn : ∀ l θ, l ∈ I → IsOrd θ → l ∈ θ → sUnion (leastMissSet κ I A θ l) = Vs θ :=
    fun l θ hl hθ hlθ => ((isStatIn_iff_power (pkEq_subset _ _) fun X hX =>
      (mem_leastMissSet.1 hX).1).1 (hU l θ hl hθ hlθ)).stat.2
  refine ⟨hU, fun l l' θ θ' hl hl' hθ hθ' hlθ hlθ' hne ⟨c, hc, h1, h2⟩ => hne ?_⟩
  obtain ⟨z, hz⟩ := nonempty_iff.1 (stat_iff.1 hc).1
  obtain ⟨Z, hZ, -⟩ := mem_sUnion.1 hz
  have h3 := h1.2 Z hZ
  have h4 := h2.2 Z hZ
  rw [hUn l θ hl hθ hlθ] at h3
  rw [hUn l' θ' hl' hθ' hlθ'] at h4
  exact eq_of_mem_leastMissSet hθ hθ' hl hl' hlθ hlθ' h3 h4

/-- **Example 2.8** (`ex:2.8`). If `κ` and `δ` are cardinals, `κ` is infinite, `α > κ` is a limit
ordinal and there are `δ` many measurable cardinals in the interval `(κ, α)`, then `ℚ^κ_{<α}` has an
antichain of size `δ`, so it does not have the `δ`-chain condition. The antichain consists of the
sets `b_λ` of `example2_8_antichain`, for the measurable cardinals `λ` in the interval that are not
limits of measurable cardinals in the interval.

Departure from the paper: `b_λ` is taken at the level `λ + 1` in place of `λ⁺`, because `λ⁺ < α` can
fail for the largest `λ`. -/
theorem example2_8 (h : Suits (some κ) α)
    (hm : δ ≼ᶜ sep α fun l => κ ∈ l ∧ IsMeasurable l) :
    ∃ A, IsAnti (tow (some κ) α) A ∧ δ ≼ᶜ A := by
  obtain ⟨hκ, hω, -⟩ := h.size κ rfl
  have hα := h.lim.1
  let M : V := sep α fun l => κ ∈ l ∧ IsMeasurable l
  have hM : ∀ l, l ∈ M ↔ l ∈ α ∧ κ ∈ l ∧ IsMeasurable l := fun l => mem_sep
  have hκl := hκ.isLim hω
  have hcκ := cof_subset hκ.1
  let I : V := sep M fun l => ∃ β, β ∈ l ∧ ∀ m, m ∈ M → m ∈ l → m ⊆ β
  have hI : ∀ l, l ∈ I ↔ l ∈ M ∧ ∃ β, β ∈ l ∧ ∀ m, m ∈ M → m ∈ l → m ⊆ β := fun l => mem_sep
  have hIα : ∀ l, l ∈ I → l ∈ α ∧ IsOrd l ∧ κ ∈ l ∧ IsMeasurable l := fun l hl =>
    let h1 := (hM l).1 ((hI l).1 hl).1
    ⟨h1.1, hα.mem h1.1, h1.2⟩
  have hd : ∀ l, l ∈ I → ∃ β, β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β := fun l hl =>
    let ⟨β, h1, h2⟩ := ((hI l).1 hl).2
    ⟨β, h1, fun m hm => h2 m ((hI m).1 hm).1⟩
  -- the stationary and costationary sets
  obtain ⟨A, -, hA⟩ := exists_fn (R := fun l T => T ⊆ (sep l fun β => cof β = cof κ) ∧
      StatO l T ∧ StatO l (sep l fun β => cof β = cof κ ∧ β ∉ T)) I fun l hl => by
    obtain ⟨-, h1, h2, h3⟩ := hIα l hl
    exact exists_statO_split h3.isInacc.smallCard (isReg_cof hκl)
      ((isReg_cof hκl).1.1.mem_of_subset_of_mem h1 hcκ h2)
  have hll : ∀ l, l ∈ I → IsLim l := fun l hl => (hIα l hl).2.2.2.isInacc.1.1
  obtain ⟨hst, hinc⟩ := example2_8_antichain (A := A) hκ hω (fun l hl => (hIα l hl).2.2) hd
    (fun l hl => ⟨fun β hβ => (mem_sep).1 ((hA l hl).1 β hβ),
      fun C hC => exists_mem_club_of_statO (hll l hl) (hA l hl).2.1 hC⟩) fun l hl C hC =>
        let ⟨β, h1, h2⟩ := exists_mem_club_of_statO (hll l hl) (hA l hl).2.2 hC
        ⟨β, h1, ((mem_sep).1 h2).2⟩
  have hls : ∀ l, l ∈ I → IsOrd (succ l) ∧ l ∈ succ l := fun l hl =>
    ⟨(hIα l hl).2.1.succ, mem_succ.2 (.inr rfl)⟩
  have hb : ∀ l, l ∈ I → Stat (leastMissSet κ I A (succ l) l) ∧
      sUnion (leastMissSet κ I A (succ l) l) = Vs (succ l) := fun l hl =>
    ((isStatIn_iff_power (pkEq_subset _ _) fun X hX => (mem_leastMissSet.1 hX).1).1
      (hst l (succ l) hl (hls l hl).1 (hls l hl).2)).stat
  refine ⟨repl I fun l => leastMissSet κ I A (succ l) l,
    ⟨fun a ha => ?_, fun a ha b hb' hab => ?_⟩, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (mem_repl).1 ha
    obtain ⟨h1, h2⟩ := hb l hl
    refine mem_tow.2 ⟨isTrans_mem_Vs h.lim (y := power (Vs (succ l))) (fun X hX =>
      pkEq_subset _ _ X (mem_leastMissSet.1 hX).1) (power_mem_Vs h.lim (Vs_mem_Vs h.lim
        (h.lim.2.2 l (hIα l hl).1))), h1, ?_⟩
    rw [h2]
    exact fun X hX => (mem_leastMissSet.1 hX).1
  · obtain ⟨l, hl, rfl⟩ := (mem_repl).1 ha
    obtain ⟨l', hl', rfl⟩ := (mem_repl).1 hb'
    exact fun ⟨d, hd', h1, h2⟩ => hinc l l' _ _ hl hl' (hls l hl).1 (hls l' hl').1 (hls l hl).2
      (hls l' hl').2 (fun h3 => hab (by rw [h3])) ⟨d, (mem_tow.1 hd').2.1, h1, h2⟩
  · refine (hm.trans (leC_sep_not_limit (M := M) fun l hl => ?_)).trans
      (leC_of (F := fun l => leastMissSet κ I A (succ l) l) (fun l hl => mem_repl_of_mem hl)
        fun l l' hl hl' h1 => ?_)
    · obtain ⟨h1, h2, -⟩ := (hM l).1 hl
      exact ⟨hα.mem h1, (hα.mem h1).trans (hω _ empty_mem_omega) h2⟩
    · by_contra hne
      exact hinc l l' _ _ hl hl' (hls l hl).1 (hls l' hl').1 (hls l hl).2 (hls l' hl').2 hne
        ⟨_, (hb l hl).1, .refl _, h1 ▸ .refl _⟩

/-- The set of the `X ∈ S` with `D ∈ X` that capture no element of `D`: for all `d ∈ D ∩ X`,
`X ∩ ⋃ d ∉ d`. -/
noncomputable def missSet (S D : V) : V :=
  sep S fun X => D ∈ X ∧ ∀ d, d ∈ D → d ∈ X → X ∩ sUnion d ∉ d

/-- The set of the subsets of `X` of size less than `|X|`. -/
noncomputable def smaller (X : V) : V := sep (power X) fun A => ¬ X ≼ᶜ A

theorem mem_missSet {S D X : V} : X ∈ missSet S D ↔
    X ∈ S ∧ D ∈ X ∧ ∀ d, d ∈ D → d ∈ X → X ∩ sUnion d ∉ d := by rw [missSet, mem_sep]

theorem mem_smaller {X A : V} : A ∈ smaller X ↔ A ⊆ X ∧ ¬ X ≼ᶜ A := by
  rw [smaller, mem_sep, mem_power]

theorem missSet_subset (S D : V) : missSet S D ⊆ S := fun _ hX => (mem_missSet.1 hX).1

theorem smaller_subset (X : V) : smaller X ⊆ power X := fun _ hA =>
  mem_power.2 (mem_smaller.1 hA).1

/-- If the set `a` of the `X ∈ S` that capture no element of `D` is stationary, then no stationary
set is below `a` and below an element `d` of `D`: almost all elements of `d`-lifts contain `d`. -/
theorem not_pr_missSet {S Y D c d : V} (ha : IsStatIn (power Y) Y (missSet S D)) (hd : d ∈ D)
    (hdY : d ∈ Y) (hdU : sUnion d ⊆ Y) (hc : Stat c) (h1 : Pr c (missSet S D)) : ¬ Pr c d :=
  fun h2 => by
    have hU := ha.stat.2
    obtain ⟨f, hf, h3⟩ := exists_closedSeq_mem (h1.1 d (hU ▸ hdY))
    obtain ⟨Z, hZ, h4⟩ := (stat_iff.1 hc).2 f hf
    have h5 := h1.2 Z hZ
    rw [hU] at h5
    refine (mem_missSet.1 h5).2.2 d hd (mem_inter.2 ⟨h3 Z h4, hdY⟩) ?_
    rw [inter_inter_of hdU]
    exact h2.2 Z hZ

/-- If the set of the `X ∈ S` that capture no element of `D` is not stationary in `P(Y)`, then each
stationary set `e` that projects into `S`, up to parts that do not matter for `D`, has a stationary
subset with the same union below an element of `D`. -/
theorem exists_pr_of_not_stat {S Y D e : V} (hDY : D ∈ Y) (he : Stat e) (hY : Y ⊆ sUnion e)
    (hS : S ⊆ power Y) (hdU : ∀ d, d ∈ D → sUnion d ⊆ Y)
    (h : ∀ f, IsFunc f (FinSeq Y) Y → ∃ g, IsFunc g (FinSeq (sUnion e)) (sUnion e) ∧
      ∀ Z, Z ∈ e → ClosedSeq g Z → ∃ X, X ⊆ Z ∧ X ∈ S ∧ ClosedSeq f X ∧ D ∈ X ∧
        ∀ d, d ∈ D → X ∩ sUnion d = Z ∩ sUnion d)
    (ha : ¬ IsStatIn (power Y) Y (missSet S D)) :
    ∃ d c, d ∈ D ∧ c ⊆ e ∧ Stat c ∧ sUnion c = sUnion e ∧ Pr c d := by
  rw [isStatIn_iff] at ha
  push Not at ha
  obtain ⟨f, hf, h1⟩ := ha (nonempty_iff.2 ⟨D, hDY⟩) fun X hX => hS _ (mem_missSet.1 hX).1
  obtain ⟨g, hg, h2⟩ := h f hf
  obtain ⟨d, -, h3, h4⟩ := he.exists_const hg
    (R := fun d Z => d ∈ D ∧ sUnion d ⊆ Y ∧ Z ∩ sUnion d ∈ d) (by prove_def) fun Z hZ hcl => by
      obtain ⟨X, hXZ, hXS, hXf, hDX, h3⟩ := h2 Z hZ hcl
      by_contra hcon
      push Not at hcon
      refine h1 X (mem_missSet.2 ⟨hXS, hDX, fun d hd hdX h4 => ?_⟩) (hS X hXS) hXf
      exact hcon d (hXZ d hdX) hd (hdU d hd) (h3 d hd ▸ h4)
  have h5 : ∀ Z, Z ∈ sep e (fun Z => d ∈ D ∧ sUnion d ⊆ Y ∧ Z ∩ sUnion d ∈ d) ↔
      Z ∈ e ∧ d ∈ D ∧ sUnion d ⊆ Y ∧ Z ∩ sUnion d ∈ d := fun Z => mem_sep
  obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h3).1
  obtain ⟨Z, hZ, -⟩ := mem_sUnion.1 hx
  obtain ⟨-, hd, hdY, -⟩ := (h5 Z).1 hZ
  refine ⟨d, _, hd, fun Z hZ => ((h5 Z).1 hZ).1, h3, h4, ?_, fun Z hZ => ((h5 Z).1 hZ).2.2.2⟩
  rw [h4]
  exact Subset.trans hdY hY

/-- **Exercise 2.9** (`ex:2.9`). Let `D ⊆ ℙ_{<α} ∩ V_β`, where `ω ≤ β < α`, and let `a` be the set
of the `X ⊆ V_{β+1}` of size less than `|V_{β+1}|` with `D ∈ X` and `X ∩ ⋃ d ∉ d` for all
`d ∈ D ∩ X`. Then `a` is stationary if and only if `D` is not predense in `ℙ_{<α}`. If `a` is
stationary, then it is incompatible with each element of `D`.

The paper prints "for all `d ∈ D`" and "of size less than `|V_β|`". Both make the statement false
(`exercise2_9_false_all`, `exercise2_9_false_size`). The set `a` is meant as a stationary subset of
`P(V_{β+1})` (`exercise2_9_false_literal`). The paper also allows a finite `β`. Then `V_{β+1}` is
finite and belongs to every stationary subset of `P(V_{β+1})`, so `a` is not stationary, not even
for `D = ∅`.

If `a` is stationary and `c ≤ a, d`, then `d ∈ X` for almost all `X ∈ c`, a contradiction. If some
`e` is incompatible with each element of `D` and `a` is not stationary, then almost all elements of
the lift of `e` to `⋃ e ∪ V_{β+1}` capture some `d ∈ D` that they contain, since only their traces
on `V_β` matter, and by normality one `d` is compatible with `e`. -/
theorem exercise2_9 (h : Suits none α) {β D : V} (hβ : β ∈ α) (hω : omega ⊆ β)
    (hD : D ⊆ tow none α) (hDβ : D ⊆ Vs β) :
    (IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (missSet (smaller (Vs (succ β))) D) ↔
      ¬ Predense (tow none α) D) ∧
    (IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (missSet (smaller (Vs (succ β))) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow none α ∧
        Pr c (missSet (smaller (Vs (succ β))) D) ∧ Pr c d) := by
  have hβo := h.lim.1.mem hβ
  have hDY := mem_Vs_succ_of_subset hβo hDβ
  have hsub := Vs_subset_succ hβo
  have hYα : Vs (succ β) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hβ)
  rw [isStatIn_iff_power (smaller_subset _) (missSet_subset _ _)]
  have key : IsStatIn (power (Vs (succ β))) (Vs (succ β)) (missSet (smaller (Vs (succ β))) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow none α ∧
        Pr c (missSet (smaller (Vs (succ β))) D) ∧ Pr c d := fun ha d hd ⟨c, hc, h1, h2⟩ =>
    not_pr_missSet ha hd (hsub d (hDβ d hd))
      (Subset.trans (sUnion_subset_Vs hβo (hDβ d hd)) hsub) (mem_tow_none.1 hc).2 h1 h2
  refine ⟨⟨fun ha hp => ?_, fun hp => ?_⟩, key⟩
  · obtain ⟨d, hd, c, hc⟩ := hp.2 _ (mem_tow_none.2 ⟨isTrans_mem_Vs h.lim
      (Subset.trans (missSet_subset _ _) (smaller_subset _)) (power_mem_Vs h.lim hYα), ha.stat.1⟩)
    exact key ha d hd ⟨c, hc⟩
  · by_contra ha
    refine hp ⟨hD, fun e he => ?_⟩
    obtain ⟨b, hb, hbU, hbe⟩ := h.exists_lift he hYα
    have hY : Vs (succ β) ⊆ sUnion b := fun z hz => hbU ▸ mem_union.2 (.inr hz)
    suffices h1 : ∃ d c, d ∈ D ∧ c ⊆ b ∧ Stat c ∧ sUnion c = sUnion b ∧ Pr c d by
      obtain ⟨d, c, hd, hcb, hc, hcU, hcd⟩ := h1
      exact ⟨d, hd, c, mem_tow_of_subset h.lim hb hcb hc hcU,
        (Pr.of_subset hcb hcU).trans hbe, hcd⟩
    refine exists_pr_of_not_stat hDY (mem_tow_none.1 hb).2 hY (smaller_subset _)
      (fun d hd => Subset.trans (sUnion_subset_Vs hβo (hDβ d hd)) hsub) (fun f hf => ?_) ha
    obtain ⟨g₁, hg₁, h1⟩ := exists_closedSeq_inter hY hf
    obtain ⟨g₂, hg₂, h2⟩ := exists_closedSeq_mem (hY D hDY)
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_and hg₁ hg₂
    refine ⟨g, hg, fun Z hZ hcl => ?_⟩
    obtain ⟨h4, h5⟩ := h3 Z (subset_sUnion hZ) hcl
    -- the closure of the trace of `Z` on `V_β`
    obtain ⟨μ, hμ, hωμ, h6, h7⟩ := exists_infinite_card (omega_leC_Vs hβo hω)
    obtain ⟨X, h8, h9, h10, h11⟩ := exists_closedSeq_sub (A := Z ∩ Vs β ∪ upair D D) hf
      (fun z hz => (mem_inter.1 hz).2) (h1 Z h4) (fun z hz => by
        rcases mem_union.1 hz with hz | hz
        · exact mem_inter.2 ⟨(mem_inter.1 hz).1, hsub z (mem_inter.1 hz).2⟩
        · rw [mem_upair, or_self] at hz
          exact hz ▸ mem_inter.2 ⟨h2 Z h5, hDY⟩) hμ.1 hωμ
      (union_leC_ord hμ.1 hωμ ((leC_of_subset fun z hz => (mem_inter.1 hz).2).trans h6)
        (singleton_leC hωμ))
    refine ⟨X, fun z hz => (mem_inter.1 (h9 z hz)).1, mem_smaller.2 ⟨fun z hz =>
      (mem_inter.1 (h9 z hz)).2, not_Vs_succ_leC hβo (h11.trans h7)⟩, h10,
      h8 D (mem_union.2 (.inr (by simp))), fun d hd => ext fun z => ?_⟩
    simp only [mem_inter]
    exact ⟨fun hz => ⟨(mem_inter.1 (h9 z hz.1)).1, hz.2⟩, fun hz => ⟨h8 z (mem_union.2 (.inl
      (mem_inter.2 ⟨hz.1, sUnion_subset_Vs hβo (hDβ d hd) z hz.2⟩))), hz.2⟩⟩

/-- **Exercise 2.9** (`ex:2.9`) with the printed bound on the size is false for `β = ω` and `D = ∅`:
`∅` is not predense, and the set of the finite `X ⊆ V_{ω+1}` with `∅ ∈ X` is not stationary. -/
theorem exercise2_9_false_size (h : Suits none α) : ¬ Predense (tow none α) ∅ ∧
    ¬ Stat (sep (power (Vs (succ omega))) fun X => ¬ Vs (omega : V) ≼ᶜ X ∧ (∅ : V) ∈ X) := by
  refine ⟨fun hp => ?_, fun hs => ?_⟩
  · obtain ⟨X, h1, -, h2⟩ := h.exists_fits (S := ∅) (ord_mem_Vs h.lim (empty_mem_lim h.lim))
    obtain ⟨b, hb, -⟩ := hp.2 _ (h.subs_mem h2 h1)
    exact notMem_empty b hb
  · have hω : (omega : V) ⊆ Vs omega := fun n hn => ord_mem_Vs isLim_omega hn
    have hsub := Vs_subset_succ (V := V) isOrd_omega
    have h1 : omega ⊆ sUnion (sep (power (Vs (succ omega))) fun X =>
        ¬ Vs (omega : V) ≼ᶜ X ∧ (∅ : V) ∈ X) := fun n hn => by
      have h2 := upair_mem_fins (X := Vs (omega : V)) (hω _ empty_mem_omega) (hω n hn)
      exact mem_sUnion.2 ⟨upair ∅ n, (mem_sep).2 ⟨mem_power.2 (Subset.trans (fins_subset h2) hsub),
        fun h3 => not_omega_leC_of_mem_fins h2 ((leC_of_subset hω).trans h3), by simp⟩, by simp⟩
    obtain ⟨g, hg, h2⟩ := exists_closedSeq_omega h1
    obtain ⟨Z, hZ, hcl⟩ := (stat_iff.1 hs).2 g hg
    exact ((mem_sep).1 hZ).2.1 (Vs_omega_leC.trans (leC_of_subset
      (h2 Z (subset_sUnion hZ) hcl)))

/-- **Exercise 2.9** (`ex:2.9`) with the printed condition "`X ∩ ⋃ d ∉ d` for all `d ∈ D`" is false:
for some `D` that is not predense, no stationary set of `X` satisfies it. For an uncountable set
`Y`, let `D` be the set of the pairs `{Y, x}` for the proper subsets `x` of `Y`: every `X` captures
one of them, and the condition `P(Y) \ {Y}` is incompatible with all of them. -/
theorem exercise2_9_false_all (h : Suits none α) {β : V} (hβ : β ∈ α) (hω : omegaAdd omega ⊆ β) :
    ∃ D, D ⊆ tow none α ∧ D ⊆ Vs β ∧ ¬ Predense (tow none α) D ∧
      ¬ IsStatIn (smaller (Vs (succ β))) (Vs (succ β)) (sep (smaller (Vs (succ β))) fun X =>
        D ∈ X ∧ ∀ d, d ∈ D → X ∩ sUnion d ∉ d) := by
  have hl : IsLim (omegaAdd omega : V) := isLim_omegaAdd isLim_omega
  have hβo := h.lim.1.mem hβ
  have hlβ : Vs (omegaAdd omega) ⊆ Vs β := Vs_mono hl.1 hβo hω
  have hβα : Vs β ⊆ Vs α := Vs_mono hβo h.lim.1 (h.lim.1.1 β hβ)
  have hω' : (omega : V) ∈ omegaAdd (omega : V) := by
    have h1 : omegaAdd ∅ ∈ omegaAdd (omega : V) := omegaAdd_mem empty_mem_omega
    rwa [omegaAdd_empty] at h1
  -- an uncountable set `Y`
  obtain ⟨Y, hY, hY1⟩ : ∃ Y : V, Y ∈ Vs (omegaAdd omega) ∧ ¬ Y ≼ᶜ omega :=
    ⟨power omega, power_mem_Vs hl (ord_mem_Vs hl hω'), not_power_leC _⟩
  have hY0 : Y ≠ ∅ := fun h0 => hY1 (leC_of_subset fun z hz => (notMem_empty z (h0 ▸ hz)).elim)
  have hU : ∀ {x}, x ⊆ Y → sUnion (upair Y x) = Y := fun hx => ext fun z => by
    simpa using hx z
  have hD : ∀ d, d ∈ repl (sep (power Y) fun x => x ≠ Y) (upair Y) ↔
      ∃ x, (x ⊆ Y ∧ x ≠ Y) ∧ d = upair Y x := fun d => by
    rw [mem_repl (by prove_def)]
    exact exists_congr fun x => and_congr_left fun _ => by rw [mem_sep, mem_power]
  have hDl : ∀ d, d ∈ repl (sep (power Y) fun x => x ≠ Y) (upair Y) → d ∈ Vs (omegaAdd omega) :=
    fun d hd => by
      obtain ⟨x, hx, rfl⟩ := (hD d).1 hd
      exact upair_mem_Vs hl hY (isTrans_mem_Vs hl hx.1 hY)
  refine ⟨repl (sep (power Y) fun x => x ≠ Y) (upair Y), fun d hd => ?_, fun d hd =>
    hlβ d (hDl d hd), fun hp => ?_, fun hs => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hD d).1 hd
    refine mem_tow_none.2 ⟨hβα _ (hlβ _ (hDl _ hd)), stat_iff.2 ?_⟩
    rw [hU hx.1]
    exact ⟨hY0, fun f hf => ⟨Y, by simp, closedSeq_self hf⟩⟩
  · -- the proper subsets of `Y` form a condition that is incompatible with `D`
    have h1 : IsStatIn (power Y) Y (sep (power Y) fun x => x ≠ Y) :=
      isStatIn_iff.2 ⟨hY0, fun x hx => ((mem_sep).1 hx).1, fun f hf => by
        obtain ⟨B, -, hB, hcl, hBω⟩ := exists_closedSeq (A := ∅) hf
          (fun z hz => (notMem_empty z hz).elim) isOrd_omega (Subset.refl _)
          (leC_of_subset fun z hz => (notMem_empty z hz).elim)
        exact ⟨B, (mem_sep).2 ⟨mem_power.2 hB, fun h2 => hY1 (h2 ▸ hBω)⟩, mem_power.2 hB, hcl⟩⟩
    obtain ⟨h2, h3⟩ := h1.stat
    obtain ⟨d, hd, c, hc, hc1, hc2⟩ := hp.2 _ (mem_tow_none.2 ⟨isTrans_mem_Vs h.lim
      (fun x hx => ((mem_sep).1 hx).1) (power_mem_Vs h.lim (hβα _ (hlβ _ hY))), h2⟩)
    obtain ⟨x, hx, rfl⟩ := (hD d).1 hd
    obtain ⟨y, hy, hyx⟩ : ∃ y, y ∈ Y ∧ y ∉ x := by
      by_contra hcon
      push Not at hcon
      exact hx.2 (Subset.antisymm hx.1 hcon)
    obtain ⟨Z, hZ, hyZ⟩ := mem_sUnion.1 (hc1.1 y (h3.symm ▸ hy))
    have h4 := hc1.2 Z hZ
    have h5 := hc2.2 Z hZ
    rw [h3] at h4
    rw [hU hx.1, mem_upair] at h5
    rcases h5 with h5 | h5
    · exact ((mem_sep).1 h4).2 h5
    · exact hyx (h5 ▸ mem_inter.2 ⟨hyZ, hy⟩)
  · obtain ⟨X, hX, -⟩ := (isStatIn_iff.1 hs).2.2 _ (exists_closedSeq_mem
      (mem_Vs_succ_of_subset hβo fun z hz => (notMem_empty (V := V) z hz).elim)).choose_spec.1
    have h1 := ((mem_sep).1 hX).2.2
    by_cases h2 : X ∩ Y = Y
    · have h3 : (∅ : V) ⊆ Y := fun z hz => (notMem_empty z hz).elim
      refine h1 _ ((hD _).2 ⟨∅, ⟨h3, hY0.symm⟩, rfl⟩) ?_
      rw [hU h3, h2]; simp
    · have h3 : X ∩ Y ⊆ Y := fun z hz => (mem_inter.1 hz).2
      refine h1 _ ((hD _).2 ⟨X ∩ Y, ⟨h3, h2⟩, rfl⟩) ?_
      rw [hU h3]; simp

/-- **Exercise 2.9** (`ex:2.9`) is false if "stationary" is read as "stationary in `P(⋃ a)`": for
`d = P({0})` the set `D = {d}` is predense, and the set `a` of the small `X` with `D ∈ X` and
`d ∉ X` is stationary in `P(V_{β+1} \ {d})` and is below `d`. -/
theorem exercise2_9_false_literal (h : Suits none α) {β : V} (hβ : β ∈ α) (hω : omega ⊆ β) :
    ∃ D, D ⊆ tow none α ∧ D ⊆ Vs β ∧ Predense (tow none α) D ∧
      Stat (missSet (smaller (Vs (succ β))) D) ∧
      ∃ d, d ∈ D ∧ Pr (missSet (smaller (Vs (succ β))) D) d := by
  have hβo := h.lim.1.mem hβ
  have hsub := Vs_subset_succ hβo
  have hωV : Vs (omega : V) ⊆ Vs β := Vs_mono isOrd_omega hβo hω
  have hβα : Vs β ⊆ Vs α := Vs_mono hβo h.lim.1 (h.lim.1.1 β hβ)
  have h0 : (∅ : V) ∈ Vs omega := ord_mem_Vs isLim_omega empty_mem_omega
  -- the condition `d = P({0})`
  obtain ⟨Y, hY, h0Y, hYs⟩ : ∃ Y : V, Y ∈ Vs omega ∧ ∅ ∈ Y ∧ ∀ y, y ∈ Y → y = ∅ :=
    ⟨upair ∅ ∅, upair_mem_Vs isLim_omega h0 h0, by simp, fun y hy => by simpa using hy⟩
  have hF : Fits none Y := ⟨nonempty_iff.2 ⟨∅, h0Y⟩, fun κ hκ => by cases hκ⟩
  have hU : sUnion (power Y) = Y := h.sUnion_subs hF
  have hd : power Y ∈ Vs omega := power_mem_Vs isLim_omega hY
  have hdD : ∀ d, d ∈ upair (power Y) (power Y) ↔ d = power Y := fun d => by simp
  have hDβ : upair (power Y) (power Y) ⊆ Vs β := fun z hz => by
    rw [hdD] at hz; exact hz ▸ hωV _ hd
  have hdt : power Y ∈ tow none α := h.subs_mem hF (hβα _ (hωV _ hY))
  have hin : ∀ X : V, X ∩ sUnion (power Y) ∈ power Y := fun X => by
    rw [hU]; exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  have hne : power Y ≠ upair (power Y) (power Y) := fun h1 => by
    have h2 : power Y ∈ upair (power Y) (power Y) := by simp
    rw [← h1] at h2
    exact mem_irrefl _ h2
  have hW : ∀ z, z ∈ sep (Vs (succ β)) (fun z => z ≠ power Y) ↔ z ∈ Vs (succ β) ∧ z ≠ power Y :=
    fun z => mem_sep
  have hDW := (hW _).2 ⟨mem_Vs_succ_of_subset hβo hDβ, hne.symm⟩
  have hm : ∀ X, X ∈ missSet (smaller (Vs (succ β))) (upair (power Y) (power Y)) ↔
      X ∈ smaller (Vs (succ β)) ∧ upair (power Y) (power Y) ∈ X ∧ power Y ∉ X := fun X => by
    rw [mem_missSet]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h1 h2 =>
      h1 _ (by simp) h2 (hin X), fun h1 d hd hdX => ?_⟩
    exact (h1 ((hdD d).1 hd ▸ hdX)).elim
  have hst : IsStatIn (power (sep (Vs (succ β)) fun z => z ≠ power Y))
      (sep (Vs (succ β)) fun z => z ≠ power Y)
      (missSet (smaller (Vs (succ β))) (upair (power Y) (power Y))) := by
    refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨_, hDW⟩, fun X hX => mem_power.2 fun z hz => ?_,
      fun f hf => ?_⟩
    · obtain ⟨h1, -, h3⟩ := (hm X).1 hX
      exact (hW z).2 ⟨(mem_smaller.1 h1).1 z hz, fun h4 => h3 (h4 ▸ hz)⟩
    · obtain ⟨B, h1, h2, h3, h4⟩ := exists_closedSeq
        (A := upair (upair (power Y) (power Y)) (upair (power Y) (power Y))) hf (fun z hz => by
          rw [mem_upair, or_self] at hz; exact hz ▸ hDW) isOrd_omega (Subset.refl _)
        (singleton_leC (Subset.refl _))
      exact ⟨B, (hm B).2 ⟨mem_smaller.2 ⟨fun z hz => ((hW z).1 (h2 z hz)).1,
        not_Vs_succ_leC hβo (h4.trans (omega_leC_Vs hβo hω))⟩, h1 _ (by simp),
        fun h5 => ((hW _).1 (h2 _ h5)).2 rfl⟩, mem_power.2 h2, h3⟩
  obtain ⟨h1, h2⟩ := hst.stat
  refine ⟨upair (power Y) (power Y), fun z hz => ?_, hDβ, ⟨fun z hz => ?_, fun e he => ?_⟩, h1,
    power Y, by simp, ⟨?_, fun X _ => hin X⟩⟩
  · rw [hdD] at hz; exact hz ▸ hdt
  · rw [hdD] at hz; exact hz ▸ hdt
  · obtain ⟨b, hb, hbU, hbe⟩ := h.exists_lift he (hβα _ (hωV _ hY))
    exact ⟨power Y, by simp, b, hb, hbe, by rw [hU, hbU]; exact fun z hz => mem_union.2 (.inr hz),
      fun X _ => hin X⟩
  · rw [hU, h2]
    intro y hy
    rw [hYs y hy]
    have h3 : (∅ : V) ∈ power Y := mem_power.2 fun z hz => (notMem_empty z hz).elim
    exact (hW _).2 ⟨hsub _ (hωV _ h0), fun h4 => notMem_empty (∅ : V) (by rwa [← h4] at h3)⟩

/-- **Exercise 2.9** (`ex:2.9-size`) for the size-`κ` tower: the set `a` is stationary if and only
if some condition below `[V_{β+1}]^κ` is incompatible with each element of `D`, and `a` is such a
condition if it is stationary. For `κ = ω` this says that `D` is not predense
(`exercise2_9_countable`). The argument is that of `exercise2_9`. The traces on `V_{β+1}` of the
elements of a condition below `[V_{β+1}]^κ` have size `κ`, so the condition itself takes the place
of the lift.

The paper has "`D` is not predense" for all `κ`. For an uncountable `κ`, the elements of a condition
that is incompatible with each element of `D` can have traces with fewer than `κ` elements on
`V_{β+1}`. Conditions that are incompatible with `[κ]^κ` exist, for example, if there is a
completely Jónsson cardinal between `κ` and `α` (`remark1_7_false_of_isComplJonsson`) or under
Chang's Conjecture (`remark1_7_false_of_chang`). If there are such conditions, but none is below
`[V_{β+1}]^κ`, and `[κ]^κ ∈ V_β`, then `D = {[κ]^κ}` is not predense and `a` is not stationary. This
is the case for `κ = ω₁` and `β = ω₁ + 2` if there is a measurable cardinal below `α`, GCH holds,
and `□_ν` holds for all cardinals `ν` with `ω₁ ≤ ν ≤ ℵ_{ω₁+2}`, for example in `L[U]`. The argument
for these models is not formalized here. -/
theorem exercise2_9_size (h : Suits (some κ) α) {β D : V} (hβ : β ∈ α)
    (hκβ : κ ≼ᶜ Vs (succ β)) (hDβ : D ⊆ Vs β) :
    (IsStatIn (pkEq (Vs (succ β)) κ) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) κ) D) ↔
      ∃ e, e ∈ tow (some κ) α ∧ Pr e (pkEq (Vs (succ β)) κ) ∧
        ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some κ) α ∧ Pr c e ∧ Pr c d) ∧
    (IsStatIn (pkEq (Vs (succ β)) κ) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) κ) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some κ) α ∧
        Pr c (missSet (pkEq (Vs (succ β)) κ) D) ∧ Pr c d) := by
  have hβo := h.lim.1.mem hβ
  have hDY := mem_Vs_succ_of_subset hβo hDβ
  have hsub := Vs_subset_succ hβo
  have hYα : Vs (succ β) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hβ)
  have hU : sUnion (pkEq (Vs (succ β)) κ) = Vs (succ β) :=
    h.sUnion_subs (X := Vs (succ β)) ⟨nonempty_iff.2 ⟨D, hDY⟩, fun κ' hκ' => by
      obtain rfl := Option.some.inj hκ'; exact hκβ⟩
  rw [isStatIn_iff_power (pkEq_subset _ _) (missSet_subset _ _)]
  have key : IsStatIn (power (Vs (succ β))) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) κ) D) →
      ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some κ) α ∧
        Pr c (missSet (pkEq (Vs (succ β)) κ) D) ∧ Pr c d := fun ha d hd ⟨c, hc, h1, h2⟩ =>
    not_pr_missSet ha hd (hsub d (hDβ d hd))
      (Subset.trans (sUnion_subset_Vs hβo (hDβ d hd)) hsub) (mem_tow.1 hc).2.1 h1 h2
  refine ⟨⟨fun ha => ⟨_, mem_tow.2 ⟨isTrans_mem_Vs h.lim
    (Subset.trans (missSet_subset _ _) (pkEq_subset _ _)) (power_mem_Vs h.lim hYα), ha.stat.1, ?_⟩,
    .of_subset (missSet_subset _ _) (by rw [ha.stat.2, hU]), key ha⟩, fun ⟨e, he, hePr, hi⟩ => ?_⟩,
    key⟩
  · rw [ha.stat.2]; exact missSet_subset _ _
  · by_contra ha
    have hY : Vs (succ β) ⊆ sUnion e := hU ▸ hePr.1
    suffices h1 : ∃ d c, d ∈ D ∧ c ⊆ e ∧ Stat c ∧ sUnion c = sUnion e ∧ Pr c d by
      obtain ⟨d, c, hd, hce, hc, hcU, hcd⟩ := h1
      exact hi d hd ⟨c, mem_tow_of_subset h.lim he hce hc hcU, .of_subset hce hcU, hcd⟩
    refine exists_pr_of_not_stat hDY (mem_tow.1 he).2.1 hY (pkEq_subset _ _)
      (fun d hd => Subset.trans (sUnion_subset_Vs hβo (hDβ d hd)) hsub) (fun f hf => ?_) ha
    obtain ⟨g₁, hg₁, h1⟩ := exists_closedSeq_inter hY hf
    obtain ⟨g₂, hg₂, h2⟩ := exists_closedSeq_mem (hY D hDY)
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_and hg₁ hg₂
    refine ⟨g, hg, fun Z hZ hcl => ?_⟩
    obtain ⟨h4, h5⟩ := h3 Z (subset_sUnion hZ) hcl
    exact ⟨Z ∩ Vs (succ β), fun z hz => (mem_inter.1 hz).1, by simpa [hU] using hePr.2 Z hZ,
      h1 Z h4, mem_inter.2 ⟨h2 Z h5, hDY⟩, fun d hd =>
        inter_inter_of (Subset.trans (sUnion_subset_Vs hβo (hDβ d hd)) hsub)⟩

/-- **Exercise 2.9** (`ex:2.9-size`) for the countable tower: the set `a` is stationary if and only
if `D` is not predense in `ℚ^ω_{<α}`. If `e` is incompatible with each element of `D`, then so is
the lift of `e` to `⋃ e ∪ V_{β+1}`. The elements of the lift that contain `ω` as a subset have
infinite traces on `V_{β+1}`, so they form a condition below `[V_{β+1}]^ω`, and `exercise2_9_size`
applies. -/
theorem exercise2_9_countable (h : Suits (some omega) α) {β D : V} (hβ : β ∈ α) (hω : omega ⊆ β)
    (hD : D ⊆ tow (some omega) α) (hDβ : D ⊆ Vs β) :
    IsStatIn (pkEq (Vs (succ β)) omega) (Vs (succ β)) (missSet (pkEq (Vs (succ β)) omega) D) ↔
      ¬ Predense (tow (some omega) α) D := by
  have hβo := h.lim.1.mem hβ
  have hωY : omega ≼ᶜ Vs (succ β) :=
    (omega_leC_Vs hβo hω).trans (leC_of_subset (Vs_subset_succ hβo))
  rw [(exercise2_9_size h hβ hωY hDβ).1]
  refine ⟨fun ⟨e, he, _, hi⟩ hp => ?_, fun hp => ?_⟩
  · obtain ⟨d, hd, hc⟩ := hp.2 e he
    exact hi d hd hc
  · have hp' : ∃ e, e ∈ tow (some omega) α ∧
        ∀ d, d ∈ D → ¬ ∃ c, c ∈ tow (some omega) α ∧ Pr c e ∧ Pr c d := by
      by_contra hcon
      push Not at hcon
      exact hp ⟨hD, fun e he => by simpa using hcon e he⟩
    obtain ⟨e, he, hi⟩ := hp'
    obtain ⟨b, hb, hbU, hbe⟩ := h.exists_lift he (Vs_mem_Vs h.lim (h.lim.2.2 _ hβ))
    have hY : Vs (succ β) ⊆ sUnion b := fun z hz => hbU ▸ mem_union.2 (.inr hz)
    have hωY' : omega ⊆ Vs (succ β) := fun n hn => (mem_Vs hβo.succ).2 (by
      rw [rk_ord (isOrd_of_mem_omega hn)]; exact mem_succ.2 (.inl (hω n hn)))
    -- the elements of the lift that contain the natural numbers
    obtain ⟨g, hg, h1⟩ := exists_closedSeq_omega (Subset.trans hωY' hY)
    obtain ⟨h2, h3⟩ := (mem_tow.1 hb).2.1.club hg
    have hs : sep b (ClosedSeq g) ⊆ b := fun Z hZ => ((mem_sep).1 hZ).1
    have hU := h.sUnion_subs (X := Vs (succ β)) ⟨nonempty_iff.2 ⟨D, mem_Vs_succ_of_subset hβo hDβ⟩,
      fun κ' hκ' => by obtain rfl := Option.some.inj hκ'; exact hωY⟩
    have h4 := (Pr.of_subset hs h3).trans hbe
    refine ⟨_, mem_tow_of_subset h.lim hb hs h2 h3, ⟨?_, fun Z hZ => ?_⟩,
      fun d hd ⟨c, hc, h5, h6⟩ => hi d hd ⟨c, hc, h5.trans h4, h6⟩⟩
    · exact hU.symm ▸ h3.symm ▸ hY
    · obtain ⟨hZb, hcl⟩ := (mem_sep).1 hZ
      have h5 : omega ⊆ Z := h1 Z (subset_sUnion hZb) hcl
      change Z ∩ sUnion (subs (some omega) (Vs (succ β))) ∈ pkEq (Vs (succ β)) omega
      rw [hU]
      exact mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz =>
        (mem_inter.1 hz).1).trans (mem_pkEq.1 ((mem_tow.1 hb).2.2 Z hZb)).2.1,
        leC_of_subset fun n hn => mem_inter.2 ⟨h5 n hn, hωY' n hn⟩⟩

/-- The lift of the condition `a` to the least level in `C`: the set of the `X ∈ subs o (V_γ)` with
`X ∩ ⋃ a ∈ a`, for the least `γ ∈ C` with `⋃ a ⊆ V_γ`. -/
noncomputable def liftC (o : Option V) (C a : V) : V :=
  sep (subs o (Vs (lst fun γ => γ ∈ C ∧ sUnion a ⊆ Vs γ))) fun X => X ∩ sUnion a ∈ a

/-- The lift of `a` to the least possible level `V_γ`, `γ ∈ C`, is a condition below `a`. -/
theorem liftC_spec (h : Suits o δ) {C a : V} (hC : IsClubOrd C δ) (hCl : ∀ γ, γ ∈ C → IsLim γ)
    (ha : a ∈ tow o δ) : ∃ γ, γ ∈ C ∧ sUnion a ⊆ Vs γ ∧
      liftC o C a = (sep (subs o (Vs γ)) fun X => X ∩ sUnion a ∈ a) ∧ liftC o C a ∈ tow o δ ∧
      sUnion (liftC o C a) = Vs γ ∧ Pr (liftC o C a) a := by
  have ha' := (mem_Vs h.lim.1).1 (mem_tow.1 ha).1
  obtain ⟨γ₀, h1, h2⟩ := hC.2.1 _ ha'
  have h3 : sUnion a ⊆ Vs γ₀ := fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact (mem_Vs (hCl _ h1).1).2 ((hCl _ h1).1.trans (rk_mem hz) (h2 _ (rk_mem hy)))
  obtain ⟨h4, h6⟩ : (lst fun γ => γ ∈ C ∧ sUnion a ⊆ Vs γ) ∈ C ∧
      sUnion a ⊆ Vs (lst fun γ => γ ∈ C ∧ sUnion a ⊆ Vs γ) :=
    (lst_spec (P := fun γ => γ ∈ C ∧ sUnion a ⊆ Vs γ) (hCl _ h1).1 ⟨h1, h3⟩ (by prove_def)).2.1
  exact ⟨_, h4, h6, rfl, h.lift_mem ha h6 (Vs_mem_Vs h.lim (hC.1 _ h4))⟩

/-- **Exercise 2.10** (`ex:2.10-equiv`). Let `C` be a club of limit ordinals in the strongly
inaccessible cardinal `δ`. Then each condition `a` of `ℙ_{<δ}` or `ℚ^κ_{<δ}` is equivalent to its
lift to the least possible level in `C`, so that the lifts of the elements of an antichain form an
antichain. If `d ≤ a, c`, then the lift of `d` to `⋃ d ∪ V_γ` is below `c` and the lift of `a`. -/
theorem exercise2_10_equiv (h : Suits o δ) {C : V} (hC : IsClubOrd C δ)
    (hCl : ∀ γ, γ ∈ C → IsLim γ) :
    (∀ a, a ∈ tow o δ → liftC o C a ∈ tow o δ ∧ EquivIn (tow o δ) a (liftC o C a)) ∧
    ∀ A, IsAnti (tow o δ) A → IsAnti (tow o δ) (repl A (liftC o C)) := by
  refine ⟨fun a ha => ?_, fun A hA => ⟨fun b hb => ?_, fun b hb b' hb' hne ⟨c, hc, h1, h2⟩ => ?_⟩⟩
  · obtain ⟨γ, hγ, h1, h2, h3, h4, h5⟩ := liftC_spec h hC hCl ha
    refine ⟨h3, fun c hc => ⟨fun ⟨d, hd, hdc, hda⟩ => ?_, fun ⟨d, hd, hdc, hdb⟩ =>
      ⟨d, hd, hdc, hdb.trans h5⟩⟩⟩
    obtain ⟨b, hb, hbU, hbd⟩ := h.exists_lift hd (Vs_mem_Vs h.lim (hC.1 _ hγ))
    refine ⟨b, hb, hbd.trans hdc, by rw [h4, hbU]; exact fun z hz => mem_union.2 (.inr hz),
      fun Z hZ => ?_⟩
    have h6 := (hbd.trans hda).2 Z hZ
    rw [h4, h2]
    refine (mem_sep).2 ⟨inter_mem_subs ((mem_tow.1 hb).2.2 Z hZ) ((mem_tow.1 ha).2.2 _ h6)
      (fun z hz => (mem_inter.1 hz).1) fun z hz => h1 z (mem_inter.1 hz).2, ?_⟩
    rwa [inter_inter_of h1]
  · obtain ⟨a, ha, rfl⟩ := (mem_repl (by unfold liftC; prove_def)).1 hb
    exact (liftC_spec h hC hCl (hA.1 a ha)).choose_spec.2.2.2.1
  · obtain ⟨a, ha, rfl⟩ := (mem_repl (by unfold liftC; prove_def)).1 hb
    obtain ⟨a', ha', rfl⟩ := (mem_repl (by unfold liftC; prove_def)).1 hb'
    obtain ⟨-, -, -, -, -, -, h3⟩ := liftC_spec h hC hCl (hA.1 a ha)
    obtain ⟨-, -, -, -, -, -, h4⟩ := liftC_spec h hC hCl (hA.1 a' ha')
    exact hA.2 a ha a' ha' (fun h5 => hne (h5 ▸ rfl)) ⟨c, hc, h1.trans h3, h2.trans h4⟩

/-- Let `B` be the set of the lifts of the elements of an antichain of size `δ` to levels in `C`,
and let `κ < δ` be a limit ordinal that is not in `C`. Then `B ∩ V_κ` is contained in `V_ξ` for some
`ξ < κ`, and some element of `B` with the union `V_γ`, `γ ≥ κ`, is incompatible with each element of
`B ∩ V_κ`. -/
theorem exists_incompat_liftC (h : Suits o δ) (hδ : IsInacc δ) {C A : V} (hC : IsClubOrd C δ)
    (hCl : ∀ γ, γ ∈ C → IsLim γ) (hA : IsAnti (tow o δ) A) (hAδ : δ ≼ᶜ A) (hκ : IsLim κ)
    (hκδ : κ ∈ δ) (hκC : κ ∉ C) : (∃ ξ, ξ ∈ κ ∧ repl A (liftC o C) ∩ Vs κ ⊆ Vs ξ) ∧
      ∃ a, a ∈ A ∧ Vs κ ⊆ sUnion (liftC o C a) ∧ ∀ d, d ∈ repl A (liftC o C) ∩ Vs κ →
        ¬ ∃ c, c ∈ tow o δ ∧ Pr c (liftC o C a) ∧ Pr c d := by
  have hB : ∀ b, b ∈ repl A (liftC o C) ↔ ∃ a, a ∈ A ∧ b = liftC o C a := fun b =>
    mem_repl (by unfold liftC; prove_def)
  have hBA := (exercise2_10_equiv h hC hCl).2 A hA
  constructor
  · -- the levels of the elements of `B ∩ V_κ` are bounded
    obtain ⟨ξ, hξ, h1⟩ : ∃ ξ, ξ ∈ κ ∧ ∀ γ, γ ∈ C → γ ∈ κ → γ ∈ ξ := by
      by_contra hcon
      push Not at hcon
      refine hκC (hC.2.2 κ hκδ hκ fun ξ hξ => ?_)
      obtain ⟨γ, h1, h2, h3⟩ := hcon ξ hξ
      exact ⟨γ, h1, h2, ((hCl γ h1).1.mem_or_subset (hκ.1.mem hξ)).resolve_left h3⟩
    refine ⟨succ ξ, hκ.2.2 ξ hξ, fun b hb => ?_⟩
    obtain ⟨hb, hbκ⟩ := mem_inter.1 hb
    obtain ⟨a, ha, rfl⟩ := (hB b).1 hb
    obtain ⟨γ, hγ, -, -, -, h2, -⟩ := liftC_spec h hC hCl (hA.1 a ha)
    have h3 : γ ∈ κ := ((hCl γ hγ).1.mem_or_subset hκ.1).resolve_right fun h3 => by
      have h4 := sUnion_mem_Vs hκ hbκ
      rw [h2] at h4
      exact mem_irrefl _ (Vs_mono hκ.1 (hCl γ hγ).1 h3 _ h4)
    refine mem_Vs_succ_of_subset (hκ.1.mem hξ) fun X hX => mem_Vs'.2 ⟨γ, h1 γ hγ h3, ?_⟩
    exact h2 ▸ subset_sUnion hX
  · -- the antichain is too large for `V_κ`
    obtain ⟨a, ha, h1⟩ : ∃ a, a ∈ A ∧ liftC o C a ∉ Vs κ := by
      by_contra hcon
      push Not at hcon
      have h1 : A ≼ᶜ Vs κ := leC_of (F := liftC o C) hcon (fun a b ha hb he => by
        by_contra hne
        obtain ⟨-, -, -, -, h2, -, h3⟩ := liftC_spec h hC hCl (hA.1 a ha)
        obtain ⟨-, -, -, -, -, -, h4⟩ := liftC_spec h hC hCl (hA.1 b hb)
        exact hA.2 a ha b hb hne ⟨_, h2, h3, he ▸ h4⟩) (by unfold liftC; prove_def)
      obtain ⟨γ, hγ, h2⟩ := hδ.sizeLt_Vs hκδ
      exact hδ.1.isCard.2 γ hγ ((hAδ.trans h1).trans h2)
    refine ⟨a, ha, ?_, fun d hd => hBA.2 _ ((hB _).2 ⟨a, ha, rfl⟩) d (mem_inter.1 hd).1 fun h2 =>
      h1 (h2 ▸ (mem_inter.1 hd).2)⟩
    obtain ⟨γ, hγ, -, -, -, h2, -⟩ := liftC_spec h hC hCl (hA.1 a ha)
    rw [h2]
    refine Vs_mono hκ.1 (hCl γ hγ).1 (((hCl γ hγ).1.mem_or_subset hκ.1).resolve_left fun h3 => ?_)
    exact h1 (isTrans_mem_Vs hκ (fun X hX => mem_power.2 (h2 ▸ subset_sUnion hX))
      (power_mem_Vs hκ (Vs_mem_Vs hκ h3)))

/-- **Exercise 2.10** (`ex:2.10`). Let `B` be the set of the lifts of the elements of an antichain
of size `δ` in `ℙ_{<δ}` to levels in `C`. If `κ < δ` is not in `C`, then `B ∩ ℙ_{<κ}` is not
predense in `ℙ_{<κ}`.

By the hint of the paper: `C ∩ κ` is bounded in `κ`, so `B ∩ V_κ ⊆ V_β` for some `β < κ`. This set
is not predense in `ℙ_{<δ}`, because `B` has other elements. By Exercise 2.9 for `δ`, the set of the
`X` that capture no element of `B ∩ V_κ` is stationary in `P(V_{β+1})`, and then Exercise 2.9 for
`κ` gives the claim.

Departure from the paper: the hint takes the largest element of `C` below `κ`, which does not exist
if `C ∩ κ` is empty. Any bound of `C ∩ κ` below `κ` suffices. -/
theorem exercise2_10 (h : Suits none δ) (hδ : IsInacc δ) {C A : V} (hC : IsClubOrd C δ)
    (hCl : ∀ γ, γ ∈ C → IsLim γ) (hA : IsAnti (tow none δ) A) (hAδ : δ ≼ᶜ A)
    (hκ : Suits none κ) (hκδ : κ ∈ δ) (hκC : κ ∉ C) :
    ¬ Predense (tow none κ) (repl A (liftC none C) ∩ Vs κ) := by
  obtain ⟨⟨ξ, hξ, h1⟩, a, ha, -, h2⟩ := exists_incompat_liftC h hδ hC hCl hA hAδ hκ.lim hκδ hκC
  have hβ : ξ ∪ omega ∈ κ := hκ.lim.1.union_mem hξ hκ.omega_mem
  have hD : repl A (liftC none C) ∩ Vs κ ⊆ Vs (ξ ∪ omega) := Subset.trans h1
    (Vs_mono (hκ.lim.1.mem hξ) (hκ.lim.1.mem hβ) fun z hz => mem_union.2 (.inl hz))
  have hω : (omega : V) ⊆ ξ ∪ omega := fun z hz => mem_union.2 (.inr hz)
  have hDδ : repl A (liftC none C) ∩ Vs κ ⊆ tow none δ := fun d hd =>
    ((exercise2_10_equiv h hC hCl).2 A hA).1 d (mem_inter.1 hd).1
  refine (exercise2_9 hκ hβ hω (fun d hd => mem_tow_none.2 ⟨(mem_inter.1 hd).2,
    (mem_tow_none.1 (hDδ d hd)).2⟩) hD).1.1
      ((exercise2_9 h (h.lim.1.trans hβ hκδ) hω hDδ hD).1.2 ?_)
  intro hp
  obtain ⟨-, -, -, -, h3, -⟩ := liftC_spec h hC hCl (hA.1 a ha)
  obtain ⟨d, hd, hc⟩ := hp.2 _ h3
  exact h2 d hd hc

/-- **Exercise 2.10** (`ex:2.10-size`) for the size-`l` tower. For an uncountable `l`, the elements
of the antichain are assumed to be below the condition `[l]^l`. The argument is that of
`exercise2_10`, with `β` so large that `l` injects into `V_β`.

The paper does not have this assumption. Without it the statement fails in the following case, for
the reason given in `exercise2_9_size`: the elements of an antichain of size `δ` in `ℚ^l_{<δ}` are
incompatible with `[l]^l`, no condition of `ℚ^l_{<κ}` is, and `l ⊆ V_γ` for some `γ ∈ C ∩ κ`. If
`[l]^l` is added to the antichain, then its lift is in `B ∩ V_κ`, so `B ∩ ℚ^l_{<κ}` is predense in
`ℚ^l_{<κ}`. This case occurs for `l = ω₁`, `κ = ω₁ + ω` and `C ∩ κ = {ω₁}` if `δ` is a limit of
measurable cardinals, GCH holds, and `□_ν` holds for all cardinals `ν` with `ω₁ ≤ ν < ℵ_{ω₁+ω}`. The
argument for these models is not formalized here. -/
theorem exercise2_10_size {l : V} (h : Suits (some l) δ) (hδ : IsInacc δ) (hl : l ∈ δ) {C A : V}
    (hC : IsClubOrd C δ) (hCl : ∀ γ, γ ∈ C → IsLim γ) (hA : IsAnti (tow (some l) δ) A)
    (hAδ : δ ≼ᶜ A) (hAl : l = omega ∨ ∀ a, a ∈ A → Pr a (pkEq l l))
    (hκ : Suits (some l) κ) (hκδ : κ ∈ δ) (hκC : κ ∉ C) :
    ¬ Predense (tow (some l) κ) (repl A (liftC (some l) C) ∩ Vs κ) := by
  obtain ⟨⟨ξ, hξ, h1⟩, a, ha, h0, h2⟩ := exists_incompat_liftC h hδ hC hCl hA hAδ hκ.lim hκδ hκC
  have hlω : omega ⊆ l := (h.size l rfl).2.1
  have hDδ : repl A (liftC (some l) C) ∩ Vs κ ⊆ tow (some l) δ := fun d hd =>
    ((exercise2_10_equiv h hC hCl).2 A hA).1 d (mem_inter.1 hd).1
  obtain ⟨-, -, -, -, h3, -, h4⟩ := liftC_spec h hC hCl (hA.1 a ha)
  -- a level `β` below `κ` such that `l` injects into `V_β`
  obtain ⟨S, hS, -, hlS⟩ := hκ.exists_fits (S := ∅) (ord_mem_Vs hκ.lim (empty_mem_lim hκ.lim))
  have hS' := (mem_Vs hκ.lim.1).1 hS
  have hβ : ξ ∪ rk S ∈ κ := hκ.lim.1.union_mem hξ hS'
  have hβo := hκ.lim.1.mem hβ
  have hD : repl A (liftC (some l) C) ∩ Vs κ ⊆ Vs (ξ ∪ rk S) := Subset.trans h1
    (Vs_mono (hκ.lim.1.mem hξ) hβo fun z hz => mem_union.2 (.inl hz))
  have hSβ : S ⊆ Vs (ξ ∪ rk S) := fun z hz =>
    (mem_Vs hβo).2 (mem_union.2 (.inr (rk_mem hz)))
  have hlβ : l ≼ᶜ Vs (succ (ξ ∪ rk S)) := (hlS.2 l rfl).trans
    (leC_of_subset (Subset.trans hSβ (Vs_subset_succ hβo)))
  have hU : sUnion (pkEq (Vs (succ (ξ ∪ rk S))) l) = Vs (succ (ξ ∪ rk S)) :=
    h.sUnion_subs (X := Vs (succ (ξ ∪ rk S))) ⟨nonempty_iff.2 ⟨_, mem_Vs_succ_of_subset hβo hD⟩,
      fun l' hl' => by obtain rfl := Option.some.inj hl'; exact hlβ⟩
  have hβb : Vs (succ (ξ ∪ rk S)) ⊆ sUnion (liftC (some l) C a) := Subset.trans
    (Vs_mono hβo.succ hκ.lim.1 (hκ.lim.1.1 _ (hκ.lim.2.2 _ hβ))) h0
  -- almost all elements of the lift of `a` have `l` elements in `l`
  obtain ⟨hlb, g₁, hg₁, h5⟩ : l ⊆ sUnion (liftC (some l) C a) ∧ ∃ g,
      IsFunc g (FinSeq (sUnion (liftC (some l) C a))) (sUnion (liftC (some l) C a)) ∧
        ∀ X, X ∈ liftC (some l) C a → ClosedSeq g X → l ≼ᶜ X ∩ l := by
    rcases hAl with rfl | hAl
    · have h5 : omega ⊆ sUnion (liftC (some omega) C a) := fun n hn =>
        h0 n (ord_mem_Vs hκ.lim (hκ.lim.1.trans hn hκ.omega_mem))
      obtain ⟨g, hg, h6⟩ := exists_closedSeq_omega h5
      exact ⟨h5, g, hg, fun X hX hcl => leC_of_subset fun n hn =>
        mem_inter.2 ⟨h6 X (subset_sUnion hX) hcl n hn, hn⟩⟩
    · have h5 : sUnion (pkEq l l) = l := h.sUnion_subs (X := l) ⟨nonempty_iff.2 ⟨∅, hlω _
        empty_mem_omega⟩, fun l' hl' => by obtain rfl := Option.some.inj hl'; exact .refl l⟩
      have h6 := h4.trans (hAl a ha)
      have h7 := h6.1
      rw [h5] at h7
      obtain ⟨g, hg, -⟩ := exists_closedSeq_mem (h7 _ (hlω _ empty_mem_omega))
      refine ⟨h7, g, hg, fun X hX _ => ?_⟩
      have h8 := h6.2 X hX
      rw [h5] at h8
      exact (mem_pkEq.1 h8).2.2
  obtain ⟨i, hi, hinj⟩ := hlβ
  have hi' : IsFunc i l (sUnion (liftC (some l) C a)) :=
    hi.isFn.isFunc fun x hx => hβb _ (hi.app_mem hx)
  obtain ⟨g₂, hg₂, h6⟩ := exists_closedSeq_app
    (nonempty_iff.2 ⟨_, hlb _ (hlω _ empty_mem_omega)⟩) hi'
  obtain ⟨g, hg, h7⟩ := exists_closedSeq_and hg₁ hg₂
  obtain ⟨h8, h9⟩ := (mem_tow.1 h3).2.1.club hg
  have hs : sep (liftC (some l) C a) (ClosedSeq g) ⊆ liftC (some l) C a :=
    fun X hX => ((mem_sep).1 hX).1
  have hsPr := Pr.of_subset hs h9
  have hDκ : repl A (liftC (some l) C) ∩ Vs κ ⊆ tow (some l) κ := fun d hd =>
    mem_tow.2 ⟨(mem_inter.1 hd).2, (mem_tow.1 (hDδ d hd)).2⟩
  have h10 : ∀ X, X ∈ sep (liftC (some l) C a) (ClosedSeq g) →
      X ∩ Vs (succ (ξ ∪ rk S)) ∈ pkEq (Vs (succ (ξ ∪ rk S))) l := fun X hX => by
    obtain ⟨hXb, hcl⟩ := (mem_sep).1 hX
    obtain ⟨h11, h12⟩ := h7 X (subset_sUnion hXb) hcl
    refine mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz =>
      (mem_inter.1 hz).1).trans (mem_pkEq.1 ((mem_tow.1 h3).2.2 X hXb)).2.1, (h5 X hXb h11).trans
        (leC_of (F := app i) (fun x hx => ?_) fun x y hx hy he =>
          hinj x y (mem_inter.1 hx).2 (mem_inter.1 hy).2 he)⟩
    obtain ⟨hxX, hxl⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨h6 X (subset_sUnion hXb) h12 x hxX hxl, hi.app_mem hxl⟩
  obtain ⟨e, he, -, h11⟩ := (exercise2_9_size hκ hβ ⟨i, hi, hinj⟩ hD).1.1
    ((exercise2_9_size h (h.lim.1.trans hβ hκδ) ⟨i, hi, hinj⟩ hD).1.2
      ⟨_, mem_tow_of_subset h.lim h3 hs h8 h9, ⟨by rw [hU, h9]; exact hβb, by rwa [hU]⟩,
        fun d hd ⟨c, hc, h11, h12⟩ => h2 d hd ⟨c, hc, h11.trans hsPr, h12⟩⟩)
  intro hp
  obtain ⟨d, hd, hc⟩ := hp.2 e he
  exact h11 d hd hc

end Larson2012
