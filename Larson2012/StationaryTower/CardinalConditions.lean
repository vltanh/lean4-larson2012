module

public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.StationarySets.ClosedSequences
public import Larson2012.Defs
public import SetModel.Forcing.SmallForcing

/-!
# Cardinals as conditions, and the beth function (Section 1, 1.14, 1.15 and before 1.17)

An infinite cardinal is a stationary subset of its power set if and only if it is regular and
uncountable (`exercise1_14_stat_iff`). The first statement of Exercise 1.14 asks only for
uncountable cofinality, and is false for singular cardinals (`exercise1_14_stat_false`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V}

/-! ### Ordinals that are closed under a function -/

theorem sUnion_eq_of_isLim (hl : IsLim l) : sUnion l = l := ext fun z => by
  rw [mem_sUnion]
  exact ⟨fun ⟨β, hβ, hz⟩ => hl.1.trans hz hβ, fun hz => ⟨_, hl.2.2 z hz, by simp⟩⟩

/-- Below an uncountable regular cardinal `λ` there are arbitrarily large ordinals that are closed
under a given function `f : λ^{<ω} → λ`: the supremum of a sequence of ordinals `α_n` such that
`f(s) < α_{n+1}` for all finite sequences `s` of elements of `α_n`. -/
theorem exists_closedSeq_ord {f β : V} (hl : IsReg l) (hω : omega ∈ l)
    (hf : IsFunc f (FinSeq l) l) (hβ : β ∈ l) : ∃ α, α ∈ l ∧ β ⊆ α ∧ ClosedSeq f α := by
  have hS := hl.smallCard hω
  have hO := hl.1.1
  let C : V → V := natRec β fun _ α => α ∪ bigU (FinSeq α) fun s => succ (app f s)
  have hC : DT fun c : Fin 1 → V => C (c 0) := by
    change DT fun c : Fin 1 → V => natRec β
      (fun _ α => α ∪ bigU (FinSeq α) fun s => succ (app f s)) (c 0)
    prove_def
  have hC' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf =>
    hC.subst (t := fun _ => _) fun _ => hf
  have h0 : C ∅ = β := natRec_empty (by prove_def)
  have hs : ∀ {k}, k ∈ (omega : V) →
      C (succ k) = C k ∪ bigU (FinSeq (C k)) fun s => succ (app f s) :=
    fun hk => natRec_succ (by prove_def) hk
  have h1 : ∀ k, k ∈ (omega : V) → C k ∈ l := fun k hk => by
    refine omega_induction (P := fun k => C k ∈ l) (by prove_def) (h0 ▸ hβ) (fun k hk ih => ?_) hk
    rw [hs hk]
    have h2 := hO.union_mem ih hω
    refine hO.union_mem ih (hS.sup_mem ⟨_, h2, FinSeq_leC_of_leC_ord (leC_of_subset fun z hz =>
      mem_union.2 (.inl hz)) (hO.mem h2) fun z hz => mem_union.2 (.inr hz)⟩ (by prove_def)
        fun s hs => hf.app_mem (FinSeq_subset (hO.1 _ ih) s hs))
  have hm : ∀ i j, j ∈ (omega : V) → i ∈ j → C i ⊆ C j := fun i j hj => by
    refine omega_induction (P := fun j => i ∈ j → C i ⊆ C j) (by prove_def)
      (fun h => (notMem_empty i h).elim) (fun j hj ih h => ?_) hj
    have h1 : C j ⊆ C (succ j) := by rw [hs hj]; exact fun z hz => mem_union.2 (.inl hz)
    rcases mem_succ.1 h with h | rfl
    · exact Subset.trans (ih h) h1
    · exact h1
  have hsup := hS.sup_mem (a := omega) hS.omega_lt hC h1
  refine ⟨bigU omega C, IsOrd.mem_of_subset_of_mem (isOrd_sUnion fun γ hγ => ?_) hO
    (fun z hz => ?_) hsup, fun z hz => (mem_bigU hC).2 ⟨∅, empty_mem_omega, h0 ▸ hz⟩,
    fun s hs' => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (mem_repl hC).1 hγ
    exact hO.mem (h1 k hk)
  · obtain ⟨k, hk, hz⟩ := (mem_bigU hC).1 hz
    exact (mem_bigU).2 ⟨k, hk, mem_succ.2 (.inl hz)⟩
  · obtain ⟨i, hi, h2⟩ := exists_stage_of_FinSeq hC hm hs'
    refine (mem_bigU hC).2 ⟨succ i, succ_mem_omega hi, ?_⟩
    rw [hs hi]
    exact mem_union.2 (.inr ((mem_bigU).2 ⟨s, h2, by simp⟩))

/-! ### Cardinals as stationary sets -/

/-- **Exercise 1.14** (`ex:1.14-stat`). An infinite cardinal `λ` is a stationary subset of
`P(⋃ λ)`, where `⋃ λ = λ`, if and only if it is regular and uncountable. The paper prints "If `λ` is
a cardinal of uncountable cofinality, then `λ` is a stationary subset of `P(⋃ λ)`", which is false
for singular cardinals (`exercise1_14_stat_false`).

For regular `λ` there are closed ordinals below `λ` (`exists_closedSeq_ord`). If `h : cof λ → λ` has
cofinal values and `cof λ < λ`, then `λ` is the only ordinal in `λ ∪ {λ}` that contains `cof λ` and
is closed under `h`. -/
theorem exercise1_14_stat_iff (hl : IsCard l) (hω : omega ⊆ l) :
    Stat l ↔ IsReg l ∧ omega ∈ l := by
  classical
  have hL := hl.isLim hω
  rw [stat_iff, sUnion_eq_of_isLim hL]
  constructor
  · rintro ⟨-, h⟩
    by_contra hcon
    have hωl : omega ∈ l := by
      refine ((isOrd_omega.subset_iff hl.1).1 hω).resolve_right fun h1 => ?_
      obtain ⟨f, hf, h2⟩ := exists_closedSeq_omega hω
      obtain ⟨A, hA, hcl⟩ := h f hf
      exact mem_irrefl A (h2 A (hl.1.1 A hA) hcl A (h1 ▸ hA))
    have hc : cof l ∈ l := ((isOrd_cof l).subset_iff hl.1).1 (cof_subset hl.1) |>.resolve_right
      fun h1 => hcon ⟨(isReg_iff_cof hL).2 h1, hωl⟩
    obtain ⟨g, hg, h1⟩ := exists_cofinal hl.1
    obtain ⟨f₁, hf₁, h2⟩ := exists_closedSeq_const hc
    obtain ⟨f₂, hf₂, h3⟩ := exists_closedSeq_op (nonempty_iff.2 ⟨_, hc⟩)
      (H := fun x _ => if x ∈ cof l then app g x else x) fun x _ hx _ => by
        split_ifs with h
        exacts [hg.app_mem h, hx]
    obtain ⟨f, hf, h4⟩ := exists_closedSeq_and hf₁ hf₂
    obtain ⟨A, hA, hcl⟩ := h f hf
    have hAl := hl.1.1 A hA
    obtain ⟨h5, h6⟩ := h4 A hAl hcl
    obtain ⟨ξ, hξ, h7⟩ := h1 A hA
    have h8 := (hl.1.mem hA).1 _ (h2 A h5) ξ hξ
    have h9 := h3 A hAl h6 ξ ξ h8 h8
    rw [ite_eq_left hξ] at h9
    exact mem_irrefl _ (h7 _ h9)
  · rintro ⟨h, hω⟩
    refine ⟨nonempty_iff.2 ⟨_, hω⟩, fun f hf => ?_⟩
    obtain ⟨α, h1, -, h2⟩ := exists_closedSeq_ord h hω hf hω
    exact ⟨α, h1, h2⟩

/-- **Exercise 1.14** (`ex:1.14-stat`) is false for singular cardinals of uncountable cofinality,
such as `ℶ_{ω₁}`. -/
theorem exercise1_14_stat_false : ∃ l : V, IsCard l ∧ omega ∈ cof l ∧ ¬ Stat l := by
  have h1 := isOmega1_csucc (V := V)
  have hR : IsReg (csucc omega : V) := h1.smallCard.1
  have hO := isOrd_csucc (omega : V)
  have hl := isCard_beth hO
  have hω := omega_subset_beth (csucc omega : V)
  -- `ω₁ < ℶ_{ω₁}`
  have h2 : csucc omega ∈ beth (csucc omega : V) := by
    have h3 : (∅ : V) ∈ csucc omega := (h1.2 _).2
      ⟨isOrd_empty, leC_of_subset (isOrd_omega.1 _ empty_mem_omega)⟩
    have h4 : (csucc omega : V) ⊆ beth (succ ∅) := by
      rw [beth_succ isOrd_empty, beth_empty]
      exact csucc_subset (isCard_card _).1 fun h =>
        not_power_leC (omega : V) ((leC_card _).trans h)
    exact hO.mem_of_subset_of_mem hl.1 h4 (beth_mem_beth (hR.1.2.2 _ h3))
  have h3 := hl.isLim hω
  refine ⟨_, hl, ?_, fun h => ?_⟩
  · -- a countable set of ordinals below `ℶ_{ω₁}` is bounded by some `ℶ_ξ` with `ξ < ω₁`
    refine (isOrd_omega.mem_or_subset (isOrd_cof _)).resolve_right fun h4 => ?_
    obtain ⟨g, hg, h5⟩ := exists_cofinal hl.1
    obtain ⟨k, -, h6⟩ := exists_fn (R := fun n ξ => ξ ∈ csucc omega ∧ app g n ∈ beth ξ)
      (cof (beth (csucc omega))) fun n hn => by
        have h7 := hg.app_mem hn
        rw [beth_lim hR.1] at h7
        exact (mem_bigU).1 h7
    obtain ⟨ξ, hξ, h7⟩ := exists_bound_of_countable hR.1 (hR.cof_eq.symm ▸ omega_mem_csucc
      (Subset.refl _)) (leC_of_subset h4) (F := app k) fun n hn => (h6 n hn).1
    obtain ⟨n, hn, h8⟩ := h5 _ (beth_mem_beth hξ)
    exact mem_irrefl _ (h8 _ (beth_mono ((hO.mem hξ).1 _ (h7 n hn)) _ (h6 n hn).2))
  · -- the values `ℶ_ξ` for `ξ < ω₁` are cofinal
    have h4 := ((exercise1_14_stat_iff hl hω).1 h).1.cof_eq
    have h5 : cof (beth (csucc omega : V)) ⊆ csucc omega :=
      cof_subset_of_cofinal (f := lam (csucc omega) beth) hO ((isFn_lam _).isFunc fun ξ hξ => by
        rw [app_lam hξ]; exact beth_mem_beth hξ) fun β hβ => by
          rw [beth_lim hR.1] at hβ
          obtain ⟨ξ, hξ, h6⟩ := (mem_bigU).1 hβ
          exact ⟨ξ, hξ, by rw [app_lam hξ]; exact (isOrd_beth ξ).1 _ h6⟩
    rw [h4] at h5
    exact mem_irrefl _ (h5 _ h2)

/-- **Exercise 1.14** (`ex:1.14-club`), for club sets. The paper says that `λ` is club only if
`λ = ω₁`. With Definition 1.1 the set `λ` is never club in `P(λ)`, because `λ` itself is closed
under every function and is not an element of `λ`. -/
theorem exercise1_14_not_club (hl : IsCard l) (hc : omega ∈ cof l) : ¬ Club l := by
  rintro ⟨f, hf, h⟩
  rw [sUnion_eq_of_isLim (isLim_of_cof hl.1 hc)] at hf h
  exact mem_irrefl l ((h l).2 ⟨mem_power.2 (Subset.refl l), closedSeq_self hf⟩)

/-- Some function on the finite sequences of elements of `ω₁` has only closed sets that are
ordinals: it codes surjections of `ω` on the nonempty elements of `ω₁`. -/
theorem exists_closedSeq_isOrd (hl : IsOmega1 l) :
    ∃ f, IsFunc f (FinSeq l) l ∧ ∀ A, A ⊆ l → ClosedSeq f A → IsOrd A := by
  classical
  have hω : omega ∈ l := (hl.2 _).2 ⟨isOrd_omega, .refl _⟩
  have hωl := hl.1.1 _ hω
  have h0 := hωl _ empty_mem_omega
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun β e => ∀ γ, γ ∈ β → ∃ k, k ∈ (omega : V) ∧ app e k = γ)
    l fun β hβ => by
      obtain ⟨e, -, -, h1⟩ := exists_enum_omega ∅ ((hl.2 β).1 hβ).2
      exact ⟨e, h1⟩
  obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_omega hωl
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_op (nonempty_iff.2 ⟨_, h0⟩)
    (H := fun β k => if app (app g β) k ∈ l then app (app g β) k else β) fun β k hβ _ => by
      split_ifs with h
      exacts [h, hβ]
  obtain ⟨f, hf, h3⟩ := exists_closedSeq_and hf₁ hf₂
  refine ⟨f, hf, fun A hA hcl => ?_⟩
  obtain ⟨h4, h5⟩ := h3 A hA hcl
  refine ⟨fun β hβ γ hγ => ?_, fun β hβ => (hl.1.mem (hA β hβ)).1⟩
  obtain ⟨k, hk, rfl⟩ := hg β (hA β hβ) γ hγ
  have h6 := h2 A hA h5 β k hβ (h1 A hA h4 k hk)
  rwa [ite_eq_left (hl.1.trans hγ (hA β hβ))] at h6

/-- If an ordinal `l` has an element `μ` that does not inject into the infinite cardinal `κ`, then
every club of `[l]^κ` has an element that is not an ordinal. -/
theorem exists_mem_club_not_isOrd {f μ : V} (hl : IsOrd l) (hκ : IsCard κ) (hκω : omega ⊆ κ)
    (hμ : μ ∈ l) (h : ¬ μ ≼ᶜ κ) (hf : IsFunc f (FinSeq l) l) :
    ∃ A, A ∈ pkEq l κ ∧ ClosedSeq f A ∧ ¬ IsOrd A := by
  have h1 : κ ⊆ μ := ((hl.mem hμ).mem_or_subset hκ.1).resolve_left fun h' =>
    h (leC_of_subset (hκ.1.1 μ h'))
  obtain ⟨A, h2, h3, h4⟩ := exists_closedSeq_pkEq hf (A := upair μ μ) (κ := κ) (fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ hμ) hκ.1 hκω
    ((fins_leC_omega (singleton_mem_fins hμ)).trans (leC_of_subset hκω))
    (leC_of_subset (Subset.trans h1 (hl.1 μ hμ)))
  refine ⟨A, h3, h4, fun h5 => h ?_⟩
  exact (leC_of_subset (h5.1 μ (h2 μ (by simp)))).trans (mem_pkEq.1 h3).2.1

/-- **Exercise 1.14** (`ex:1.14-club`). For a cardinal `λ` of uncountable cofinality, some
club of `P(λ)` is contained in `λ ∪ {λ}` if and only if `λ` contains a club of `[λ]^ω`, if and only
if `λ = ω₁`. For `λ = ω₁` a function codes surjections of `ω` on the countable ordinals, so
that its closed sets are ordinals. For `λ > ω₁` every club has a countable element that contains
`ω₁`. -/
theorem exercise1_14_club (hl : IsCard l) (hc : omega ∈ cof l) :
    ((∃ c, IsClubIn (power l) l c ∧ c ⊆ succ l) ↔ IsOmega1 l) ∧
    ((∃ c, IsClubIn (pkEq l omega) l c ∧ c ⊆ l) ↔ IsOmega1 l) := by
  have hω := omega_mem_of_cof hl.1 hc
  -- `ω₁ ∈ λ` if `λ ≠ ω₁`
  have key : ¬ IsOmega1 l → csucc omega ∈ l := fun h =>
    ((isOrd_csucc _).subset_iff hl.1).1 (hl.csucc_subset hω) |>.resolve_right fun h' =>
      h (isOmega1_iff.2 h'.symm)
  have hn : ∀ {f}, ¬ IsOmega1 l → IsFunc f (FinSeq l) l →
      ∃ A, A ∈ pkEq l omega ∧ ClosedSeq f A ∧ ¬ IsOrd A := fun h hf =>
    exists_mem_club_not_isOrd hl.1 isCard_omega (Subset.refl _) (key h) (not_csucc_leC _) hf
  refine ⟨⟨fun ⟨c, ⟨f, hf, h1⟩, h2⟩ => ?_, fun h => ?_⟩,
    ⟨fun ⟨c, ⟨f, hf, h1⟩, h2⟩ => ?_, fun h => ?_⟩⟩
  · by_contra h
    obtain ⟨A, h3, h4, h5⟩ := hn h hf
    exact h5 (hl.1.succ.mem (h2 A ((h1 A).2 ⟨mem_power.2 (mem_pkEq.1 h3).1, h4⟩)))
  · obtain ⟨f, hf, h1⟩ := exists_closedSeq_isOrd h
    refine ⟨_, isClubIn_clubOf hf, fun A hA => ?_⟩
    obtain ⟨h2, h3⟩ := mem_clubOf.1 hA
    have h2 := mem_power.1 h2
    exact ((h1 A h2 h3).mem_succ_iff hl.1).2 h2
  · by_contra h
    obtain ⟨A, h3, h4, h5⟩ := hn h hf
    exact h5 (hl.1.mem (h2 A ((h1 A).2 ⟨h3, h4⟩)))
  · obtain ⟨f, hf, h1⟩ := exists_closedSeq_isOrd h
    refine ⟨_, isClubIn_clubOf hf, fun A hA => ?_⟩
    obtain ⟨h2, h3⟩ := mem_clubOf.1 hA
    obtain ⟨h2, h4, -⟩ := mem_pkEq.1 h2
    exact (h.2 A).2 ⟨h1 A h2 h3, h4⟩

/-- **Exercise 1.14** (`ex:1.14-size`). For infinite cardinals `κ` and `λ`, the set `λ ∩ [λ]^κ` is
stationary in `[λ]^κ` only if `λ = κ⁺`. For `λ = κ⁺` it is stationary. An element
of `λ ∩ [λ]^κ` shows that `κ < λ`, and one that contains a given ordinal of `λ` shows that this
ordinal has size at most `κ`. For `λ = κ⁺`, each function on the finite sequences of elements of `λ`
has a closed ordinal between `κ` and `κ⁺` (`exists_closedSeq_ord`), and this ordinal has size
`κ`. -/
theorem exercise1_14_size (hκ : IsCard κ) (hκω : omega ⊆ κ) (hl : IsCard l) (hlω : omega ⊆ l) :
    IsStatIn (pkEq l κ) l (l ∩ pkEq l κ) ↔ l = csucc κ := by
  rw [isStatIn_iff]
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨f₀, hf₀, -⟩ := exists_closedSeq_omega hlω
    obtain ⟨A₀, hA₀, -⟩ := h f₀ hf₀
    obtain ⟨h1, h2⟩ := mem_inter.1 hA₀
    -- `κ < λ`, since an element of `λ` has size `κ`
    have h3 : κ ∈ l := (hκ.1.mem_or_subset hl.1).resolve_right fun h3 =>
      hκ.2 A₀ (h3 A₀ h1) (mem_pkEq.1 h2).2.2
    by_contra hne
    have h4 : csucc κ ∈ l := (((isOrd_csucc κ).subset_iff hl.1).1
      (hl.csucc_subset h3)).resolve_right fun h' => hne h'.symm
    obtain ⟨f, hf, h5⟩ := exists_closedSeq_const h4
    obtain ⟨A, hA, h6, hcl⟩ := h f hf
    exact not_csucc_leC κ ((leC_of_subset ((hl.1.mem (mem_inter.1 hA).1).1 _ (h5 A hcl))).trans
      (mem_pkEq.1 h6).2.1)
  · rintro rfl
    have h1 := isReg_csucc (leC_of_subset hκω)
    refine ⟨nonempty_iff.2 h1.1.2.1, fun A hA => mem_power.2 (mem_pkEq.1 (mem_inter.1 hA).2).1,
      fun f hf => ?_⟩
    obtain ⟨α, h2, h3, h4⟩ := exists_closedSeq_ord h1 (omega_mem_csucc hκω) hf
      (mem_csucc_self hκ.1)
    have h5 : α ∈ pkEq (csucc κ) κ :=
      mem_pkEq.2 ⟨hl.1.1 α h2, (mem_csucc.1 h2).2, leC_of_subset h3⟩
    exact ⟨α, mem_inter.2 ⟨h2, h5⟩, h5, h4⟩

/-- The set of the subsets of `ω₂` of order type `ω₁`. Chang's Conjecture is the statement that it
is stationary. -/
noncomputable def changSet (ω₁ ω₂ : V) : V := sep (power ω₂) fun X => ot X = ω₁

/-- Every element of `ω₂` belongs to a subset of `ω₂` of order type `ω₁`: the set of the first `ω₁`
ordinals from this element on. -/
theorem sUnion_changSet {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) :
    sUnion (changSet ω₁ ω₂) = ω₂ := by
  have hω₁ := h1.isCard
  have hω : omega ⊆ ω₁ := hω₁.1.1 _ ((h1.2 _).2 ⟨isOrd_omega, .refl _⟩)
  have hO : IsOrd ω₂ := h2 ▸ isOrd_csucc ω₁
  have hmem : ∀ {A}, A ∈ changSet ω₁ ω₂ ↔ A ⊆ ω₂ ∧ ot A = ω₁ := fun {A} => by
    rw [changSet, mem_sep, mem_power]
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨A, hA, hx⟩ := mem_sUnion.1 hx
    exact (hmem.1 hA).1 x hx
  · have hS : ∀ a, a ∈ ω₂ \ x → IsOrd a := fun a ha => hO.mem (mem_sdiff.1 ha).1
    have h3 : ω₁ ∈ ot (ω₂ \ x) := by
      refine (hω₁.1.mem_or_subset (isOrd_ot hS)).resolve_right fun h4 => ?_
      -- otherwise `ω₂` is the union of two sets of size at most `ω₁`
      refine not_csucc_leC ω₁ ((leC_of_subset fun z hz => ?_).trans (union_leC_ord hω₁.1 hω
        (mem_csucc.1 (h2 ▸ hx)).2 ((leC_ot hS).trans (leC_of_subset h4))))
      by_cases hzx : z ∈ x
      · exact mem_union.2 (.inl hzx)
      · exact mem_union.2 (.inr (mem_sdiff.2 ⟨h2 ▸ hz, hzx⟩))
    obtain ⟨a, ha, h4⟩ := (mem_ot_iff hS).1 h3
    obtain ⟨ha, hax⟩ := mem_sdiff.1 ha
    refine mem_sUnion.2 ⟨ω₂ \ x ∩ a, hmem.2 ⟨fun z hz => (mem_sdiff.1 (mem_inter.1 hz).1).1,
      h4.symm⟩, mem_inter.2 ⟨mem_sdiff.2 ⟨hx, mem_irrefl x⟩, ?_⟩⟩
    have hxO := hO.mem hx
    refine (hxO.mem_or_subset (hO.mem ha)).resolve_right fun h5 => ?_
    -- otherwise the initial segment is empty
    have h6 : ω₂ \ x ∩ a = ∅ := eq_empty_iff.2 fun z hz =>
      (mem_sdiff.1 (mem_inter.1 hz).1).2 (h5 z (mem_inter.1 hz).2)
    rw [h6, ot_of_isOrd isOrd_empty] at h4
    exact notMem_empty _ (h4 ▸ hω _ empty_mem_omega)

/-- **Remark 1.15** (`rem:1.15`). If Chang's Conjecture holds, then `[ω₂]^{ω₁} ∖ ω₂` is
stationary. Add `ω₁` as a value to a given function on the finite sequences. A closed set of order
type `ω₁` then contains `ω₁` as an element, so it is not an ordinal. -/
theorem remark1_15 {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁)
    (hC : Stat (changSet ω₁ ω₂)) : IsStatIn (pkEq ω₂ ω₁) ω₂ (pkEq ω₂ ω₁ \ ω₂) := by
  have hω₁ := h1.isCard
  have hω : omega ⊆ ω₁ := hω₁.1.1 _ ((h1.2 _).2 ⟨isOrd_omega, .refl _⟩)
  have hR : IsReg ω₂ := h2 ▸ isReg_csucc (leC_of_subset hω)
  have hO := hR.1.1
  have hm : ω₁ ∈ ω₂ := h2 ▸ mem_csucc_self hω₁.1
  have hmem : ∀ {A}, A ∈ changSet ω₁ ω₂ ↔ A ⊆ ω₂ ∧ ot A = ω₁ := fun {A} => by
    rw [changSet, mem_sep, mem_power]
  have hOA : ∀ {A}, A ⊆ ω₂ → ∀ a, a ∈ A → IsOrd a := fun hA a ha => hO.mem (hA a ha)
  rw [Stat, sUnion_changSet h1 h2, isStatIn_iff] at hC
  refine isStatIn_iff.2 ⟨hC.1, fun A hA => mem_power.2 (mem_pkEq.1 (mem_sdiff.1 hA).1).1,
    fun f hf => ?_⟩
  obtain ⟨f₁, hf₁, h3⟩ := exists_closedSeq_const hm
  obtain ⟨g, hg, h4⟩ := exists_closedSeq_and hf hf₁
  obtain ⟨A, hA, -, hcl⟩ := hC.2.2 g hg
  obtain ⟨hA, h5⟩ := hmem.1 hA
  obtain ⟨h6, h7⟩ := h4 A hA hcl
  have h8 : A ∈ pkEq ω₂ ω₁ := mem_pkEq.2 ⟨hA, h5 ▸ leC_ot (hOA hA), h5 ▸ ot_leC (hOA hA)⟩
  refine ⟨A, mem_sdiff.2 ⟨h8, fun h9 => ?_⟩, h8, h6⟩
  rw [ot_of_isOrd (hO.mem h9)] at h5
  exact mem_irrefl _ (h5 ▸ h3 A h7)

/-! ### Fixed points of the beth function -/

/-- **Before Lemma 1.17** (`def:beth`). The cardinals `ℶ_α`: `ℶ_0 = ℵ_0`, `ℶ_{α+1} = 2^{ℶ_α}`, and
`ℶ_β` is the supremum of the `ℶ_α` for `α < β` when `β` is a limit ordinal. -/
theorem beth_spec : beth ∅ = (omega : V) ∧
    (∀ α : V, IsOrd α → beth (succ α) = card (power (beth α))) ∧
    ∀ β : V, IsLim β → beth β = bigU β beth :=
  ⟨beth_empty, fun _ => beth_succ, fun _ => beth_lim⟩

/-- **Before Lemma 1.17** (`rem:beth-card`). For every ordinal `α`, `|V_{ω+α}| = ℶ_α`. The
proof is by induction on `α`. -/
theorem card_Vs_omegaAdd {α : V} (hα : IsOrd α) : card (Vs (omegaAdd α)) = beth α := by
  refine IsOrd.induction (P := fun α => card (Vs (omegaAdd α)) = beth α) (fun α hα ih => ?_) hα
  have hO := isOrd_omegaAdd hα
  have hc := isCard_card (Vs (omegaAdd α))
  -- the elements of `V_{ω+α}` are in `V_ω` or are subsets of `V_{ω+β}` for some `β < α`
  have h1 : Vs (omegaAdd α) ⊆ Vs omega ∪ bigU α fun β => power (Vs (omegaAdd β)) := fun x hx => by
    obtain ⟨γ, hγ, hx⟩ := mem_Vs'.1 hx
    rcases mem_omegaAdd.1 hγ with hγ | ⟨β, hβ, hγ⟩
    · exact mem_union.2 (.inl (mem_Vs'.2 ⟨γ, hγ, hx⟩))
    · have hβO := isOrd_omegaAdd (hα.mem hβ)
      have hγO := hβO.succ.mem hγ
      exact mem_union.2 (.inr ((mem_bigU).2 ⟨β, hβ, mem_power.2 (Subset.trans hx
        (Vs_mono hγO hβO ((hγO.mem_succ_iff hβO).1 hγ)))⟩))
  have h2 : ∀ β, β ∈ α → card (power (Vs (omegaAdd β))) = card (power (beth β)) := fun β hβ => by
    obtain ⟨h3, h4⟩ := card_eq_iff.1 ((ih β hβ).trans (isCard_beth (hα.mem hβ)).card_eq.symm)
    exact card_eq_iff.2 ⟨power_leC h3, power_leC h4⟩
  refine Subset.antisymm (card_subset_of_leC (isOrd_beth α) ((leC_of_subset h1).trans
    (union_leC_ord (isOrd_beth α) (omega_subset_beth α) (Vs_omega_leC.trans
      (leC_of_subset (omega_subset_beth α))) (bigU_leC_ord (isOrd_beth α) (omega_subset_beth α)
        (leC_of_subset (subset_beth hα)) (by prove_def) fun β hβ => ?_)))) fun z hz => ?_
  · refine (leC_card _).trans (leC_of_subset ?_)
    rw [h2 β hβ]
    exact fun z hz => mem_beth.2 (.inr ⟨β, hβ, hz⟩)
  · have h5 := omega_subset_omegaAdd α
    rcases mem_beth.1 hz with hz | ⟨β, hβ, hz⟩
    · have h6 : omega ⊆ Vs (omegaAdd α) := fun k hk =>
        (mem_Vs hO).2 (by rw [rk_ord (isOrd_omega.mem hk)]; exact h5 k hk)
      exact omega_subset_card (leC_of_subset h6) z hz
    · rw [← h2 β hβ] at hz
      have h6 : power (Vs (omegaAdd β)) ⊆ Vs (omegaAdd α) := fun x hx =>
        mem_Vs'.2 ⟨_, omegaAdd_mem hβ, mem_power.1 hx⟩
      exact card_subset_iff.2 (leC_of_subset h6) z hz

/-- **Before Lemma 1.17** (`rem:beth-fixed`). An uncountable cardinal `κ` satisfies `ℶ_κ = κ` if and
only if `|V_κ| = κ`. For `κ = ω` the second condition holds and the first one does not. -/
theorem isBethFixed_iff {κ : V} (hκ : IsCard κ) (hω : omega ∈ κ) :
    IsBethFixed κ ↔ beth κ = κ := by
  have h1 := card_Vs_omegaAdd hκ.1
  rw [hκ.omegaAdd_eq hω] at h1
  constructor
  · rintro ⟨-, -, h⟩
    rw [← h1]
    exact Subset.antisymm (card_subset_of_leC hκ.1 h) (by rw [h1]; exact subset_beth hκ.1)
  · intro h
    have h2 := leC_card (Vs κ)
    rw [h1, h] at h2
    exact ⟨hκ, hω, h2⟩

end Larson2012
