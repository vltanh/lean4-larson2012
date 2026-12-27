module

public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.CompletelyJonsson.Antichains
public import Larson2012.Wellfoundedness.SupremaAntichain
public import Larson2012.Wellfoundedness.SupremaConditions
public import Larson2012.StationaryTower.CardinalConditions
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Semi-proper sets of conditions (Section 3, 3.1 to 3.7)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ D : V}

theorem IsBethFixed.isLim (hκ : IsBethFixed κ) : IsLim κ :=
  hκ.1.isLim (hκ.1.1.1 _ hκ.2.1)

/-- **After Definition 3.1** (`rem:3.1-subset`). `ℚ^γ_{<κ} ⊆ ℙ_{<κ}`. -/
theorem remark3_1_subset (γ κ : V) : tow (some γ) κ ⊆ tow none κ := fun _ ha =>
  mem_tow_none.2 ⟨(mem_tow.1 ha).1, (mem_tow.1 ha).2.1⟩

/-- **After Definition 3.1** (`rem:3.1-size`). For `D ⊆ ℚ^γ_{<κ}` and `X ∈ sp(D)` with `|X| ≥ γ`,
the set `Y` can be chosen of the same size as `X`. The hypothesis `|X| ≥ γ` is needed, because `Y`
contains a set of size `γ`. -/
theorem remark3_1_size {γ X : V} (hD : D ⊆ tow (some γ) κ) (hX : X ∈ sp κ D) (hγ : γ ≼ᶜ X)
    (hω : omega ⊆ γ) : ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y ∧ Y ≼ᶜ X ∧ X ≼ᶜ Y := by
  obtain ⟨-, hX0, -, Y₀, hY₀, hXY, ⟨h1, h2⟩, d, hd, hdY, h3⟩ := mem_sp.1 hX
  obtain ⟨μ, hμ, hμω, hXμ, hμX⟩ := exists_infinite_card ((leC_of_subset hω).trans hγ)
  obtain ⟨f, hf, h4⟩ := remark1_2_mem hY₀.2.1
  have h5 := (mem_tow_some.1 (hD d hd)).2.2 _ h3
  obtain ⟨Y, hY, hYY, hYf, hYμ⟩ := exists_closedSeq hf (A := X ∪ (Y₀ ∩ sUnion d ∪ upair d d))
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact hXY z hz
      rcases mem_union.1 hz with hz | hz
      · exact (mem_inter.1 hz).1
      · rw [mem_upair, or_self] at hz; exact hz ▸ hdY) hμ.1 hμω
    (union_leC_ord hμ.1 hμω hXμ (union_leC_ord hμ.1 hμω (h5.1.trans (hγ.trans hXμ))
      (singleton_leC hμω)))
  have h6 : X ⊆ Y := fun z hz => hY z (mem_union.2 (.inl hz))
  refine ⟨Y, ⟨(h4 Y hYY hYf).trans hY₀, h6, ⟨fun z hz => mem_inter.2
    ⟨h6 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩, ?_⟩, d, hd, hY d (by simp), ?_⟩,
      hYμ.trans hμX, leC_of_subset h6⟩
  · refine Subset.antisymm (fun z hz => mem_inter.2 ⟨mem_inter.2 ⟨h6 z (mem_inter.1 hz).1,
      (mem_inter.1 hz).2⟩, subset_Vs_rk _ z hz⟩) fun z hz => ?_
    rw [h2]
    simp only [mem_inter] at hz ⊢
    exact ⟨⟨hYY z hz.1.1, hz.1.2⟩, hz.2⟩
  · rwa [show Y ∩ sUnion d = Y₀ ∩ sUnion d from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun hz => ⟨hYY z hz.1, hz.2⟩, fun hz => ⟨hY z (by simp [hz.1, hz.2]), hz.2⟩⟩]

/-- Let `g` be a function from `V_β` onto the limit ordinal `α > β`, and let `ρ` be the rank
function on `V_α`. If `X ⊆ Y` are elementary submodels of `V_{α+1}` with `β, g, ρ ∈ X` and `Y ∩ V_α`
end-extends `X ∩ V_α`, then `Y ∩ V_α = X ∩ V_α`: the elements of `Y ∩ α` are the values of `g` at
the elements of `Y ∩ V_β = X ∩ V_β`, so that the ranks of the elements of `Y ∩ V_α` are in `X`. -/
theorem EndExtends.inter_eq_of_surj (hα : IsLim α) {X Y g ρ β : V} (hX : IsElemSub X (Vs (succ α)))
    (hY : IsElemSub Y (Vs (succ α))) (hXY : X ⊆ Y) (h : EndExtends (Y ∩ Vs α) (X ∩ Vs α))
    (hβ : β ∈ α) (hβX : β ∈ X) (hg : IsFunc g (Vs β) α) (hgX : g ∈ X)
    (hgs : ∀ ξ, ξ ∈ α → ∃ z, z ∈ Vs β ∧ app g z = ξ) (hρ : IsFunc ρ (Vs α) α) (hρX : ρ ∈ X)
    (hρr : ∀ z, z ∈ Vs α → app ρ z = rk z) : Y ∩ Vs α = X ∩ Vs α := by
  have hαO := hα.1
  have hβO := hαO.mem hβ
  have hT : IsTrans (Vs (succ α)) := isTrans_Vs hαO.succ
  have h1 : ∀ {z ξ}, z ∈ Y → z ∈ Vs α → ξ ∈ X → ξ ∈ α → rk z ⊆ ξ →
      z ∈ X := fun hz hzα hξ hξα hr => by
    have h2 := rk_mem (mem_inter.2 ⟨hξ, ord_subset_Vs hαO _ hξα⟩)
    rw [rk_ord (hαO.mem hξα)] at h2
    have h3 := mem_inter.2 ⟨mem_inter.2 ⟨hz, hzα⟩, (mem_Vs (isOrd_rk (X ∩ Vs α))).2
      ((isOrd_rk _).mem_of_subset_of_mem (isOrd_rk _) hr h2)⟩
    rw [← h.2] at h3
    exact (mem_inter.1 h3).1
  refine Subset.antisymm (fun z hz => ?_) h.1
  obtain ⟨hz, hzα⟩ := mem_inter.1 hz
  have h2 := hY.app_mem_of_isTrans hT hρ (hXY _ hρX) hz hzα
  have h3 := hρ.app_mem hzα
  obtain ⟨u, hu, h4⟩ := hgs _ h3
  obtain ⟨x, hx, hxβ, h5⟩ := hY.exists_app_eq hT hg (hXY _ hgX) (by rwa [h4]) hu
  have h6 := h1 hx (Vs_mono hβO hαO (hαO.1 _ hβ) x hxβ) hβX hβ (hβO.1 _ ((mem_Vs hβO).1 hxβ))
  have h7 := hX.app_mem_of_isTrans hT hg hgX h6 hxβ
  rw [h5, h4] at h7
  exact mem_inter.2 ⟨h1 hz hzα h7 h3 (by rw [hρr z hzα]; exact Subset.refl _), hzα⟩

/-- If the limit ordinal `α > ω` is not a `ℶ`-fixed point, then `V_β` can be mapped onto `α` for
some `β < α`. -/
theorem exists_surj_Vs (hα : IsLim α) (hω : omega ∈ α) (h : ¬ IsBethFixed α) :
    ∃ β, β ∈ α ∧ ∃ g, IsFunc g (Vs β) α ∧ ∀ ξ, ξ ∈ α → ∃ z, z ∈ Vs β ∧ app g z = ξ := by
  obtain ⟨β, hβ, hle⟩ : ∃ β, β ∈ α ∧ α ≼ᶜ Vs β := by
    by_contra hcon
    push Not at hcon
    refine h ⟨⟨hα.1, fun γ hγ h1 => hcon γ hγ (h1.trans (leC_of_subset
      (ord_subset_Vs (hα.1.mem hγ))))⟩, hω, ?_⟩
    have h1 : Vs α ⊆ bigU α Vs := fun z hz => by
      obtain ⟨β, hβ, hz⟩ := mem_Vs'.1 hz
      exact (mem_bigU (by prove_def)).2 ⟨succ β, hα.2.2 β hβ, by
        rw [Vs_succ (hα.1.mem hβ)]; exact mem_power.2 hz⟩
    exact (leC_of_subset h1).trans (bigU_leC_ord hα.1 (hα.1.1 _ hω) (.refl _) (by prove_def)
      fun β hβ => (leC_total _ _).resolve_right (hcon β hβ))
  obtain ⟨i, hi, hinj⟩ := hle
  have h0 := empty_mem_lim hα
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ ∀ ζ, ζ ∈ α → app i ζ = z → ξ = ζ) (Vs β)
    fun z _ => by
      by_cases h1 : ∃ ζ, ζ ∈ α ∧ app i ζ = z
      · obtain ⟨ζ, hζ, rfl⟩ := h1
        exact ⟨ζ, hζ, fun ζ' hζ' h2 => hinj _ _ hζ hζ' h2.symm⟩
      · exact ⟨∅, h0, fun ζ hζ h2 => (h1 ⟨ζ, hζ, h2⟩).elim⟩
  exact ⟨β, hβ, g, hg.isFunc fun z hz => (h1 z hz).1, fun ξ hξ =>
    ⟨_, hi.app_mem hξ, (h1 _ (hi.app_mem hξ)).2 ξ hξ rfl⟩⟩

/-- If the limit ordinal `α > ω` is not a `ℶ`-fixed point, then some predense subset of `ℙ_{<α}` is
not semi-proper.

Such a set is `supSet`, for stationary sets `S (|V_η|⁺)`. For some `β < α` there is a function from
`V_β` onto `α`, and so every `Y ≺ V_{α+1}` that end-extends `X` below `V_α`, for `X` with the
suitable parameters, has the same trace on `V_α` as `X`. So `Y` can capture only an element of
`supSet` that `X` captures. By the theorem of Foreman and Magidor there are countable sets `X` that
capture none, because their suprema are in stationary sets disjoint from the sets `S (|V_η|⁺)`. -/
theorem exists_predense_not_isSemiProper (h : Suits none α) (hα : ¬ IsBethFixed α) :
    ∃ D, Predense (tow none α) D ∧ ¬ IsSemiProper α D := by
  have hαO := h.lim.1
  obtain ⟨I, hI⟩ := exists_isIdx hαO
  -- disjoint stationary sets
  obtain ⟨S, -, hS⟩ := exists_fn (R := fun k S => IsReg k → omega ∈ k →
    S ⊆ (sep k fun β => cof β = omega) ∧ StatO k S ∧
      StatO k (sep k fun β => cof β = omega ∧ β ∉ S)) (repl α fun η => csucc (Vs η)) fun k _ => by
        by_cases hk : IsReg k ∧ omega ∈ k
        · obtain ⟨S, hS⟩ := exists_statO_split (hk.1.smallCard hk.2) isReg_omega hk.2
          exact ⟨S, fun _ _ => hS⟩
        · exact ⟨∅, fun h1 h2 => (hk ⟨h1, h2⟩).elim⟩
  obtain ⟨T, -, hT⟩ := exists_fn (R := fun k T => T = sep k fun β => cof β = omega ∧ β ∉ app S k)
    (repl α fun η => csucc (Vs η)) fun k _ => ⟨_, rfl⟩
  have hreg : ∀ η, η ∈ α → omega ⊆ η → csucc (Vs η) ∈ (repl α fun η => csucc (Vs η)) ∧
      IsReg (csucc (Vs η)) ∧ omega ∈ csucc (Vs η) := fun η hη hω => by
    have h1 : omega ≼ᶜ Vs η := leC_of_subset (Subset.trans hω (ord_subset_Vs (hαO.mem hη)))
    exact ⟨(mem_repl (by prove_def)).2 ⟨η, hη, rfl⟩, isReg_csucc h1,
      mem_csucc.2 ⟨isOrd_omega, h1⟩⟩
  refine ⟨_, predense_supSet h hI (S := S) fun η hη hω => ?_, fun ⟨c, ⟨f, hf, hc⟩, hcs⟩ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hreg η hη hω
    obtain ⟨h4, h5, -⟩ := hS _ h1 h2 h3
    exact ⟨h5, fun δ hδ => ((mem_sep).1 (h4 δ hδ)).2⟩
  -- the parameters of the elementary submodels
  obtain ⟨β, hβ, g, hg, hgs⟩ := exists_surj_Vs h.lim h.omega_mem hα
  have hρ : IsFunc (lam (Vs α) rk) (Vs α) α := (isFn_lam _).isFunc fun z hz => by
    rw [app_lam hz]; exact (mem_Vs hαO).1 hz
  have hαV := ord_subset_Vs hαO
  have hpr : ∀ {A F : V}, A ⊆ Vs α → IsFunc F A α → F ∈ Vs (succ α) := fun hA hF =>
    mem_Vs_succ_of_subset hαO fun p hp => by
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hF.1 p hp)
      exact opair_mem_Vs h.lim (hA x hx) (hαV y hy)
  have hsub : Vs α ⊆ Vs (succ α) := Vs_subset_succ hαO
  obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_mem (hsub _ (hαV β hβ))
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_mem (hpr (Vs_mono (hαO.mem hβ) hαO (hαO.1 _ hβ)) hg)
  obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_mem (hpr (Subset.refl _) hρ)
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf hf₁
  obtain ⟨f₅, hf₅, h5⟩ := exists_closedSeq_and hf₂ hf₃
  obtain ⟨f₆, hf₆, h6⟩ := exists_closedSeq_and hf₄ hf₅
  obtain ⟨X, hXU, hXf, hXω, hXT⟩ := exists_closedSeq_forall_idxIn h.lim hI hsub (T := T)
    (fun η hη hω => by
      obtain ⟨h7, h8, h9⟩ := hreg η hη hω
      rw [hT _ h7]
      exact ⟨(hS _ h7 h8 h9).2.2, fun δ hδ => ⟨((mem_sep).1 hδ).1, ((mem_sep).1 hδ).2.1⟩⟩) hf₆
  obtain ⟨h7, h8⟩ := h6 X hXU hXf
  obtain ⟨h9, h10⟩ := h4 X hXU h7
  obtain ⟨h11, h12⟩ := h5 X hXU h8
  obtain ⟨-, hXE, -, Y, hY, hXY, hYX, d, hd, -, hYd⟩ := mem_sp.1 (hcs X ((hc X).2
    ⟨mem_Pk.2 ⟨hXU, omega, h.omega_mem, hXω⟩, h9⟩))
  have h13 := hYX.inter_eq_of_surj h.lim hXE hY hXY hβ (h1 X h10) hg (h2 X h11) hgs hρ (h3 X h12)
    fun z hz => app_lam hz
  obtain ⟨hdt, η, hη, hω, hηd, hdS⟩ := mem_supSet.1 hd
  have hdα := sUnion_subset_Vs hαO (mem_tow_none.1 hdt).1
  -- the set `X` has the same trace on `⋃ d`
  have h14 : Y ∩ sUnion d = X ∩ sUnion d := ext fun z => by
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hz => ?_
    have h15 : z ∈ Y ∩ Vs α ↔ z ∈ X ∩ Vs α := by rw [h13]
    simpa [hdα z hz] using h15
  rw [h14] at hYd
  obtain ⟨h15, h16⟩ := hdS _ hYd
  have h17 : idxIn I η (X ∩ sUnion d) = idxIn I η X := ext fun ξ => by
    rw [mem_idxIn, mem_idxIn, mem_inter]
    exact and_congr_right fun hξ => and_iff_left (hηd _ ((hI η hη hω).1.app_mem hξ))
  have h18 := hXT η hη hω (mem_inter.1 h15).1
  rw [h17] at h16
  rw [hT _ (hreg η hη hω).1, mem_sep] at h18
  exact h18.2.2 h16

/-- **Exercise 3.2** (`ex:3.2`). If `α > ω` is a limit ordinal that is not a `ℶ`-fixed point, and
`ℙ_{<α}` contains an antichain not contained in `ℙ_{<β}` for any `β < α`, then some predense subset
of `ℙ_{<α}` is not semi-proper. The paper defines semi-proper sets only for `ℶ`-fixed points; here
the same definition is used for the limit ordinal `α`.

The proof is `exists_predense_not_isSemiProper`, which does not use the antichain. -/
theorem exercise3_2 (h : Suits none α) (hα : ¬ IsBethFixed α)
    (_hA : ∃ A, IsAnti (tow none α) A ∧ ∀ β, β ∈ α → ¬ A ⊆ Vs β) :
    ∃ D, Predense (tow none α) D ∧ ¬ IsSemiProper α D :=
  exists_predense_not_isSemiProper h hα

/-- A set in `V_κ` has size less than `κ`, if `κ` is a `ℶ`-fixed point. -/
theorem IsBethFixed.sizeLt_of_mem (hκ : IsBethFixed κ) {x : V} (hx : x ∈ Vs κ) : SizeLt x κ := by
  have hκL := hκ.isLim
  have hr := (mem_Vs hκL.1).1 hx
  have h1 : x ⊆ Vs (rk x) := subset_Vs_rk x
  refine (sizeLt_iff_card_mem hκL.1).2 ?_
  rcases (isCard_card x).isOrd.mem_or_subset hκL.1 with h | h
  · exact h
  · exfalso
    have h2 : κ ≼ᶜ Vs (rk x) := (leC_of_subset h).trans ((card_leC x).trans (leC_of_subset h1))
    refine not_Vs_succ_leC (isOrd_rk x) h2 ((leC_of_subset ?_).trans hκ.2.2)
    exact isTrans_Vs hκL.1 _ (Vs_mem_Vs hκL (hκL.2.2 _ hr))

/-- The ordinals `μ` as in the definition of a size less than `κ` can be taken infinite. -/
theorem IsBethFixed.exists_ord (hκ : IsBethFixed κ) {x : V} (hx : SizeLt x κ) :
    ∃ μ, μ ∈ κ ∧ IsOrd μ ∧ omega ⊆ μ ∧ x ≼ᶜ μ := by
  obtain ⟨γ, hγ, hxγ⟩ := hx
  have hγO := hκ.1.1.mem hγ
  rcases hγO.mem_or_subset isOrd_omega with h | h
  · exact ⟨omega, hκ.2.1, isOrd_omega, Subset.refl _, hxγ.trans (leC_of_subset (isOrd_omega.1 _ h))⟩
  · exact ⟨γ, hγ, hγO, h, hxγ⟩

theorem mem_meet {a b x : V} : x ∈ meet a b ↔ x ⊆ sUnion a ∪ sUnion b ∧ x ∩ sUnion a ∈ a ∧
    x ∩ sUnion b ∈ b := by rw [meet, mem_sep, mem_power]

/-- If the set `meet a b` meets every club of `P(⋃ a ∪ ⋃ b)`, then it is a condition below the
conditions `a` and `b`. -/
theorem meet_mem_tow (h : Suits o α) {a b : V} (ha : a ∈ tow o α) (hb : b ∈ tow o α)
    (hm : ∀ f, IsFunc f (FinSeq (sUnion a ∪ sUnion b)) (sUnion a ∪ sUnion b) →
      ∃ Z, Z ∈ meet a b ∧ ClosedSeq f Z) :
    meet a b ∈ tow o α ∧ Pr (meet a b) a ∧ Pr (meet a b) b := by
  obtain ⟨haV, haS, has⟩ := mem_tow.1 ha
  obtain ⟨hbV, hbS, hbs⟩ := mem_tow.1 hb
  have hUa : sUnion a ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inl hz)
  have hUb : sUnion b ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inr hz)
  obtain ⟨z, hz⟩ := nonempty_iff.1 (stat_iff.1 haS).1
  obtain ⟨h1, hU⟩ := (isStatIn_iff.2 ⟨nonempty_iff.2 ⟨z, hUa z hz⟩, fun x hx =>
    mem_power.2 (mem_meet.1 hx).1, fun f hf => by
      obtain ⟨Z, hZ, h1⟩ := hm f hf
      exact ⟨Z, hZ, mem_power.2 (mem_meet.1 hZ).1, h1⟩⟩ :
        IsStatIn (power (sUnion a ∪ sUnion b)) (sUnion a ∪ sUnion b) (meet a b)).stat
  refine ⟨mem_tow.2 ⟨?_, h1, fun x hx => ?_⟩, ⟨hU ▸ hUa, fun x hx => (mem_meet.1 hx).2.1⟩,
    ⟨hU ▸ hUb, fun x hx => (mem_meet.1 hx).2.2⟩⟩
  · exact isTrans_mem_Vs h.lim (fun x hx => mem_power.2 (mem_meet.1 hx).1) (power_mem_Vs h.lim
      (union_mem_Vs h.lim (sUnion_mem_Vs h.lim haV) (sUnion_mem_Vs h.lim hbV)))
  · rw [hU]
    obtain ⟨h2, h3, h4⟩ := mem_meet.1 hx
    cases o with
    | none => exact mem_power.2 h2
    | some γ =>
      have h5 := (mem_pkEq.1 (has _ h3)).2
      have h6 := (mem_pkEq.1 (hbs _ h4)).2
      obtain ⟨hγ, hγω, -⟩ := h.size γ rfl
      refine mem_pkEq.2 ⟨h2, (leC_of_subset fun z hz => ?_).trans
        (union_leC_ord hγ.1 hγω h5.1 h6.1), h5.2.trans (leC_of_subset fun z hz =>
          (mem_inter.1 hz).1)⟩
      rw [mem_union, mem_inter, mem_inter]
      exact (mem_union.1 (h2 z hz)).imp (⟨hz, ·⟩) (⟨hz, ·⟩)

/-- Two conditions `a, b ∈ Y ≺ V_κ` with `Y ∩ ⋃ a ∈ a` and `Y ∩ ⋃ b ∈ b` are compatible. Otherwise
`Y` contains a function without closed sets in `meet a b`, and `Y ∩ (⋃ a ∪ ⋃ b)` is such a set. -/
theorem exists_pr_of_captured (h : Suits o κ) {Y a b : V} (hY : IsElemSub Y (Vs κ))
    (ha : a ∈ tow o κ) (hb : b ∈ tow o κ) (haY : a ∈ Y) (hbY : b ∈ Y) (h1 : Y ∩ sUnion a ∈ a)
    (h2 : Y ∩ sUnion b ∈ b) : ∃ c, c ∈ tow o κ ∧ Pr c a ∧ Pr c b := by
  have hl := h.lim
  have hω := h.omega_mem
  refine ⟨_, meet_mem_tow h ha hb ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, h3⟩ := hcon
  have hUV := union_mem_Vs hl (sUnion_mem_Vs hl (mem_tow.1 ha).1)
    (sUnion_mem_Vs hl (mem_tow.1 hb).1)
  obtain ⟨g, hg, h4, h5⟩ := hY.exists_mem (P := fun f => IsFunc f (FinSeq (sUnion a ∪ sUnion b))
    (sUnion a ∪ sUnion b) ∧ ∀ Z, Z ∈ Vs κ → (Z ⊆ sUnion a ∪ sUnion b ∧ Z ∩ sUnion a ∈ a ∧
      Z ∩ sUnion b ∈ b) → ¬ ClosedSeq f Z) (by prove_in)
    ⟨f, isTrans_mem_Vs hl hf.1 (prod_mem_Vs hl (FinSeq_mem_Vs hl hω hUV) hUV), hf,
      fun Z _ hZ => h3 Z (mem_meet.2 hZ)⟩
  refine h5 (Y ∩ (sUnion a ∪ sUnion b)) (isTrans_mem_Vs hl (fun z hz => (mem_inter.1 hz).2) hUV)
    ⟨fun z hz => (mem_inter.1 hz).2, ?_, ?_⟩ fun s hs => ?_
  · rwa [inter_inter_of fun z hz => mem_union.2 (.inl hz)]
  · rwa [inter_inter_of fun z hz => mem_union.2 (.inr hz)]
  · have h6 := hY.finSeq_mem hl hω (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    have h7 : DefF (Vs κ) Y fun z => app g z := by prove_in
    exact mem_inter.2 ⟨hY.app_mem_of_defF hl h7 h6,
      h4.app_mem (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩

/-- If `Y ∩ V_κ` end-extends `X ∩ V_κ`, then `X` and `Y` have the same trace on `⋃ e` for each
`e ∈ X ∩ V_κ`. -/
theorem EndExtends.inter_sUnion_eq (hκ : IsOrd κ) {X Y e : V}
    (h : EndExtends (Y ∩ Vs κ) (X ∩ Vs κ)) (he : e ∈ X) (heκ : e ∈ Vs κ) :
    Y ∩ sUnion e = X ∩ sUnion e := by
  have hU := sUnion_subset_Vs hκ heκ
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨hzY, hz⟩ := mem_inter.1 hz
    refine mem_inter.2 ⟨?_, hz⟩
    have h1 : z ∈ Y ∩ Vs κ ∩ Vs (rk (X ∩ Vs κ)) := by
      refine mem_inter.2 ⟨mem_inter.2 ⟨hzY, hU z hz⟩, (mem_Vs (isOrd_rk _)).2 ?_⟩
      obtain ⟨u, hu, hz⟩ := mem_sUnion.1 hz
      exact (isOrd_rk _).trans (rk_mem hz) ((isOrd_rk _).trans (rk_mem hu)
        (rk_mem (mem_inter.2 ⟨he, heκ⟩)))
    rw [← h.2] at h1
    exact (mem_inter.1 h1).1
  · obtain ⟨hzX, hz⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨(mem_inter.1 (h.1 z (mem_inter.2 ⟨hzX, hU z hz⟩))).1, hz⟩

/-- A condition `e` that has its trace in an element `X` of `sp(D)`, with `e ∈ X`, is compatible
with an element of `D`. -/
theorem exists_pr_of_mem_sp (h : Suits o κ) (hD : D ⊆ tow o κ) {X e : V} (hX : X ∈ sp κ D)
    (he : e ∈ tow o κ) (heX : e ∈ X) (h1 : X ∩ sUnion e ∈ e) :
    ∃ d, d ∈ D ∧ ∃ c, c ∈ tow o κ ∧ Pr c e ∧ Pr c d := by
  obtain ⟨-, -, -, Y, hY, hXY, hYX, d, hd, hdY, h2⟩ := mem_sp.1 hX
  have heκ := (mem_tow.1 he).1
  have hdκ := (mem_tow.1 (hD d hd)).1
  have h3 : ∀ {a}, a ∈ Vs κ → Y ∩ sUnion a ∈ a → Y ∩ Vs κ ∩ sUnion a ∈ a := fun ha h' => by
    rwa [show Y ∩ Vs κ ∩ sUnion _ = Y ∩ sUnion _ from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun hz => ⟨⟨hz.1, sUnion_subset_Vs h.lim.1 ha z hz.2⟩, hz.2⟩⟩]
  exact ⟨d, hd, exists_pr_of_captured h (hY.inter_Vs h.lim) he (hD d hd)
    (mem_inter.2 ⟨hXY e heX, heκ⟩) (mem_inter.2 ⟨hdY, hdκ⟩)
      (h3 heκ (by rwa [hYX.inter_sUnion_eq h.lim.1 heX heκ])) (h3 hdκ h2)⟩

theorem suits_none (hκ : IsBethFixed κ) : Suits none κ :=
  ⟨hκ.isLim, hκ.2.1, fun _ h => by cases h⟩

/-- For a condition `e` there are sets in `subs o (V_{κ+1})` that contain `e`, have their trace on
`⋃ e` in `e`, and are closed under a given function. -/
theorem exists_closed_trace (h : Suits o κ) {e f : V} (he : e ∈ tow o κ)
    (hf : IsFunc f (FinSeq (Vs (succ κ))) (Vs (succ κ))) :
    ∃ B, B ∈ subs o (Vs (succ κ)) ∧ B ∩ sUnion e ∈ e ∧ e ∈ B ∧ ClosedSeq f B := by
  have heκ := (mem_tow.1 he).1
  have hsub := Vs_subset_succ h.lim.1
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_mem (hsub e heκ)
  obtain ⟨k, hk, h2⟩ := exists_closedSeq_and hf hg
  obtain ⟨B, hB, hBV, hBk⟩ := (isStatIn_iff.1 (h.isStatIn_lift he
    (Subset.trans (sUnion_subset_Vs h.lim.1 heκ) hsub))).2.2 k hk
  rw [mem_sep] at hB
  obtain ⟨h3, h4⟩ := h2 B (mem_power.1 hBV) hBk
  exact ⟨B, hB.1, hB.2, h1 B h4, h3⟩

/-- **Exercise 3.3** (`ex:3.3`). Every semi-proper subset of `ℙ_{<κ}` is predense. For a condition
`e` some `X ∈ sp(D)` has `e ∈ X` and `X ∩ ⋃ e ∈ e`. The extension `Y` of `X` has the same trace on
`⋃ e` and captures some `d ∈ D`, so that `d` and `e` are compatible. -/
theorem exercise3_3 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) (hs : IsSemiProper κ D) :
    Predense (tow none κ) D := by
  have h := suits_none hκ
  refine ⟨hD, fun e he => ?_⟩
  obtain ⟨c, ⟨f, hf, hc⟩, hcD⟩ := hs
  have heκ := (mem_tow.1 he).1
  obtain ⟨B, hB, h1, heB, hBf⟩ := exists_closed_trace h he hf
  have hBV : B ⊆ Vs (succ κ) := mem_power.1 hB
  -- a closed subset of `B` of size less than `κ` with the same trace on `⋃ e`
  have h2 : B ∩ sUnion e ∪ upair e e ⊆ B := fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact (mem_inter.1 hz).1
    · rw [mem_upair, or_self] at hz; exact hz ▸ heB
  obtain ⟨μ, hμ, hμO, hμω, h3⟩ := hκ.exists_ord (hκ.sizeLt_of_mem
    (sUnion_mem_Vs h.lim heκ))
  obtain ⟨X, hX, hXB, hXf, hXμ⟩ := exists_closedSeq_sub hf hBV hBf h2 hμO hμω
    (union_leC_ord hμO hμω ((leC_of_subset fun z hz => (mem_inter.1 hz).2).trans h3)
      (singleton_leC hμω))
  have h4 : X ∩ sUnion e = B ∩ sUnion e := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun hz => ⟨hXB z hz.1, hz.2⟩, fun hz => ⟨hX z (mem_union.2 (.inl (mem_inter.2 hz))),
      hz.2⟩⟩
  exact exists_pr_of_mem_sp h hD (hcD X ((hc X).2 ⟨mem_Pk.2 ⟨Subset.trans hXB hBV, μ, hμ, hXμ⟩,
    hXf⟩)) he (hX e (by simp)) (by rwa [h4])

/-- Let `c` be a club of `[V_{κ+1}]^γ`, and let `e` be a condition of the size-`γ` tower. If the
elements `X` of `c` with `X ∩ ⋃ e ∈ e` belong to `sp(D)`, then `e` is compatible with an element of
`D`. -/
theorem exists_pr_of_isClubIn {γ c e : V} (h : Suits (some γ) κ) (hD : D ⊆ tow (some γ) κ)
    (hc : IsClubIn (pkEq (Vs (succ κ)) γ) (Vs (succ κ)) c) (he : e ∈ tow (some γ) κ)
    (hce : ∀ X, X ∈ c → X ∩ sUnion e ∈ e → X ∈ sp κ D) :
    ∃ d, d ∈ D ∧ ∃ c, c ∈ tow (some γ) κ ∧ Pr c e ∧ Pr c d := by
  obtain ⟨f, hf, hc⟩ := hc
  obtain ⟨B, hB, h1, heB, hBf⟩ := exists_closed_trace h he hf
  exact exists_pr_of_mem_sp h hD (hce B ((hc B).2 ⟨hB, hBf⟩) h1) he heB h1

/-- **Exercise 3.3** (`ex:3.3-size`) for the size-`γ` tower, with the same proof as `exercise3_3`.
-/
theorem exercise3_3_size {γ : V} (h : Suits (some γ) κ) (hD : D ⊆ tow (some γ) κ)
    (hs : IsSemiProperFor (some γ) κ D) : Predense (tow (some γ) κ) D :=
  let ⟨_, hc, hcD⟩ := hs
  ⟨hD, fun _ he => exists_pr_of_isClubIn h hD hc he fun X hX _ => hcD X hX⟩

/-- **Exercise 3.4**, for both kinds of towers: if the set of the `Z ∈ S` that capture no element of
`D ⊆ V_β` is not stationary in `P(V_{β+1})`, then almost all sets `X ⊆ V_{κ+1}` whose trace on
`V_{β+1}` is in `S` capture an element of `D`. -/
theorem exists_closedSeq_capturesBy (hκ : IsLim κ) {β S : V} (hβ : β ∈ κ) (hDβ : D ⊆ Vs β)
    (hS : S ⊆ power (Vs (succ β)))
    (h : ¬ IsStatIn (power (Vs (succ β))) (Vs (succ β)) (missSet S D)) :
    ∃ f, IsFunc f (FinSeq (Vs (succ κ))) (Vs (succ κ)) ∧ ∀ X, X ⊆ Vs (succ κ) → ClosedSeq f X →
      IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧
        (X ∩ Vs (succ β) ∈ S → CapturesBy κ (Vs (succ κ)) D X X) := by
  have hβO := hκ.1.mem hβ
  have hD1 := mem_Vs_succ_of_subset hβO hDβ
  have hsub : Vs (succ β) ⊆ Vs (succ κ) :=
    Subset.trans (isTrans_Vs hκ.1 _ (Vs_mem_Vs hκ (hκ.2.2 β hβ))) (Vs_subset_succ hκ.1)
  have h1 : ∃ f, IsFunc f (FinSeq (Vs (succ β))) (Vs (succ β)) ∧
      ∀ Z, Z ∈ missSet S D → ¬ ClosedSeq f Z := by
    by_contra hcon
    push Not at hcon
    refine h (isStatIn_iff.2 ⟨nonempty_iff.2 ⟨D, hD1⟩, Subset.trans (missSet_subset S D) hS,
      fun f hf => ?_⟩)
    obtain ⟨Z, hZ, h1⟩ := hcon f hf
    exact ⟨Z, hZ, hS Z (missSet_subset S D Z hZ), h1⟩
  obtain ⟨f, hf, h1⟩ := h1
  obtain ⟨f₁, hf₁, h2⟩ := exists_closedSeq_inter hsub hf
  obtain ⟨f₂, hf₂, h3⟩ := remark1_2_mem (M := Vs (succ κ)) (nonempty_iff.2 ⟨D, hsub D hD1⟩)
  obtain ⟨f₃, hf₃, h4⟩ := exists_closedSeq_mem (hsub D hD1)
  obtain ⟨f₄, hf₄, h5⟩ := exists_closedSeq_and hf₁ hf₂
  obtain ⟨g, hg, h6⟩ := exists_closedSeq_and hf₄ hf₃
  refine ⟨g, hg, fun X hX hXg => ?_⟩
  obtain ⟨h7, h8⟩ := h6 X hX hXg
  obtain ⟨h9, h10⟩ := h5 X hX h7
  have hE := h3 X hX h10
  have hDX := h4 X h8
  refine ⟨hE, hDX, fun hXS => ?_⟩
  have h11 : ¬ X ∩ Vs (succ β) ∈ missSet S D := fun h => h1 _ h (h2 X h9)
  rw [mem_missSet] at h11
  push Not at h11
  obtain ⟨d, hd, hdX, h12⟩ := h11 hXS (mem_inter.2 ⟨hDX, hD1⟩)
  have hdβ : sUnion d ⊆ Vs (succ β) :=
    Subset.trans (sUnion_subset_Vs hβO (hDβ d hd)) (Vs_subset_succ hβO)
  rw [inter_inter_of hdβ] at h12
  refine ⟨hE, Subset.refl _, ⟨Subset.refl _, ?_⟩, d, hd, (mem_inter.1 hdX).1, h12⟩
  exact (inter_eq_left_of (subset_Vs_rk _)).symm

/-- **Exercise 3.4** (`ex:3.4`). Every predense subset `D` of `ℙ_{<κ}` in `V_κ` is semi-proper, and
the set `Y` in the definition can be `X` itself. For `D ⊆ V_β` the set of the `Z ⊆ V_{β+1}` with
`D ∈ Z` that capture no element of `D` is incompatible with each element of `D`, so it is not
stationary. -/
theorem exercise3_4 (hκ : IsBethFixed κ) (hD : Predense (tow none κ) D) (hDκ : D ∈ Vs κ) :
    IsSemiProper κ D ∧ ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧
      ∀ X, X ∈ c → CapturesBy κ (Vs (succ κ)) D X X := by
  have h := suits_none hκ
  have hκL := hκ.isLim
  obtain ⟨β, hβ, hDβ⟩ := mem_Vs'.1 hDκ
  have hβO := hκL.1.mem hβ
  have hYκ := Vs_mem_Vs hκL (hκL.2.2 β hβ)
  obtain ⟨f, hf, h1⟩ := exists_closedSeq_capturesBy hκL hβ hDβ (Subset.refl _) fun h2 => by
    obtain ⟨h3, h4⟩ := h2.stat
    obtain ⟨d, hd, c, hc, h5, h6⟩ := hD.2 _ (mem_tow_none.2 ⟨isTrans_mem_Vs hκL
      (missSet_subset _ _) (power_mem_Vs hκL hYκ), h3⟩)
    exact not_pr_missSet h2 hd (Vs_subset_succ hβO d (hDβ d hd))
      (Subset.trans (sUnion_subset_Vs hβO (hDβ d hd)) (Vs_subset_succ hβO))
        (mem_tow.1 hc).2.1 h5 h6
  have h2 : ∀ X, X ∈ clubOf (Pk κ (Vs (succ κ))) f → CapturesBy κ (Vs (succ κ)) D X X :=
    fun X hX => by
      obtain ⟨h3, h4⟩ := mem_clubOf.1 hX
      exact (h1 X (mem_Pk.1 h3).1 h4).2.2 (mem_power.2 fun z hz => (mem_inter.1 hz).2)
  refine ⟨⟨_, isClubIn_clubOf hf, fun X hX => ?_⟩, _, isClubIn_clubOf hf, h2⟩
  obtain ⟨h3, h4⟩ := mem_clubOf.1 hX
  obtain ⟨h5, h6, -⟩ := h1 X (mem_Pk.1 h3).1 h4
  exact mem_sp.2 ⟨mem_Pk.1 h3, h5, h6, X, h2 X hX⟩

/-- **Exercise 3.4** (`ex:3.4-size`) for the size-`γ` tower, with the same proof as `exercise3_4`,
for the sets `X` with `|X ∩ γ| = γ`: almost all `X ∈ [V_{κ+1}]^γ` with `|X ∩ γ| = γ` belong to
`sp(D)`. It is enough that `D` is predense below the condition `[γ]^γ`, that is, each condition
below `[γ]^γ` is compatible with an element of `D`.

The conclusion is restricted to these `X`, because the elements of the conditions in `D` have size
`γ`. If `D ⊆ V_β` and `β ∈ X`, then an extension `Y` of `X` as in Definition 3.1 has the same trace
on `V_β` as `X`, so that it captures no element of `D` if `|X ∩ V_β| < γ`. For `γ = ω` the
condition `|X ∩ γ| = γ` holds on a club, so it changes nothing. -/
theorem exercise3_4_size {γ : V} (h : Suits (some γ) κ) (hγ : γ ∈ κ)
    (hD : ∀ a, a ∈ tow (some γ) κ → Pr a (pkEq γ γ) →
      ∃ b, b ∈ D ∧ ∃ d, d ∈ tow (some γ) κ ∧ Pr d a ∧ Pr d b) (hDκ : D ∈ Vs κ) :
    ∃ c, IsClubIn (pkEq (Vs (succ κ)) γ) (Vs (succ κ)) c ∧
      ∀ X, X ∈ c → γ ≼ᶜ X ∩ γ → X ∈ sp κ D := by
  have hκL := h.lim
  obtain ⟨hγC, hγω, -⟩ := h.size γ rfl
  -- a level `β ≥ γ` that contains the elements of `D`
  obtain ⟨β, hβ, hDβ, hγβ⟩ : ∃ β, β ∈ κ ∧ D ⊆ Vs β ∧ γ ⊆ β := by
    obtain ⟨β, hβ, hDβ⟩ := mem_Vs'.1 hDκ
    have hβO := hκL.1.mem hβ
    rcases hβO.mem_or_subset hγC.1 with h1 | h1
    · exact ⟨γ, hγ, Subset.trans hDβ (Vs_mono hβO hγC.1 (hγC.1.1 _ h1)), Subset.refl _⟩
    · exact ⟨β, hβ, hDβ, h1⟩
  have hβO := hκL.1.mem hβ
  have hYκ := Vs_mem_Vs hκL (hκL.2.2 β hβ)
  have hγY : γ ⊆ Vs (succ β) := fun z hz => Vs_subset_succ hβO z
    ((mem_Vs hβO).2 (by rw [rk_ord (hγC.1.mem hz)]; exact hγβ z hz))
  let S : V := sep (pkEq (Vs (succ β)) γ) fun Z => γ ≼ᶜ Z ∩ γ
  have hS : S ⊆ power (Vs (succ β)) := fun Z hZ => by
    simp only [S] at hZ
    rw [mem_sep] at hZ; exact pkEq_subset _ _ Z hZ.1
  obtain ⟨f, hf, h1⟩ := exists_closedSeq_capturesBy hκL hβ hDβ hS fun h2 => by
    obtain ⟨h3, h4⟩ := h2.stat
    have h5 : ∀ Z, Z ∈ missSet S D → Z ∈ pkEq (Vs (succ β)) γ ∧ γ ≼ᶜ Z ∩ γ := fun Z hZ => by
      have := missSet_subset _ _ Z hZ
      simp only [S] at this
      rwa [mem_sep] at this
    obtain ⟨d, hd, c, hc, h6, h7⟩ := hD _ (mem_tow.2 ⟨isTrans_mem_Vs hκL
      (Subset.trans (missSet_subset _ _) hS) (power_mem_Vs hκL hYκ), h3, fun Z hZ => by
        rw [h4]; exact (h5 Z hZ).1⟩) (by
          have h8 := h.sUnion_subs (X := γ) ⟨nonempty_iff.2 ⟨∅, hγω _ empty_mem_omega⟩,
            fun γ' h' => by cases h'; exact leC_of_subset (Subset.refl _)⟩
          change sUnion (pkEq γ γ) = γ at h8
          refine ⟨by rw [h8, h4]; exact hγY, fun Z hZ => ?_⟩
          rw [h8]
          exact mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz =>
            (mem_inter.1 hz).2).trans (leC_of_subset (Subset.refl _)), (h5 Z hZ).2⟩)
    exact not_pr_missSet h2 hd (Vs_subset_succ hβO d (hDβ d hd))
      (Subset.trans (sUnion_subset_Vs hβO (hDβ d hd)) (Vs_subset_succ hβO))
        (mem_tow.1 hc).2.1 h6 h7
  refine ⟨_, isClubIn_clubOf hf, fun X hX hXγ => ?_⟩
  obtain ⟨h3, h4⟩ := mem_clubOf.1 hX
  obtain ⟨h5, h6, h7⟩ := mem_pkEq.1 h3
  obtain ⟨h8, h9, h10⟩ := h1 X h5 h4
  have h11 : X ∩ Vs (succ β) ∩ γ = X ∩ γ := inter_inter_of hγY
  refine mem_sp.2 ⟨⟨h5, γ, hγ, h6⟩, h8, h9, X, h10 ?_⟩
  simp only [S]
  rw [mem_sep, mem_pkEq, h11]
  exact ⟨⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h6,
    hXγ.trans (leC_of_subset fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1,
      hγY z (mem_inter.1 hz).2⟩)⟩, hXγ⟩

/-- The property of the extension lemma 3.5 for `V_l`: every `X ≺ V_l` of size less than `κ` with
`κ, D ∈ X` has an extension `Y ≺ V_l` that end-extends it below `V_κ` and captures an element of
`D`. -/
def ExtendsIn (κ D l : V) : Prop := ∀ X, IsElemSub X (Vs l) → SizeLt X κ → κ ∈ X → D ∈ X →
  ∃ Y, CapturesBy κ (Vs l) D X Y

/-- The set `Y` in the proof of Lemma 3.5: the values `f(a)` of the functions `f ∈ X` with domain
`V_κ` at the elements `a` of `W ∩ V_κ`. -/
noncomputable def valuesAt (κ X W : V) : V :=
  bigU (sep X fun f => IsFn f (Vs κ)) fun f => repl (W ∩ Vs κ) (app f)

theorem mem_valuesAt {X W y : V} : y ∈ valuesAt κ X W ↔
    ∃ f, f ∈ X ∧ IsFn f (Vs κ) ∧ ∃ a, a ∈ W ∧ a ∈ Vs κ ∧ y = app f a := by
  rw [valuesAt, mem_bigU (by prove_def)]
  constructor
  · rintro ⟨f, hf, hy⟩
    rw [mem_sep] at hf
    rw [mem_repl] at hy
    obtain ⟨a, ha, hy⟩ := hy
    exact ⟨f, hf.1, hf.2, a, (mem_inter.1 ha).1, (mem_inter.1 ha).2, hy⟩
  · rintro ⟨f, hf, hf', a, ha, ha', rfl⟩
    refine ⟨f, ?_, ?_⟩
    · rw [mem_sep]; exact ⟨hf, hf'⟩
    · rw [mem_repl]; exact ⟨a, mem_inter.2 ⟨ha, ha'⟩, rfl⟩

/-- The values of the functions in `X` at the elements of `W` contain `X`. -/
theorem subset_valuesAt {l X W : V} (hl : IsLim l) (hκ : IsLim κ)
    (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X) (hW : IsElemSub W (Vs (succ κ))) :
    X ⊆ valuesAt κ X W := fun x hx => by
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl (.Vs hl hX (.id hl hX)) hκX
  obtain ⟨a, ha⟩ := nonempty_iff.1 (hW.inter_Vs hκ).2.1
  obtain ⟨f, hf, h1, h2⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
    app f a = x) (by prove_in) ⟨lam (Vs κ) fun _ => x, lam_mem_Vs hl (hX.1 _ hVX)
      (upair_mem_Vs hl (hX.1 x hx) (hX.1 x hx)) (by prove_def) fun a _ => by simp, isFn_lam _,
        fun a ha => app_lam ha⟩
  exact mem_valuesAt.2 ⟨f, hf, h1, a, (mem_inter.1 ha).1, (mem_inter.1 ha).2,
    (h2 a (mem_inter.1 ha).2).symm⟩

/-- **The theorem of Łoś** for the values of the functions of `X` at the elements of `W`: they form
an elementary submodel of `V_l`, if for each definable relation with a witness for `a ∈ V_κ` some
element of `X` contains a witness. By the criterion of Tarski and Vaught it is enough to find
witnesses, and a function in `X` chooses them for all arguments in `V_κ`. -/
theorem isElemSub_valuesAt {l X W : V} (hl : IsLim l) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X)
    (hb : ∀ P : V → V → Prop, (DP fun c : Fin 2 → V => P (c 0) (c 1)) →
      DefP (Vs l) X (fun p => P (pfst p) (psnd p)) → ∀ a, a ∈ Vs κ →
        (∃ x, x ∈ Vs l ∧ P a x) → ∃ B, B ∈ X ∧ ∃ x, x ∈ B ∧ P a x)
    (hW : IsElemSub W (Vs (succ κ))) : IsElemSub (valuesAt κ X W) (Vs l) := by
  have hWκ := hW.inter_Vs hκ
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl (.Vs hl hX (.id hl hX)) hκX
  have hκl : κ ∈ l := by
    have := (mem_Vs hl.1).1 (hX.1 κ hκX)
    rwa [rk_ord hκ.1] at this
  have hωl : omega ∈ l := hl.1.1 _ hκl _ hω
  have hωX := hX.Vs_omega_subset hl hωl
  have hXY := subset_valuesAt hl hκ hX hκX hW
  refine isElemSub_of_exists (fun y hy => ?_) ?_ fun c hc s hs x hx h => ?_
  · obtain ⟨f, hf, -, a, -, -, rfl⟩ := mem_valuesAt.1 hy
    exact app_mem_Vs hl (hX.1 f hf)
  · exact nonempty_iff.2 ⟨κ, hXY κ hκX⟩
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  -- the functions and the arguments that give the values of `s`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun i p => ∃ f, ∃ a, p = opair f a ∧ f ∈ X ∧
    IsFn f (Vs κ) ∧ a ∈ W ∩ Vs κ ∧ app s i = app f a) k fun i hi => by
      obtain ⟨f, hf, h1, a, ha, ha', h2⟩ := mem_valuesAt.1 (hs.app_mem hi)
      exact ⟨_, f, a, rfl, hf, h1, mem_inter.2 ⟨ha, ha'⟩, h2⟩
  let F : V := lam k fun i => pfst (app g i)
  let A : V := lam k fun i => psnd (app g i)
  have hg' : ∀ i, i ∈ k → app F i ∈ X ∧ app A i ∈ W ∩ Vs κ ∧
      app s i = app (app F i) (app A i) := fun i hi => by
    obtain ⟨f, a, h1, h2, -, h3, h4⟩ := hg i hi
    have h5 : app F i = f := by simp only [F]; rw [app_lam hi, h1, pfst_opair]
    have h6 : app A i = a := by simp only [A]; rw [app_lam hi, h1, psnd_opair]
    rw [h5, h6]; exact ⟨h2, h3, h4⟩
  have hFX : F ∈ X := hX.finSeq_mem hl hωl (mem_FinSeq.2 ⟨k, hk,
    (isFn_lam _).isFunc fun i hi => (hg' i hi).1⟩)
  have hAW : A ∈ W ∩ Vs κ := hWκ.finSeq_mem hκ hω (mem_FinSeq.2 ⟨k, hk,
    (isFn_lam _).isFunc fun i hi => (hg' i hi).2.1⟩)
  have hkX : k ∈ X := hωX k (ord_mem_Vs isLim_omega hk)
  -- the formula, as a relation between the argument and the value
  let P : V → V → Prop := fun a x => ∃ S, S ∈ Vs l ∧ ((IsFn S k ∧ ∀ i, i ∈ k →
    app S i = app (app F i) (app a i)) ∧ (IsFn (snoc S x) (succ k) ∧ snoc S x ∈ Sat (Vs l) c))
  have hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def
  have hP' : DefP (Vs l) X fun p => P (pfst p) (psnd p) :=
    DefP.ex hl hX (P := fun p S => (IsFn S k ∧ ∀ i, i ∈ k → app S i = app (app F i)
      (app (pfst p) i)) ∧ (IsFn (snoc S (psnd p)) (succ k) ∧ snoc S (psnd p) ∈ Sat (Vs l) c))
      (.and hl hX (by prove_in) ((defP_Sat hl hωl hX c hc (succ k) (succ_mem_omega hk)).comp
        hl hX (by prove_in)))
  have hsl : IsFunc s k (Vs l) := hs.isFn.isFunc fun i hi => by
    rw [(hg' i hi).2.2]; exact app_mem_Vs hl (hX.1 _ (hg' i hi).1)
  have hsV : s ∈ Vs l := (IsElemSub.refl (nonempty_iff.2 ⟨κ, hX.1 κ hκX⟩)).finSeq_mem hl hωl
    (mem_FinSeq.2 ⟨k, hk, hsl⟩)
  have hPs : ∀ x, x ∈ Vs l → (P A x ↔ snoc s x ∈ Sat (Vs l) c) := fun x hx => by
    constructor
    · rintro ⟨S, -, ⟨h1, h2⟩, -, h3⟩
      rwa [show S = s from h1.ext hs.isFn fun i hi => by rw [h2 i hi, (hg' i hi).2.2] ] at h3
    · exact fun h => ⟨s, hsV, ⟨hs.isFn, fun i hi => (hg' i hi).2.2⟩, (isFunc_snoc hsl hx).isFn, h⟩
  obtain ⟨B, hB, x₁, hx₁, h1⟩ := hb P hP hP' A (mem_inter.1 hAW).2 ⟨x, hx, (hPs x hx).2 h⟩
  -- a function in `X` that chooses witnesses in `B`
  obtain ⟨e, he, h2, h3⟩ := hX.exists_mem (P := fun e => IsFn e (Vs κ) ∧ ∀ a, a ∈ Vs κ →
    (app e a ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a (app e a)))) (.and hl hX (by prove_in)
      (DefP.ball hl hX (P := fun e a => app e a ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a (app e a)))
        (by prove_in) (.and hl hX (by prove_in) (.imp hl hX (DefP.bex hl hX
          (P := fun p x => P (psnd p) x) (by prove_in) (hP'.rel₂ hl hX (by prove_in)
            (by prove_in))) (hP'.rel₂ hl hX (by prove_in) (by prove_in)))))) (by
      obtain ⟨e, h2, h3⟩ := exists_fn (R := fun a y => y ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a y))
        (Vs κ) fun a _ => by
          by_cases h4 : ∃ x, x ∈ B ∧ P a x
          · obtain ⟨x, hx, h4⟩ := h4
            exact ⟨x, hx, fun _ => h4⟩
          · exact ⟨x₁, hx₁, fun h => (h4 h).elim⟩
      exact ⟨e, isTrans_mem_Vs hl (h2.isFunc fun a ha => (h3 a ha).1).1
        (prod_mem_Vs hl (hX.1 _ hVX) (hX.1 B hB)), h2, h3⟩)
  have h4 := h3 A (mem_inter.1 hAW).2
  exact ⟨app e A, mem_valuesAt.2 ⟨e, he, h2, A, (mem_inter.1 hAW).1, (mem_inter.1 hAW).2, rfl⟩,
    (hPs _ (isTrans_Vs hl.1 _ (hX.1 B hB) _ h4.1)).1 (h4.2 ⟨x₁, hx₁, h1⟩)⟩

theorem lst_isLim (hκ : IsOrd κ) : IsLim (lst fun l : V => IsLim l ∧ κ ∈ l) ∧
    κ ∈ lst fun l : V => IsLim l ∧ κ ∈ l := by
  obtain ⟨Λ, h1, h2, -⟩ := exists_add_omega hκ
  exact (lst_spec (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩).2.1

/-- An elementary submodel of `V_{κ+ω}` that contains `κ` contains ordinals cofinal in `κ + ω`. -/
theorem IsElemSub.exists_ord_lst {X β : V} (hκ : IsOrd κ)
    (hX : IsElemSub X (Vs (lst fun l : V => IsLim l ∧ κ ∈ l))) (hκX : κ ∈ X)
    (hβ : β ∈ lst fun l : V => IsLim l ∧ κ ∈ l) : ∃ γ, γ ∈ X ∧ IsOrd γ ∧ β ∈ γ := by
  obtain ⟨hl, hκl⟩ := lst_isLim hκ
  obtain ⟨Λ, h1, h2, h3⟩ := exists_add_omega hκ
  have h4 := lst_subset (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩
  obtain ⟨k, hk, h5, -⟩ := h3 β (h4 β hβ)
  have h6 : ∀ k, k ∈ (omega : V) → addN κ k ∈ X ∧ IsOrd (addN κ k) := fun k hk =>
    omega_induction (P := fun k => addN κ k ∈ X ∧ IsOrd (addN κ k)) (by unfold addN; prove_def)
      (by rw [addN_zero]; exact ⟨hκX, hκ⟩)
      (fun k _ ih => by
        rw [addN_succ]
        exact ⟨hX.app_mem_of_defF hl (.succ hl hX (.id hl hX)) ih.1, ih.2.succ⟩) hk
  obtain ⟨h7, h8⟩ := h6 _ (succ_mem_omega hk)
  refine ⟨_, h7, h8, ?_⟩
  rw [addN_succ] at h8 ⊢
  exact mem_succ.2 (((hl.1.mem hβ).mem_or_subset (h6 k hk).2).imp id fun h =>
    Subset.antisymm h5 h)

/-- **Proof of Lemma 3.5** (`lem:3.5-proof`). For `X ≺ V_λ`, where `λ > κ` is regular or the least
limit ordinal above `κ`, with `κ ∈ X`, and a set `W ≺ V_{κ+1}` that extends `X ∩ V_{κ+1}` as in the
definition of `sp(D)`, the set of the values `f(a)`, for `f ∈ X` with domain `V_κ` and
`a ∈ W ∩ V_κ`, extends `X` in the same way. A function `f : V_κ → V_κ` in `X` is an element of
`X ∩ V_{κ+1} ⊆ W`, so that the new set has the same trace on `V_κ` as `W`.

For other limit ordinals `λ` the claim can fail. Let `κ` be measurable, `λ = κ + κ` and
`D = {P({∅})}`. For a countable `X ≺ V_λ` with `κ, D ∈ X` there is a set `W` as above such that
`W ∩ κ` has an element `η` above all ordinals of `X ∩ κ`. The set of the values contains `κ` and
`η`, and not `κ + η`, which is definable from them in `V_λ`. -/
theorem lemma3_5_values (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) {l X W : V}
    (hl : IsReg l ∨ l = lst fun l => IsLim l ∧ κ ∈ l) (hκl : κ ∈ l) (hX : IsElemSub X (Vs l))
    (hκX : κ ∈ X) (hW : CapturesBy κ (Vs (succ κ)) D (X ∩ Vs (succ κ)) W) :
    CapturesBy κ (Vs l) D X (valuesAt κ X W) := by
  obtain ⟨hW1, hW2, ⟨hW3, hW4⟩, d, hd, hdW, hd'⟩ := hW
  have hκL := hκ.isLim
  have hl' : IsLim l := by
    rcases hl with hl | rfl
    · exact hl.1
    · exact (lst_isLim hκ.1.1).1
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl' (.Vs hl' hX (.id hl' hX)) hκX
  have hXY := subset_valuesAt hl' hκL hX hκX hW1
  have hsub : Vs κ ⊆ Vs (succ κ) := Vs_mono hκ.1.1 hκ.1.1.succ fun z hz => mem_succ.2 (.inl hz)
  have hY : IsElemSub (valuesAt κ X W) (Vs l) := by
    refine isElemSub_valuesAt hl' hκL hκ.2.1 hX hκX (fun P hP hP' a ha hx => ?_) hW1
    rcases hl with hl | rfl
    · have hP₂ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
        fun hf hg => DP.comp₂ hP hf hg
      -- the least levels that contain witnesses are bounded
      obtain ⟨β, hβ, h1⟩ := exists_bound_of_sizeLt_cof hl' (a := Vs κ)
        (F := fun a => lst fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧ P a x)
        (by rw [hl.cof_eq]; exact ⟨κ, hκl, hκ.2.2⟩) (fun a _ => by
          by_cases h2 : ∃ x, x ∈ Vs l ∧ P a x
          · obtain ⟨x, hx, h2⟩ := h2
            have h3 := (isOrd_rk x).succ
            exact (isOrd_lst _).mem_of_subset_of_mem hl'.1
              (lst_subset h3 ⟨x, mem_Vs_succ_rk x, hx, h2⟩) (hl'.2.2 _ (rk_mem_lim hl' hx))
          · rw [show (lst fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧ P a x) = ∅ from
              (lst_eq_iff.2 (.inr ⟨fun β hβ => h2 ?_, rfl⟩)).symm]
            · exact empty_mem_lim hl'
            · obtain ⟨-, ⟨x, -, hx⟩, -⟩ := hβ; exact ⟨x, hx⟩)
      obtain ⟨B, hB, h2⟩ := hX.exists_mem (P := fun B => ∀ a, a ∈ Vs κ →
        (∃ x, x ∈ Vs l ∧ P a x) → ∃ x, x ∈ B ∧ P a x) (DefP.ball hl' hX
          (P := fun B a => (∃ x, x ∈ Vs l ∧ P a x) → ∃ x, x ∈ B ∧ P a x) (by prove_in)
            (.imp hl' hX (DefP.ex hl' hX (P := fun p x => P (psnd p) x)
              (hP'.rel₂ hl' hX (by prove_in) (by prove_in))) (DefP.bex hl' hX
                (P := fun p x => P (psnd p) x) (by prove_in)
                  (hP'.rel₂ hl' hX (by prove_in) (by prove_in))))) ⟨Vs β, Vs_mem_Vs hl' hβ,
          fun a ha hx => by
            obtain ⟨x, hx, h2⟩ := hx
            obtain ⟨h3, ⟨y, hy, -, h4⟩, -⟩ := lst_spec (P := fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧
              P a x) (isOrd_rk x).succ ⟨x, mem_Vs_succ_rk x, hx, h2⟩
            exact ⟨y, Vs_mono h3 (hl'.1.mem hβ) ((hl'.1.mem hβ).1 _ (h1 a ha)) y hy, h4⟩⟩
      exact ⟨B, hB, h2 a ha hx⟩
    · obtain ⟨x, hx, h1⟩ := hx
      obtain ⟨γ, hγ, h2, h3⟩ := hX.exists_ord_lst hκ.1.1 hκX (rk_mem_lim hl' hx)
      exact ⟨Vs γ, hX.app_mem_of_defF hl' (.Vs hl' hX (.id hl' hX)) hγ, x, (mem_Vs h2).2 h3, h1⟩
  have htr : valuesAt κ X W ∩ Vs κ = W ∩ Vs κ := by
    refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
      obtain ⟨f, hf, h1, a, ha, haκ, rfl⟩ := mem_valuesAt.1 hy
      -- the function `f`, with the values outside `V_κ` replaced by the empty set
      have h0 : ∅ ∈ Vs κ := ord_mem_Vs hκL (empty_mem_lim hκL)
      obtain ⟨f', hf', h2, h3⟩ := hX.exists_mem (P := fun f' => IsFunc f' (Vs κ) (Vs κ) ∧
        ∀ a, a ∈ Vs κ → app f a ∈ Vs κ → app f' a = app f a) (by prove_in) (by
          obtain ⟨f', h2, h3⟩ := exists_fn (R := fun a y => y ∈ Vs κ ∧
            (app f a ∈ Vs κ → y = app f a)) (Vs κ) fun a _ => by
              by_cases h : app f a ∈ Vs κ
              · exact ⟨_, h, fun _ => rfl⟩
              · exact ⟨∅, h0, fun h' => (h h').elim⟩
          have h4 := h2.isFunc fun a ha => (h3 a ha).1
          exact ⟨f', isTrans_mem_Vs hl' h4.1 (prod_mem_Vs hl' (hX.1 _ hVX) (hX.1 _ hVX)), h4,
            fun a ha => (h3 a ha).2⟩)
      have h4 : f' ∈ W := hW2 _ (mem_inter.2 ⟨hf', by
        rw [Vs_succ hκ.1.1, mem_power]
        intro p hp
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h2.1 p hp)
        exact opair_mem_Vs hκL ha hb⟩)
      have hT := isTrans_Vs hκ.1.1.succ
      obtain ⟨z, hz, p, -, hp, h5⟩ := hW1.exists_tup (n := 2) (A := fun _ => True)
        (Q := fun v z => ∃ p, p ∈ Vs (succ κ) ∧ (p = opair (v 0) z ∧ p ∈ v 1))
        (TupOn.ex (Q := fun w p => p = opair (w 0) (w 2) ∧ p ∈ w 1)
          (.and (.opair hT (3 : Fin 4) 0 2) (.mem 3 1))) (v := ![a, f'])
          (fun i => by fin_cases i <;> assumption) (fun _ => trivial)
          ⟨app f' a, hsub _ (h2.app_mem haκ), opair a (app f' a),
            hT _ (hW1.1 f' h4) _ (h2.opair_app_mem haκ), rfl, h2.opair_app_mem haκ⟩
      subst hp
      have h6 : z = app f a := by
        rw [← h3 a haκ hyκ]; exact (h2.opair_mem_iff haκ).1 h5
      exact mem_inter.2 ⟨h6 ▸ hz, hyκ⟩
    · obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
      obtain ⟨f, hf, h1, h2⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
        app f a = a) (by prove_in) ⟨lam (Vs κ) fun a => a, lam_mem_Vs hl' (hX.1 _ hVX)
          (hX.1 _ hVX) (by prove_def) fun a h => h, isFn_lam _, fun a ha => app_lam ha⟩
      exact mem_inter.2 ⟨mem_valuesAt.2 ⟨f, hf, h1, y, hy, hyκ, (h2 y hyκ).symm⟩, hyκ⟩
  have hdκ := (mem_tow.1 (hD d hd)).1
  have hXκ : X ∩ Vs (succ κ) ∩ Vs κ = X ∩ Vs κ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  rw [hXκ, ← htr] at hW3
  rw [hXκ, ← htr] at hW4
  refine ⟨hY, hXY, ⟨hW3, hW4⟩, d, hd, ?_, ?_⟩
  · have := mem_inter.2 ⟨hdW, hdκ⟩
    rw [← htr] at this
    exact (mem_inter.1 this).1
  · have h1 : ∀ Z, Z ∩ sUnion d = Z ∩ Vs κ ∩ sUnion d := fun Z => ext fun z => by
      simp only [mem_inter]
      refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      obtain ⟨u, hu, hz⟩ := mem_sUnion.1 h.2
      have hT := isTrans_Vs hκ.1.1
      exact hT _ (hT _ hdκ u hu) z hz
    rwa [h1, htr, ← h1]

/-- The operation `sp` on `V_l` is defined in `V_l` by the same condition as in the universe, for a
limit ordinal `l > ω`. -/
@[defnIn] protected theorem _root_.SetModel.DefF.sp {V : Type u} [L.Structure V] [IsZF V]
    {X l : V} (hl : IsLim l) (hX : IsElemSub X (Vs l)) {F G : V → V} (hω : (omega : V) ∈ l)
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) : DefF (Vs l) X fun z => sp (F z) (G z) := by
  refine .of_mem hl hX (fun z hz => isTrans_mem_Vs hl
    (fun _ h => mem_power.2 (mem_sp.1 h).1.1) (power_mem_Vs hl (Vs_mem_Vs' hl
      (isTrans_mem_Vs hl (fun _ h => h) ((DefF.succ hl hX hF).1 z hz))))) ?_
  refine (by prove_in : DefP (Vs l) X fun p => psnd p ∈ Pk (F (pfst p)) (Vs (succ (F (pfst p)))) ∧
    IsElemSub (psnd p) (Vs (succ (F (pfst p)))) ∧ G (pfst p) ∈ psnd p ∧
      ∃ Y, Y ∈ power (Vs (succ (F (pfst p)))) ∧ (IsElemSub Y (Vs (succ (F (pfst p)))) ∧
        psnd p ⊆ Y ∧ EndExtends (Y ∩ Vs (F (pfst p))) (psnd p ∩ Vs (F (pfst p))) ∧
          ∃ d, d ∈ G (pfst p) ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d)).congr fun p _ => ?_
  rw [mem_sp, mem_Pk]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun Y => ⟨fun h => ⟨mem_power.2 h.1.1, h⟩, fun h => h.2⟩

/-- A set `X ≺ V_l` of size less than `κ` with `κ, D ∈ X`, for a limit ordinal `l > κ`, has its
trace on `V_{κ+1}` in `sp(D)` if `D` is semi-proper. -/
theorem IsSemiProper.inter_mem_sp (hs : IsSemiProper κ D) (hκ : IsBethFixed κ) {l X : V}
    (hl : IsLim l) (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X) (hDX : D ∈ X) (hXκ : SizeLt X κ) :
    X ∩ Vs (succ κ) ∈ sp κ D := by
  have hκl : κ ∈ l := by
    have := (mem_Vs hl.1).1 (hX.1 κ hκX)
    rwa [rk_ord hκ.1.1] at this
  have hω : omega ∈ l := hl.1.1 _ hκl _ hκ.2.1
  have hVX : Vs (succ κ) ∈ X := by
    have h : DefF (Vs l) X fun z => Vs (succ z) := by prove_in
    exact hX.app_mem_of_defF hl h hκX
  obtain ⟨c, ⟨f, hf, hc⟩, hcD⟩ := hs
  have hFX : FinSeq (Vs (succ κ)) ∈ X :=
    hX.app_mem_of_defF hl (.FinSeq hl hX hω (.id hl hX)) hVX
  obtain ⟨f', hf', h1, h2⟩ := hX.exists_mem (P := fun f => IsFunc f (FinSeq (Vs (succ κ)))
    (Vs (succ κ)) ∧ ∀ A, A ∈ Pk κ (Vs (succ κ)) → ClosedSeq f A → A ∈ sp κ D) (by prove_in)
      ⟨f, isTrans_mem_Vs hl hf.1 (prod_mem_Vs hl (hX.1 _ hFX) (hX.1 _ hVX)), hf, fun A hA h =>
        hcD A ((hc A).2 ⟨hA, h⟩)⟩
  obtain ⟨γ, hγ, hXγ⟩ := hXκ
  refine h2 _ (mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2, γ, hγ, (leC_of_subset fun z hz =>
    (mem_inter.1 hz).1).trans hXγ⟩) fun s hs => mem_inter.2 ⟨?_, h1.app_mem
      (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩
  have h3 := hX.finSeq_mem hl hω (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
  have h : DefF (Vs l) X fun z => app f' z := by prove_in
  exact hX.app_mem_of_defF hl h h3

/-- **Lemma 3.5**, from left to right, also for the least limit ordinal above `κ`. -/
theorem IsSemiProper.extendsIn (hs : IsSemiProper κ D) (hκ : IsBethFixed κ)
    (hD : D ⊆ tow none κ) {l : V} (hl : IsReg l ∨ l = lst fun l => IsLim l ∧ κ ∈ l)
    (hκl : κ ∈ l) : ExtendsIn κ D l := fun X hX hXκ hκX hDX => by
  have hl' : IsLim l := by
    rcases hl with hl | rfl
    · exact hl.1
    · exact (lst_isLim hκ.1.1).1
  obtain ⟨-, -, -, W, hW⟩ := mem_sp.1 (hs.inter_mem_sp hκ hl' hX hκX hDX hXκ)
  exact ⟨_, lemma3_5_values hκ hD hl hκl hX hκX hW⟩

/-- **Lemma 3.5**, from right to left, for one limit ordinal `l > κ`. There is a function on the
finite sequences of elements of `V_{κ+1}` all of whose closed sets are traces of elementary
submodels of `V_l` that contain `κ` and `D`. -/
theorem ExtendsIn.isSemiProper {l : V} (h : ExtendsIn κ D l) (hκ : IsBethFixed κ)
    (hD : D ⊆ tow none κ) (hl : IsLim l) (hκl : κ ∈ l) : IsSemiProper κ D := by
  have hω : omega ∈ l := hl.1.1 _ hκl _ hκ.2.1
  have hκL := hκ.isLim
  have hκV : κ ∈ Vs l := ord_mem_Vs hl hκl
  have hV1 : Vs (succ κ) ∈ Vs l := Vs_mem_Vs hl (hl.2.2 _ hκl)
  have hV : Vs (succ κ) ⊆ Vs l := isTrans_Vs hl.1 _ hV1
  have hDV : D ∈ Vs (succ κ) := by
    rw [Vs_succ hκ.1.1, mem_power]; exact fun d hd => (mem_tow.1 (hD d hd)).1
  have h0 : Vs (succ κ) ≠ ∅ := nonempty_iff.2 ⟨D, hDV⟩
  obtain ⟨f₁, hf₁, h1⟩ := remark1_2_mem (M := Vs l) (nonempty_iff.2 ⟨κ, hκV⟩)
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_const hκV
  obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_const (hV D hDV)
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf₂ hf₃
  obtain ⟨f, hf, h5⟩ := exists_closedSeq_and hf₁ hf₄
  obtain ⟨g, hg, h6⟩ := exists_closedSeq_lift h0 hV hf
  refine ⟨_, isClubIn_clubOf hg, fun A hA => ?_⟩
  obtain ⟨hA, hAg⟩ := mem_clubOf.1 hA
  obtain ⟨hAV, γ, hγ, hAγ⟩ := mem_Pk.1 hA
  obtain ⟨B, hBV, hBf, hAB, hBA, hBs⟩ := h6 A hAV hAg
  obtain ⟨h7, h8⟩ := h5 B hBV hBf
  obtain ⟨h9, h10⟩ := h4 B hBV h8
  have hB := h1 B hBV h7
  have hκB := h2 B h9
  have hDB := h3 B h10
  have hBκ : SizeLt B κ := by
    have hγO := hκ.1.1.mem hγ
    rcases hγO.mem_or_subset isOrd_omega with h | h
    · exact ⟨omega, hκ.2.1, hBs _ isOrd_omega (Subset.refl _)
        (hAγ.trans (leC_of_subset (isOrd_omega.1 _ h)))⟩
    · exact ⟨γ, hγ, hBs γ hγO h hAγ⟩
  obtain ⟨Y, hY, hBY, hYκ, d, hd, hdY, hd'⟩ := h B hB hBκ hκB hDB
  have hVB : ∀ {Z : V}, IsElemSub Z (Vs l) → κ ∈ Z → IsElemSub (Z ∩ Vs (succ κ)) (Vs (succ κ)) :=
    fun {Z} hZ hκZ => by
      have h : DefF (Vs l) Z fun z => Vs (succ z) := by prove_in
      exact hZ.inter hl hω (hZ.app_mem_of_defF hl h hκZ) h0
  have h11 := hVB hB hκB
  rw [hBA] at h11
  have hsub : Vs κ ⊆ Vs (succ κ) := Vs_mono hκ.1.1 hκ.1.1.succ fun z hz => mem_succ.2 (.inl hz)
  have h12 : ∀ Z, Z ∩ Vs (succ κ) ∩ Vs κ = Z ∩ Vs κ := fun Z => ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  have hdκ := (mem_tow.1 (hD d hd)).1
  refine mem_sp.2 ⟨⟨hAV, γ, hγ, hAγ⟩, h11, ?_, Y ∩ Vs (succ κ), hVB hY (hBY κ hκB), ?_, ?_,
    d, hd, mem_inter.2 ⟨hdY, hsub d hdκ⟩, ?_⟩
  · rw [← hBA]; exact mem_inter.2 ⟨hDB, hDV⟩
  · exact fun z hz => mem_inter.2 ⟨hBY z (hAB z hz), hAV z hz⟩
  · rw [h12, ← hBA, h12]; exact hYκ
  · rwa [show Y ∩ Vs (succ κ) ∩ sUnion d = Y ∩ sUnion d from ext fun z => by
      simp only [mem_inter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z ?_⟩, h.2⟩⟩
      obtain ⟨u, hu, hz⟩ := mem_sUnion.1 h.2
      have hT := isTrans_Vs hκ.1.1
      exact hT _ (hT _ hdκ u hu) z hz]

/-- **Lemma 3.5** (`lem:3.5`). Let `κ` be a `ℶ`-fixed point and `D ⊆ ℙ_{<κ}`. Then `D` is
semi-proper if and only if, for every regular cardinal `λ > κ`, each `X ≺ V_λ` with `κ, D ∈ X` and
`|X| < κ` has an extension `Y ≺ V_λ` such that `Y ∩ V_κ` end-extends `X ∩ V_κ` and `Y ∩ ⋃ d ∈ d` for
some `d ∈ Y ∩ D`. -/
theorem lemma3_5 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ∀ l, IsReg l → κ ∈ l → ExtendsIn κ D l := by
  refine ⟨fun h l hl hκl => h.extendsIn hκ hD (.inl hl) hκl, fun h => ?_⟩
  have h1 : omega ≼ᶜ κ := leC_of_subset (hκ.1.1.1 _ hκ.2.1)
  have h2 := mem_csucc_self hκ.1.1
  exact (h _ (isReg_csucc h1) h2).isSemiProper hκ hD (isLim_csucc h1) h2

/-- **Exercise 3.6** (`ex:3.6`). Lemma 3.5 also holds for `λ = κ + ω`, the least limit ordinal above
`κ`. -/
theorem exercise3_6 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ExtendsIn κ D (lst fun l => IsLim l ∧ κ ∈ l) :=
  have ⟨h1, h2⟩ := lst_isLim hκ.1.1
  ⟨fun h => h.extendsIn hκ hD (.inr rfl) h2, fun h => h.isSemiProper hκ hD h1 h2⟩

/-- The set `D` of Exercise 3.7: the conditions `a` such that `X ∩ C` is cofinal in `X ∩ Ord` for
every `X ∈ a`. -/
noncomputable def cofSet (o : Option V) (α C : V) : V :=
  sep (tow o α) fun a => ∀ X, X ∈ a → ∀ β, β ∈ X → IsOrd β → ∃ γ, γ ∈ X ∧ γ ∈ C ∧ β ⊆ γ

/-- **Exercise 3.7** (`ex:3.7-predense`). Let `C` be a club in the limit ordinal `α`. The set of the
conditions `a` of `ℙ_{<α}`, or of `ℚ^κ_{<α}`, such that `X ∩ C` is cofinal in `X ∩ Ord` for every
`X ∈ a`, is predense. For `γ ∈ C` with `⋃ a ⊆ V_γ`, the set of the `X ⊆ V_{γ+1}` with `X ∩ ⋃ a ∈ a`
and `γ ∈ X` is a condition of this kind below `a`, because `γ` is the largest ordinal of `X`. The
paper assumes that `α` has uncountable cofinality, which is not needed. -/
theorem exercise3_7_predense (h : Suits o α) {C : V} (hC : IsClubOrd C α) :
    Predense (tow o α) (cofSet o α C) := by
  refine ⟨fun a ha => ((mem_sep).1 ha).1, fun a ha => ?_⟩
  obtain ⟨β, hβ, hU⟩ := mem_Vs'.1 (sUnion_mem_Vs h.lim (mem_tow.1 ha).1)
  obtain ⟨γ, hγC, hβγ⟩ := hC.2.1 β hβ
  have hγ := hC.1 γ hγC
  have hγO := h.lim.1.mem hγ
  have hγV : γ ∈ Vs (succ γ) :=
    (mem_Vs hγO.succ).2 (by rw [rk_ord hγO]; exact mem_succ.2 (.inr rfl))
  have hUY : sUnion a ⊆ Vs (succ γ) :=
    Subset.trans (Subset.trans hU (Vs_mono (h.lim.1.mem hβ) hγO hβγ)) (Vs_subset_succ hγO)
  obtain ⟨h1, h2, h3⟩ := h.lift_mem ha hUY (Vs_mem_Vs h.lim (h.lim.2.2 γ hγ))
  have hs := (mem_tow.1 h1).2.1
  obtain ⟨g, hg, h4⟩ := exists_closedSeq_mem hγV
  rw [← h2] at hg
  obtain ⟨h5, h6⟩ := hs.club hg
  have h7 : ∀ X, X ∈ sep (sep (subs o (Vs (succ γ))) fun X => X ∩ sUnion a ∈ a) (ClosedSeq g) →
      X ∈ (sep (subs o (Vs (succ γ))) fun X => X ∩ sUnion a ∈ a) ∧ ClosedSeq g X :=
    fun X hX => (mem_sep).1 hX
  have h8 := mem_tow_of_subset h.lim h1 (fun X hX => (h7 X hX).1) h5 h6
  refine ⟨_, ?_, _, h8, ?_, h8 |> fun _ => ⟨Subset.refl _, fun X hX => ?_⟩⟩
  · refine (mem_sep).2 ⟨h8, fun X hX β hβX hβO => ⟨γ, h4 X (h7 X hX).2, hγC, ?_⟩⟩
    have h9 := (h7 X hX).1
    rw [mem_sep] at h9
    have h10 := mem_power.1 (subs_subset o _ X h9.1) β hβX
    rw [mem_Vs hγO.succ, rk_ord hβO] at h10
    rcases mem_succ.1 h10 with h10 | rfl
    · exact hγO.1 β h10
    · exact Subset.refl _
  · refine ⟨by rw [h6]; exact h3.1, fun X hX => h3.2 X (h7 X hX).1⟩
  · rwa [inter_eq_left_of (subset_sUnion hX)]

/-- The condition `{{x}}` is captured by every set that contains it and `x`. So a set `D ⊆ ℙ_{<κ}`
that contains it is semi-proper. -/
theorem isSemiProper_of_singleton (hκ : IsBethFixed κ) {x : V} (hD : D ⊆ tow none κ)
    (hx : upair (upair x x) (upair x x) ∈ D) : IsSemiProper κ D := by
  have hκL := hκ.isLim
  have hsub := Vs_subset_succ hκL.1
  have hpκ := (mem_tow.1 (hD _ hx)).1
  have hxκ : x ∈ Vs κ := by
    have hT := isTrans_Vs hκL.1
    exact hT _ (hT _ hpκ (upair x x) (by simp)) x (by simp)
  have hDκ := mem_Vs_succ_of_subset hκL.1 fun d hd => (mem_tow.1 (hD d hd)).1
  obtain ⟨f₁, hf₁, h1⟩ := remark1_2_mem (M := Vs (succ κ)) (nonempty_iff.2 ⟨D, hDκ⟩)
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_mem hDκ
  obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_mem (hsub _ hpκ)
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_mem (hsub _ hxκ)
  obtain ⟨g₁, hg₁, h5⟩ := exists_closedSeq_and hf₁ hf₂
  obtain ⟨g₂, hg₂, h6⟩ := exists_closedSeq_and hf₃ hf₄
  obtain ⟨g, hg, h7⟩ := exists_closedSeq_and hg₁ hg₂
  refine ⟨_, isClubIn_clubOf hg, fun X hX => ?_⟩
  obtain ⟨hX, hXg⟩ := mem_clubOf.1 hX
  have hXV := (mem_Pk.1 hX).1
  obtain ⟨h8, h9⟩ := h7 X hXV hXg
  obtain ⟨h10, h11⟩ := h5 X hXV h8
  obtain ⟨h12, h13⟩ := h6 X hXV h9
  have hE := h1 X hXV h10
  refine mem_sp.2 ⟨mem_Pk.1 hX, hE, h2 X h11, X, hE, Subset.refl _, ⟨Subset.refl _,
    (inter_eq_left_of (subset_Vs_rk _)).symm⟩, _, hx, h3 X h12, ?_⟩
  have h14 := h4 X h13
  rw [mem_upair, or_self]
  refine ext fun z => ?_
  simp only [mem_inter, mem_sUnion, mem_upair, or_self, exists_eq_left]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ h14, h⟩⟩

/-- **Exercise 3.7** (`ex:3.7-false`). The second claim of the exercise, that `κ ∈ C` whenever
`D ∩ ℙ_{<κ}` is semi-proper, is false for the set `D` of the paper: `D ∩ ℙ_{<κ}` is semi-proper for
every `ℶ`-fixed point `κ < α` and every set `C`. It contains the condition `{{x}}`, where `x = {1}`
is not an ordinal, and every set that contains `x` and `{{x}}` captures this condition.

The claim also fails without such conditions. Let `γ` be a limit point of a club `C`, and let
`κ > γ` be a `ℶ`-fixed point that is not in `C`. The set of the `X ⊆ V_γ` that contain with each
ordinal the next element of `C` belongs to `D ∩ ℙ_{<κ}`, and it contains a club, so that almost all
sets capture it. -/
theorem exercise3_7_false (hα : IsLim α) (C : V) (hκ : IsBethFixed κ) (hκα : κ ∈ α) :
    IsSemiProper κ (cofSet none α C ∩ Vs κ) := by
  have hκL := hκ.isLim
  have h0 : (∅ : V) ∈ Vs κ := ord_mem_Vs hκL (empty_mem_lim hκL)
  have h1 : (succ ∅ : V) ∈ Vs κ := ord_mem_Vs hκL (hκL.2.2 _ (empty_mem_lim hκL))
  let x : V := upair (succ ∅) (succ ∅)
  have hx : x ∈ Vs κ := upair_mem_Vs hκL h1 h1
  have h2 := upair_mem_Vs hκL hx hx
  have h3 := upair_mem_Vs hκL h2 h2
  have hU : sUnion (upair (upair x x) (upair x x)) = upair x x := ext fun z => by
    simp only [mem_sUnion, mem_upair, or_self, exists_eq_left]
  have hS : Stat (upair (upair x x) (upair x x)) := by
    rw [stat_iff, hU]
    exact ⟨nonempty_iff.2 ⟨x, by simp⟩, fun f hf => ⟨upair x x, by simp, closedSeq_self hf⟩⟩
  have hsub : Vs κ ⊆ Vs α := isTrans_Vs hα.1 _ (Vs_mem_Vs hα hκα)
  refine isSemiProper_of_singleton (x := x) hκ (fun d hd => ?_) (mem_inter.2 ⟨?_, h3⟩)
  · obtain ⟨h4, h5⟩ := mem_inter.1 hd
    exact mem_tow_none.2 ⟨h5, (mem_tow_none.1 ((mem_sep).1 h4).1).2⟩
  · refine (mem_sep).2 ⟨mem_tow_none.2 ⟨hsub _ h3, hS⟩, fun X hX β hβ hβO => ?_⟩
    rw [mem_upair, or_self] at hX
    rw [hX, mem_upair, or_self] at hβ
    -- `{1}` is not an ordinal
    have h6 : (∅ : V) ∈ x := hβ ▸ hβO.1 (succ ∅) (by rw [hβ]; simp [x]) ∅ (by simp)
    simp only [x, mem_upair, or_self] at h6
    have h7 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
    rw [← h6] at h7
    exact (notMem_empty ∅ h7).elim

/-- For a club `C` and an antichain `A`, the conditions `d` that are lifts of conditions below an
element of `A` to a level `V_γ`, `γ ∈ C`, and the conditions that are incompatible with each element
of `A`. -/
noncomputable def tagSet (o : Option V) (α C A : V) : V :=
  sep (tow o α) fun d => (∃ a, a ∈ A ∧ ∃ γ, γ ∈ C ∧ sUnion d = Vs γ ∧ Pr d a) ∨
    ∀ a, a ∈ A → ¬ ∃ c, c ∈ tow o α ∧ Pr c d ∧ Pr c a

theorem pr_trans {a b c : V} (h1 : Pr a b) (h2 : Pr b c) : Pr a c :=
  definition1_5_order.2.1 a b c h1 h2

/-- The set `tagSet` is predense. -/
theorem predense_tagSet (h : Suits o α) {C A : V} (hC : IsClubOrd C α) :
    Predense (tow o α) (tagSet o α C A) := by
  refine ⟨fun a ha => ((mem_sep).1 ha).1, fun e he => ?_⟩
  by_cases h1 : ∃ a, a ∈ A ∧ ∃ c, c ∈ tow o α ∧ Pr c e ∧ Pr c a
  · obtain ⟨a, ha, c, hc, h2, h3⟩ := h1
    obtain ⟨β, hβ, hU⟩ := mem_Vs'.1 (sUnion_mem_Vs h.lim (mem_tow.1 hc).1)
    obtain ⟨γ, hγC, hβγ⟩ := hC.2.1 β hβ
    have hγ := hC.1 γ hγC
    obtain ⟨h4, h5, h6⟩ := h.lift_mem hc (Subset.trans hU (Vs_mono (h.lim.1.mem hβ)
      (h.lim.1.mem hγ) hβγ)) (Vs_mem_Vs h.lim hγ)
    exact ⟨_, (mem_sep).2 ⟨h4, .inl ⟨a, ha, γ, hγC, h5, pr_trans h6 h3⟩⟩, _, h4, pr_trans h6 h2,
      definition1_5_order.1 _⟩
  · push Not at h1
    exact ⟨e, (mem_sep).2 ⟨he, .inr fun a ha ⟨c, hc, h2, h3⟩ => h1 a ha c hc h2 h3⟩, e, he,
      definition1_5_order.1 _, definition1_5_order.1 _⟩

/-- Let the antichain `A` contain elements of `V_κ` with arbitrarily large unions, for a limit
ordinal `κ < α`. If each element of `A` in `V_κ` is compatible with an element of the part of
`tagSet` in `V_κ`, in the tower of height `κ`, then `κ ∈ C`. -/
theorem mem_club_of_tagSet (h : Suits o α) {C A : V} (hC : IsClubOrd C α)
    (hA : IsAnti (tow o α) A) (hκ : IsLim κ) (hκα : κ ∈ α)
    (h1 : ∀ ξ, ξ ∈ κ → ∃ a, a ∈ A ∧ a ∈ Vs κ ∧ ¬ sUnion a ⊆ Vs ξ)
    (hp : ∀ a, a ∈ A → a ∈ tow o κ → ∃ b, b ∈ tagSet o α C A ∩ Vs κ ∧
      ∃ d, d ∈ tow o κ ∧ Pr d a ∧ Pr d b) : κ ∈ C := by
  by_contra hκC
  obtain ⟨ξ, hξ, h2⟩ : ∃ ξ, ξ ∈ κ ∧ ∀ γ, γ ∈ C → γ ∈ κ → γ ⊆ ξ := by
    by_contra hcon
    push Not at hcon
    refine hκC (hC.2.2 κ hκα hκ fun ξ hξ => ?_)
    obtain ⟨γ, hγ, hγκ, h2⟩ := hcon ξ hξ
    exact ⟨γ, hγ, hγκ, ((hκ.1.mem hξ).mem_or_subset (hκ.1.mem hγκ)).elim
      ((hκ.1.mem hγκ).1 ξ) fun h => (h2 h).elim⟩
  obtain ⟨a, ha, haκ, h4⟩ := h1 ξ hξ
  have hsub : ∀ {d}, d ∈ tow o κ → d ∈ tow o α := fun hd =>
    mem_tow.2 ⟨isTrans_Vs h.lim.1 _ (Vs_mem_Vs h.lim hκα) _ (mem_tow.1 hd).1, (mem_tow.1 hd).2⟩
  obtain ⟨b, hb, d, hd, h5, h6⟩ := hp a ha (mem_tow.2 ⟨haκ, (mem_tow.1 (hA.1 a ha)).2⟩)
  obtain ⟨hb, hbκ⟩ := mem_inter.1 hb
  rcases ((mem_sep).1 hb).2 with ⟨a', ha', γ, hγ, h7, h8⟩ | h7
  · have h9 : a = a' := by
      by_contra hne
      exact hA.2 a ha a' ha' hne ⟨d, hsub hd, h5, pr_trans h6 h8⟩
    subst h9
    have hγO := h.lim.1.mem (hC.1 γ hγ)
    have hγκ : γ ∈ κ := by
      have h10 : Vs γ ∈ Vs κ := h7 ▸ sUnion_mem_Vs hκ hbκ
      refine hγO.mem_of_subset_of_mem hκ.1 (fun z hz => ?_) ((mem_Vs hκ.1).1 h10)
      have h11 := hγO.mem hz
      have h12 := rk_mem (show z ∈ Vs γ from (mem_Vs hγO).2 (by rwa [rk_ord h11]))
      rwa [rk_ord h11] at h12
    exact h4 (Subset.trans (h7 ▸ h8.1) (Vs_mono hγO (hκ.1.mem hξ) (h2 γ hγ hγκ)))
  · exact h7 a ha ⟨d, hsub hd, h6, h5⟩

/-- Two different regular uncountable cardinals are incompatible conditions. -/
theorem eq_of_pr_reg {l m c : V} (hl : IsCard l) (hω : omega ⊆ l) (hm : IsCard m)
    (hωm : omega ⊆ m) (hc : Stat c) (h1 : Pr c l) (h2 : Pr c m) : l = m := by
  have key : ∀ {l m}, IsCard l → omega ⊆ l → IsCard m → omega ⊆ m → Pr c l → Pr c m → l ∉ m := by
    intro l m hl hω hm hωm h1 h2 hlm
    have hUl := sUnion_eq_of_isLim (hl.isLim hω)
    have hUm := sUnion_eq_of_isLim (hm.isLim hωm)
    rw [Pr, hUl] at h1
    rw [Pr, hUm] at h2
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_mem (h2.1 l hlm)
    obtain ⟨Z, hZ, h4⟩ := (stat_iff.1 hc).2 g hg
    have h5 := h2.2 Z hZ
    have h6 := (hm.1.mem h5).1 l (mem_inter.2 ⟨h3 Z h4, hlm⟩)
    have h7 := h1.2 Z hZ
    rw [show Z ∩ l = l from ext fun z => by
      rw [mem_inter]
      exact ⟨fun h => h.2, fun hz => ⟨(mem_inter.1 (h6 z hz)).1, hz⟩⟩] at h7
    exact mem_irrefl _ h7
  rcases hl.1.trichotomy hm.1 with h | h | h
  · exact (key hl hω hm hωm h1 h2 h).elim
  · exact h
  · exact (key hm hωm hl hω h2 h1 h).elim

/-- Below a `ℶ`-fixed point there are arbitrarily large successor cardinals. -/
theorem IsBethFixed.csucc_mem (hκ : IsBethFixed κ) {x : V} (hx : x ∈ Vs κ) : csucc x ∈ κ := by
  have hκL := hκ.isLim
  rcases (isOrd_csucc x).mem_or_subset hκL.1 with h | h
  · exact h
  · obtain ⟨μ, hμ, h1⟩ := hκ.sizeLt_of_mem (power_mem_Vs hκL hx)
    exact (hκ.1.2 μ hμ ((leC_of_subset h).trans
      ((csucc_leC_iff.2 (not_power_leC x)).trans h1))).elim

/-- **Corrected form of Exercise 3.7** (`ex:3.7`). For a club `C` in the limit ordinal `α`, some
predense `D ⊆ ℙ_{<α}` has the property that `κ ∈ C` for every `ℶ`-fixed point `κ < α` such that
`D ∩ ℙ_{<κ}` is semi-proper. The paper assumes that `α` has uncountable cofinality, which is not
needed.

The set `D` is the set `tagSet` for the antichain of the regular uncountable cardinals below `α`. If
`κ ∉ C`, then `C ∩ κ` is bounded in `κ`, and a regular cardinal `λ < κ` above the bound is
incompatible with each element of `D ∩ V_κ`. So `D ∩ V_κ` is not predense in `ℙ_{<κ}`, and by
Exercise 3.3 it is not semi-proper. -/
theorem exercise3_7 (h : Suits none α) {C : V} (hC : IsClubOrd C α) :
    ∃ D, Predense (tow none α) D ∧
      ∀ κ, IsBethFixed κ → κ ∈ α → IsSemiProper κ (D ∩ Vs κ) → κ ∈ C := by
  let A : V := sep α fun l => IsReg l ∧ omega ∈ l
  have hA : ∀ l, l ∈ A ↔ l ∈ α ∧ IsReg l ∧ omega ∈ l := fun l => by
    simp only [A]; rw [mem_sep]
  have hU : ∀ l, l ∈ A → sUnion l = l := fun l hl => sUnion_eq_of_isLim ((hA l).1 hl).2.1.1
  have hω : ∀ l, l ∈ A → omega ⊆ l := fun l hl =>
    ((hA l).1 hl).2.1.1.1.1 _ ((hA l).1 hl).2.2
  have hAnti : IsAnti (tow none α) A := by
    refine ⟨fun l hl => ?_, fun l hl m hm hne ⟨c, hc, h1, h2⟩ => hne ?_⟩
    · obtain ⟨h1, h2, h3⟩ := (hA l).1 hl
      exact mem_tow_none.2 ⟨ord_mem_Vs h.lim h1, (exercise1_14_stat_iff h2.isCard (hω l hl)).2
        ⟨h2, h3⟩⟩
    · exact eq_of_pr_reg ((hA l).1 hl).2.1.isCard (hω l hl) ((hA m).1 hm).2.1.isCard (hω m hm)
        (mem_tow.1 hc).2.1 h1 h2
  refine ⟨_, predense_tagSet h hC (A := A), fun κ hκ hκα hs => ?_⟩
  have hκL := hκ.isLim
  have hD : tagSet none α C A ∩ Vs κ ⊆ tow none κ := fun d hd => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    exact mem_tow_none.2 ⟨h2, (mem_tow_none.1 ((mem_sep).1 h1).1).2⟩
  have hp := exercise3_3 hκ hD hs
  refine mem_club_of_tagSet h hC hAnti hκL hκα (fun ξ hξ => ?_) fun a _ ha => hp.2 a ha
  -- the successor cardinal of `ω ∪ ξ`
  have hξO := hκL.1.mem hξ
  have hx : (omega : V) ∪ ξ ∈ Vs κ :=
    union_mem_Vs hκL (ord_mem_Vs hκL hκ.2.1) (ord_mem_Vs hκL hξ)
  have h1 : omega ≼ᶜ (omega : V) ∪ ξ := leC_of_subset fun z hz => mem_union.2 (.inl hz)
  have h2 : ξ ≼ᶜ (omega : V) ∪ ξ := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  have h3 := hκ.csucc_mem hx
  have h4 : csucc ((omega : V) ∪ ξ) ∈ A := (hA _).2 ⟨h.lim.1.trans h3 hκα, isReg_csucc h1,
    mem_csucc.2 ⟨isOrd_omega, h1⟩⟩
  refine ⟨_, h4, ord_mem_Vs hκL h3, fun h5 => ?_⟩
  rw [hU _ h4] at h5
  have h6 := h5 ξ (mem_csucc.2 ⟨hξO, h2⟩)
  rw [mem_Vs hξO, rk_ord hξO] at h6
  exact mem_irrefl _ h6

/-- **Corrected form of Exercise 3.7** (`ex:3.7-size`) for the size-`l` tower. For a club `C` in the
limit ordinal `α`, some predense `D` has the property that `κ ∈ C` for every `ℶ`-fixed point `κ`
with `l < κ < α` such that the part of `D` in `V_κ` is semi-proper. It is enough that almost all
`X ∈ [V_{κ+1}]^l` with `|X ∩ l| = l` belong to `sp(D ∩ V_κ)`.

The set `D` is the set `tagSet` for the antichain of `exists_isAnti_size`, which has an element with
the union `m + 1` for each regular `m` with `l < m < α`. For `l = ω` the elements of this antichain
are stationary by the theorem of Foreman and Magidor on mutual stationarity. -/
theorem exercise3_7_size {l : V} (h : Suits (some l) α) {C : V} (hC : IsClubOrd C α) :
    ∃ D, Predense (tow (some l) α) D ∧ ∀ κ, IsBethFixed κ → l ∈ κ → κ ∈ α →
      (∃ c, IsClubIn (pkEq (Vs (succ κ)) l) (Vs (succ κ)) c ∧
        ∀ X, X ∈ c → l ≼ᶜ X ∩ l → X ∈ sp κ (D ∩ Vs κ)) → κ ∈ C := by
  obtain ⟨A, hA, hAl, hAm⟩ := exists_isAnti_size h
  refine ⟨_, predense_tagSet h hC (A := A), fun κ hκ hlκ hκα ⟨c, hc, hcD⟩ => ?_⟩
  obtain ⟨hl, hω, -⟩ := h.size l rfl
  have hκL := hκ.isLim
  have hlO := hl.1
  have hκs : Suits (some l) κ := ⟨hκL, hκ.2.1, fun γ hγ => by
    cases hγ
    exact ⟨hl, hω, fun h1 => hκ.1.2 l hlκ
      ((leC_of_subset fun z hz => ord_mem_Vs hκL hz).trans h1)⟩⟩
  have hD : tagSet (some l) α C A ∩ Vs κ ⊆ tow (some l) κ := fun d hd => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    exact mem_tow.2 ⟨h2, (mem_tow.1 ((mem_sep).1 h1).1).2⟩
  refine mem_club_of_tagSet h hC hA hκL hκα (fun ξ hξ => ?_) fun a ha haκ =>
    exists_pr_of_isClubIn hκs hD hc haκ fun X hX hXa => hcD X hX ?_
  swap
  · -- the trace on `l` of a set with the trace on `⋃ a` of an element of `a ≤ [l]^l`
    have h1 := (hAl a ha).2 _ hXa
    have h2 := hκs.sUnion_subs (X := l) ⟨nonempty_iff.2 ⟨∅, hω _ empty_mem_omega⟩,
      fun γ' h' => by cases h'; exact .refl _⟩
    change sUnion (pkEq l l) = l at h2
    rw [h2, inter_inter_of (h2 ▸ (hAl a ha).1)] at h1
    exact (mem_pkEq.1 h1).2.2
  -- the successor cardinal of `l ∪ ξ`
  have hξO := hκL.1.mem hξ
  have hm := hκ.csucc_mem (union_mem_Vs hκL (ord_mem_Vs hκL hlκ) (ord_mem_Vs hκL hξ))
  have h1 : l ≼ᶜ l ∪ ξ := leC_of_subset fun z hz => mem_union.2 (.inl hz)
  have h2 : ξ ≼ᶜ l ∪ ξ := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  obtain ⟨a, ha, hU⟩ := hAm _ (isReg_csucc ((leC_of_subset hω).trans h1))
    (mem_csucc.2 ⟨hlO, h1⟩) (h.lim.1.trans hm hκα)
  refine ⟨a, ha, ?_, fun h5 => ?_⟩
  · exact isTrans_mem_Vs hκL (fun x hx => mem_power.2 (subset_sUnion hx))
      (power_mem_Vs hκL (hU ▸ ord_mem_Vs hκL (hκL.2.2 _ hm)))
  · rw [hU] at h5
    have h6 := h5 ξ (mem_succ.2 (.inl (mem_csucc.2 ⟨hξO, h2⟩)))
    rw [mem_Vs hξO, rk_ord hξO] at h6
    exact mem_irrefl _ h6

end Larson2012
