module

public import Larson2012.StationaryTower.CriticalPointLemmas
public import Larson2012.StationaryTower.ConstructibleUltrapower
public import Larson2012.StationaryTower.DominatingFunction
public import Larson2012.StationaryTower.GenericFunctions
public import Larson2012.StationaryTower.GenericUltrapower

/-!
# The critical point (Section 1, 1.15 to 1.23)

The critical point of the generic embedding `j : V → Ult(V, G)` is defined by `IsCritOf`, which does
not assume that `Ult(V, G)` is wellfounded. For an ordinal `l < α`, the critical point is `l` if and
only if `j(β) = β` for all `β < l` and `l < j(l)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ l : V} {h : Suits o α}

/-- **Remark 1.15** (`rem:1.15-forces`). The condition of Chang's Conjecture forces `j(ω₁) = ω₂`, in
`ℙ_{<α}` and in `ℚ^{ω₁}_{<α}`. As in the paper, this is Exercise 1.13 for `β = ω₁` and `δ = ω₂`, in
the form `j_wf_iff_onLevel` for a condition with the union `ω₂`. -/
theorem remark1_15_forces {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) (hα : ω₂ ∈ α)
    (G : Generic (towF o α h)) (hG : changSet ω₁ ω₂ ∈ G) :
    (uf G).j ω₁ = wf G ω₂ := by
  have hω : omega ⊆ ω₁ := h1.1.1 _ ((h1.2 _).2 ⟨isOrd_omega, .refl _⟩)
  have hX : ∀ X, X ∈ changSet ω₁ ω₂ → X ⊆ ω₂ ∧ ot X = ω₁ := fun X hX => by
    rwa [changSet, mem_sep, mem_power] at hX
  have hU : sUnion (changSet ω₁ ω₂) = ω₂ := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨X, h3, hz⟩ := mem_sUnion.1 hz
      exact (hX X h3).1 z hz
    · obtain ⟨X, h3, h4, h5⟩ := Crit.exists_ot_eq h1.1 hω (h2 ▸ hz)
      refine mem_sUnion.2 ⟨X, ?_, h5⟩
      rw [changSet, mem_sep, mem_power, h2]
      exact ⟨h3, h4⟩
  have h3 : sep (changSet ω₁ ω₂) (fun X => ω₁ = ot (X ∩ ω₂)) = changSet ω₁ ω₂ := ext fun X => by
    rw [mem_sep (by prove_def)]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [inter_eq_left_of (hX X h).1, (hX X h).2]⟩⟩
  refine (j_wf_iff_onLevel hG (h.lim.1.mem hα) (hU.symm ▸ Subset.refl _)).2.1.2 ?_
  rw [h3]
  exact ⟨hG, rfl⟩

/-- **Lemma 1.16** (`lem:1.16`), first part: for a cardinal `λ < α` of uncountable cofinality and a
generic filter `G ⊆ ℙ_{<α}`, `λ ∈ G` if and only if `λ` is the critical point of the generic
embedding. As in the paper, both statements are equivalent to `j[λ] ∈ j(λ)`.

Departure from the paper: the first equivalence is Lemma 1.11(3) for the subsets of `P(λ) ∈ G`, and
not for the condition `λ`, because a singular `λ` is not a condition (`exercise1_14_stat_iff`). For
a singular `λ` both statements of the lemma are false. -/
theorem lemma1_16_full {h : Suits none α} (G : Generic (towF none α h)) (hl : IsCard l)
    (hc : omega ∈ cof l) (hlα : l ∈ α) : l ∈ G ↔ IsCritOf (uf G).j l := by
  have hω : omega ∈ l := omega_mem_of_cof hl.1 hc
  have hU : sUnion l = l := sUnion_eq_of_isLim (hl.isLim (hl.1.1 _ hω))
  have hV : l ∈ Vs α := ord_mem_Vs h.lim hlα
  have hP : power l ∈ G := gen_subs_of_fits (o := none) (fun _ he => nomatch he) hV
    ⟨nonempty_iff.2 ⟨_, hω⟩, fun _ he => nomatch he⟩
  have hPU : sUnion (power l) = l := gen_sUnion_subs (o := none) hP
  have h1 := Crit.sep_mem_iff G hP (P := fun _ c => c 0 ∈ c 1) (by prove_up) l
  have h2 : sep (power l) (fun x => x ∈ l) = l := ext fun x => by
    rw [mem_sep (by prove_def), mem_power]
    exact ⟨fun h => h.2, fun h => ⟨hl.1.1 x h, h⟩⟩
  change OnLevel G _ (sep (power l) fun x => x ∈ l) ↔ im G (sUnion (power l)) ∈ (uf G).j l at h1
  rw [h2, hPU] at h1
  rw [← Crit.isCritOf_iff_image_mem _ hl.1 (lemma1_11_1_im G hV), ← h1]
  exact ⟨fun h => ⟨h, hU⟩, fun h => h.1⟩

/-- **Lemma 1.16** (`lem:1.16`), second part: for a cardinal `λ ≤ κ⁺ < α` and a generic filter
`G ⊆ ℚ^κ_{<α}`, the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G`, as a stationary subset
of `[κ⁺]^κ`, if and only if `λ` is the critical point of the generic embedding. For an uncountable
`κ` the hypothesis `[κ⁺]^κ ∈ G` is needed. It follows from `MeetsSize G`, and it holds for all `G`
if `κ = ω`. -/
theorem lemma1_16_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hl : IsCard l) (hlκ : l ⊆ csucc κ) (hα : csucc κ ∈ α) :
    OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ l ∈ l) ↔ IsCritOf (uf G).j l :=
  Crit.onLevel_iff_isCritOf G hG hl.1 hlκ hα

/-- **Lemma 1.17** (`lem:1.17`). If `κ` is a `ℶ`-fixed point and `G ⊆ ℙ_{<κ}` is a generic filter,
then some uncountable regular cardinal `λ < κ` belongs to `G`.

The proof is that of the paper, and its main step is `Crit.exists_le_reg`. Departure from the paper:
the cardinal `γ` is chosen above `|V_ρ|`, where `ρ` is the maximum of `ω` and the rank of `⋃ a`, and
not only above `|⋃ a|`. The condition `b` of the paper, a set of `X ≺ V_{γ⁺}` with `|X| < γ`, is
below `a` only if `⋃ a ⊆ V_{γ⁺}`, and it is empty if `γ ≤ ω`. -/
theorem lemma1_17 (hκ : IsBethFixed κ) {h : Suits none κ} (G : Generic (towF none κ h)) :
    ∃ l, l ∈ κ ∧ IsReg l ∧ omega ∈ l ∧ l ∈ G := by
  obtain ⟨c, hc, l, hl, hr, hω, hcl⟩ := G.meets'
    (D := fun c => ∃ l, l ∈ κ ∧ IsReg l ∧ omega ∈ l ∧ Pr c l) (by prove_def) fun a ha => by
      obtain ⟨c, l, hc, hca, h1⟩ := Crit.exists_le_reg hκ ha
      exact ⟨c, le_towF.2 ⟨hc, ha, hca⟩, l, h1⟩
  have h0 : sUnion l ≠ ∅ := by
    rw [sUnion_eq_of_isLim hr.1]; exact nonempty_iff.2 ⟨_, hω⟩
  exact ⟨l, hl, hr, hω, gen_up hc (mem_tow_none.2 ⟨ord_mem_Vs h.lim hl,
    Stat.of_pr (mem_tow.1 (G.mem_P hc)).2.1 hcl h0⟩) hcl⟩

/-! ### Exercises on the critical point -/

/-- **Exercise 1.18** (`ex:1.18`). The generic elementary embedding induced by `ℙ_{<α}` always has a
critical point. If there is none, then `j(V_β) = j[V_β]` for all `β < α`. By genericity some
condition in `G` has only elements that do not contain `V_β`, for some `β < α`, and it forces that
`j(V_β)` is not contained in `j[V_β]`. -/
theorem exercise1_18 {h : Suits none α} (G : Generic (towF none α h)) :
    ∃ l, IsCritOf (uf G).j l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, β, hβ, hU, h1⟩ := G.meets'
    (D := fun c => ∃ β, β ∈ α ∧ Vs β ⊆ sUnion c ∧ ∀ X, X ∈ c → ¬ Vs β ⊆ X) (by prove_def)
    fun a ha => by
      obtain ⟨c, β, hc, hca, h1⟩ := Crit.exists_not_Vs_subset h ha
      exact ⟨c, le_towF.2 ⟨hc, ha, hca⟩, β, h1⟩
  have h2 := (up_j_iff (P := fun _ c => ∀ X, X ∈ c 0 → ¬ c 1 ⊆ X) (by prove_up) (uf G)
    ![c, Vs β]).2 h1 _ ((lemma1_11_3 G (G.mem_P hc)).1 hc)
  refine h2 fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := Crit.full_Vs_of_forall_not G hcon hβ z hz
  exact (lemma1_11_1_im G (gen_sUnion_mem_Vs hc) _).2 ⟨x, hU x hx, rfl⟩

/-- **Exercise 1.19** (`ex:1.19`). For a generic filter `G ⊆ ℚ^κ_{<α}`, with `κ⁺ < α`, there is an
ordinal `λ ≤ κ⁺` such that the set of the `X ∈ [κ⁺]^κ` with `X ∩ λ ∈ λ` belongs to `G`, as a
stationary subset of `[κ⁺]^κ`. For an uncountable `κ` the hypothesis `[κ⁺]^κ ∈ G` is needed, as in
Lemma 1.16: it follows from the conclusion. The proof is a normality argument in `Ult(V, G)`:
`j[κ⁺]` has size `j(κ)` there, so that it is not `j(κ⁺)`, and `λ` is found from the least ordinal
that is not in `j[κ⁺]`. -/
theorem exercise1_19 {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hα : csucc κ ∈ α) :
    ∃ l, IsOrd l ∧ l ⊆ csucc κ ∧
      OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ l ∈ l) := by
  have hV : csucc κ ∈ Vs α := ord_mem_Vs h.lim hα
  have h1 := (lemma1_11_3 G (G.mem_P hG)).1 hG
  rw [Crit.sUnion_pkEq_csucc h, Crit.j_pkEq, Crit.j_csucc, mem_pkEq] at h1
  obtain ⟨z, hz, hz'⟩ : ∃ z, z ∈ (uf G).j (csucc κ) ∧ z ∉ im G (csucc κ) := by
    by_contra hcon
    push Not at hcon
    rw [Crit.j_csucc] at hcon
    exact not_csucc_leC _ ((leC_of_subset hcon).trans h1.2.1)
  obtain ⟨l, hl, hc⟩ := Crit.exists_isCritOf _ (isOrd_csucc κ) (lemma1_11_1_im G hV) fun hF =>
    hz' ((lemma1_11_1_im G hV z).2 (hF z hz))
  exact ⟨l, hc.1, hl, (Crit.onLevel_iff_isCritOf G hG hc.1 hl hα).2 hc⟩

/-- **Exercise 1.20** (`ex:1.20`). Forcing with `ℚ^κ_{<α}` below the condition `κ⁺ ∖ κ` adds
surjections from `κ` onto each `V_β`, for `0 < β < α`. The proof uses normality and genericity: `G`
contains a condition `b` with `⋃ b = κ⁺ ∪ V_β`, whose elements `X` have size `κ` and contain all
elements of `κ`. For surjections `g_X : κ → X ∩ V_β` in `V`, the generic surjection maps `ξ` to the
value of `g_X(ξ)` that is the same for almost all `X`. -/
theorem exercise1_20 {h : Suits (some κ) α} (hα : csucc κ ∈ α) :
    csucc κ \ κ ∈ tow (some κ) α ∧ ∀ G : Generic (towF (some κ) α h), csucc κ \ κ ∈ G →
      ∀ β, β ∈ α → β ≠ ∅ → ∃ f : G.Ext, IsFunc f (G.chkEmb κ) (G.chkEmb (Vs β)) ∧
        ∀ y, y ∈ Vs β → ∃ ξ, ξ ∈ κ ∧ app f (G.chkEmb ξ) = G.chkEmb y := by
  obtain ⟨hκ, hω, -⟩ := h.size κ rfl
  obtain ⟨hU, hst⟩ := Crit.stat_csucc_sdiff hκ hω
  have hV : csucc κ ∈ Vs α := ord_mem_Vs h.lim hα
  refine ⟨mem_tow_some.2 ⟨isTrans_mem_Vs h.lim (fun z hz => (mem_sdiff.1 hz).1) hV, hst,
    fun A hA => ?_⟩, fun G hG β hβ h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hA
    obtain ⟨h3, h4⟩ := mem_csucc.1 h1
    exact ⟨h4, leC_of_subset ((h3.mem_or_subset hκ.1).resolve_left h2)⟩
  · have hβO := h.lim.1.mem hβ
    obtain ⟨b, hb, hba, hbU⟩ := gen_exists_ge hG (Vs_mem_Vs h.lim hβ)
    refine exists_onto_of_leC_inter hb (hbU ▸ fun z hz => mem_union.2 (.inr hz)) ?_
      fun X hX => ⟨?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := nonempty_iff.1 h0
      exact nonempty_iff.2 ⟨γ, (mem_Vs hβO).2 (by rwa [rk_ord (hβO.mem hγ)])⟩
    · have h1 := hba.2 X hX
      rw [hU] at h1
      obtain ⟨h2, h3⟩ := mem_sdiff.1 h1
      exact fun z hz => (mem_inter.1 (((mem_csucc.1 h2).1.mem_or_subset hκ.1).resolve_left h3 z
        hz)).1
    · exact (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans
        ((mem_tow_some.1 (gen_mem_tow hb)).2.2 X hX).1

/-- For every generic filter `G ⊆ ℚ_{<α}`, the condition `ω₁ ∖ ω` belongs to `G`: the ordinal of
Exercise 1.19 is `ω₁`, because almost all elements of a condition contain a given countable set. -/
theorem omega1_sdiff_omega_mem {ω₁ : V} (h1 : IsOmega1 ω₁) (hα : ω₁ ∈ α) {h : Suits (some omega) α}
    (G : Generic (towF (some omega) α h)) : OnLevel G ω₁ (ω₁ \ omega) := by
  obtain rfl := isOmega1_iff.1 h1
  have hU := Crit.sUnion_pkEq_csucc h
  have hG : pkEq (csucc omega) omega ∈ G := gen_subs_of_fits (o := some omega)
    (meetsSize_countable G) (ord_mem_Vs h.lim hα)
    ⟨nonempty_iff.2 ⟨_, mem_csucc_self isOrd_omega⟩, fun κ hκ => by
      obtain rfl := Option.some.inj hκ
      exact leC_of_subset (subset_csucc isOrd_omega)⟩
  obtain ⟨l, hl, hlω, h2, h3⟩ := exercise1_19 G hG hα
  have hm : ∀ {l' X : V}, X ∈ sep (pkEq (csucc omega) omega) (fun X => X ∩ l' ∈ l') ↔
      X ∈ pkEq (csucc omega) omega ∧ X ∩ l' ∈ l' := mem_sep (by prove_def)
  have h4 : l = csucc omega := by
    by_contra hne
    have h5 : l ∈ csucc omega := hl.mem_of_subset (isOrd_csucc omega) hlω hne
    obtain ⟨h6, -⟩ := gen_subset_of_countable h2 (S := l) (by rw [h3]; exact hlω)
      (mem_csucc.1 h5).2
    obtain ⟨X, hX⟩ := gen_ne_empty h6
    obtain ⟨hX, hlX⟩ := (mem_sep (by prove_def)).1 hX
    have h7 := (hm.1 hX).2
    rw [Subset.antisymm (fun z hz => (mem_inter.1 hz).2) fun z hz => mem_inter.2 ⟨hlX z hz, hz⟩]
      at h7
    exact mem_irrefl l h7
  subst h4
  have h5 := gen_mono h2 (b := csucc omega \ omega) (fun X hX => ?_) fun X hX => ?_
  · rwa [h3] at h5
  · obtain ⟨h6, h7⟩ := hm.1 hX
    obtain ⟨h8, -, h9⟩ := mem_pkEq.1 h6
    rw [inter_eq_left_of h8] at h7
    exact mem_sdiff.2 ⟨h7, fun h10 => isCard_omega.2 X h10 h9⟩
  · obtain ⟨h6, h7⟩ := mem_sdiff.1 hX
    obtain ⟨h8, h9⟩ := mem_csucc.1 h6
    rw [h3]
    exact mem_pkEq.2 ⟨(isOrd_csucc omega).1 X h6, h9,
      leC_of_subset ((h8.mem_or_subset isOrd_omega).resolve_left h7)⟩

/-- **Exercise 1.21** (`ex:1.21`). If `V = L` and `α > ω₁`, then some function `f : ω₁ → ω₁`
satisfies `[f]_G > β` for all `β < α`, for every generic filter `G ⊆ ℚ_{<α}`. Also
`j(ω₁) > [f]_G`. The domain of `f` in the countable tower is the condition `ω₁ ∖ ω`.

The value `f(γ)` is the least `β` such that `γ` is countable in `L_β`. For almost all countable
`X ⊆ ω₁ ∪ β`, the collapse of `X ∩ β` is less than `f(X ∩ ω₁)`, by the condensation argument of
`Crit.exists_ot_mem_enumLevel`. -/
theorem exercise1_21 (hL : ∀ x : V, InL ∅ x) {ω₁ : V} (h1 : IsOmega1 ω₁) (hα : ω₁ ∈ α)
    {h : Suits (some omega) α} : ∃ f, IsFunc f (ω₁ \ omega) ω₁ ∧
      ∀ G : Generic (towF (some omega) α h), ω₁ \ omega ∈ G ∧ cl G f ∈ (uf G).j ω₁ ∧
        ∀ β, β ∈ α → wf G β ∈ cl G f := by
  let f : V := lam (ω₁ \ omega) Crit.enumLevel
  have hf : ∀ γ, γ ∈ ω₁ \ omega → app f γ = Crit.enumLevel γ := fun γ hγ => app_lam hγ
  have hfF : IsFunc f (ω₁ \ omega) ω₁ := (isFn_lam _).isFunc fun γ hγ => by
    rw [app_lam hγ]; exact (Crit.enumLevel_spec hL h1 (mem_sdiff.1 hγ).1).1
  have hfn : IsFn f (ω₁ \ omega) := isFn_lam _
  refine ⟨f, hfF, fun G => ?_⟩
  obtain ⟨hG, hU⟩ := omega1_sdiff_omega_mem h1 hα G
  refine ⟨hG, ?_, fun β hβ => ?_⟩
  · rw [← cl_const hG ω₁]
    refine (cl_mem_iff hG hG hfn (isFn_lam _)).2 ⟨_, hG, .refl _, .refl _, fun A hA => ?_⟩
    rw [inter_eq_left_of (subset_sUnion hA), app_lam hA]
    exact hfF.app_mem hA
  · have hβO := h.lim.1.mem hβ
    have hS : ω₁ ∪ β ∈ α := h.lim.1.union_mem hα hβ
    have hSV := ord_mem_Vs h.lim hS
    have hω₁ : (omega : V) ∈ ω₁ := (h1.2 _).2 ⟨isOrd_omega, .refl _⟩
    have hFit : Fits (some omega) (ω₁ ∪ β) :=
      ⟨nonempty_iff.2 ⟨_, mem_union.2 (.inl hω₁)⟩, fun κ hκ => by
        obtain rfl := Option.some.inj hκ
        exact leC_of_subset fun z hz => mem_union.2 (.inl (h1.1.1 _ hω₁ z hz))⟩
    have hc : pkEq (ω₁ ∪ β) omega ∈ G :=
      gen_subs_of_fits (o := some omega) (meetsSize_countable G) hSV hFit
    have hcU : sUnion (pkEq (ω₁ ∪ β) omega) = ω₁ ∪ β := gen_sUnion_subs (o := some omega) hc
    obtain ⟨g, hg, h2⟩ := Crit.exists_ot_mem_enumLevel hL h1 hβO
      (fun z hz => mem_union.2 (.inr hz)) (fun z hz => mem_union.2 (.inl hz))
    obtain ⟨hd, hdU⟩ := gen_club hc (X := ω₁ ∪ β) (by rw [hcU]; exact Subset.refl _) hg
    rw [hcU] at hdU
    have hdm := fun A => mem_sep (V := V) (x := A) (a := pkEq (ω₁ ∪ β) omega)
      (P := fun A => ClosedSeq g (A ∩ (ω₁ ∪ β))) (by prove_def)
    generalize sep (pkEq (ω₁ ∪ β) omega) (fun A => ClosedSeq g (A ∩ (ω₁ ∪ β))) = d at hd hdU hdm
    rw [(remark1_12_transitive G hd (hdU ▸ fun z hz => mem_union.2 (.inr hz))).2 hβO.1]
    obtain ⟨e, he, hed, heG⟩ := gen_dir hd hG
    refine (cl_mem_iff hd hG (isFn_lam _) hfn).2 ⟨e, he, hed, heG, fun A hA => ?_⟩
    have h3 := hed.2 A hA
    have h4 := heG.2 A hA
    rw [app_lam h3, hf _ h4]
    rw [hdU] at h3 ⊢
    rw [hU] at h4 ⊢
    obtain ⟨h5, h6⟩ := (hdm _).1 h3
    have h7 : A ∩ (ω₁ ∪ β) ⊆ ω₁ ∪ β := fun z hz => (mem_inter.1 hz).2
    rw [inter_eq_left_of h7] at h6
    have h8 : A ∩ (ω₁ ∪ β) ∩ ω₁ = A ∩ ω₁ := ext fun z => by
      simp only [mem_inter, mem_union]; tauto
    obtain ⟨h9, h10⟩ := mem_sdiff.1 h4
    have h11 := h2 _ h7 h6 (h8 ▸ h9) fun z hz => by
      have h12 := ((h1.1.mem h9).mem_or_subset isOrd_omega).resolve_left h10 z hz
      rw [← h8] at h12
      exact (mem_inter.1 h12).1
    rwa [h8] at h11

/-- **Remark 1.22** (`rem:1.22`). Assume `V = L`. If the critical point of the generic embedding
induced by `ℙ_{<α}` or `ℚ^κ_{<α}` is a successor cardinal `γ⁺`, then `Ult(V, G)` satisfies `V = L`
and contains a subset of `γ` that is not in `V`, and `j(γ⁺)` is ill-founded. The embedding is the
identity on `γ`, so that `j(x) = x` for `x ⊆ γ`, and a subset of `γ` in `Ult(V, G)` is in `V` if and
only if it is `j(x)` for some `x ∈ V`.

The new subset is `j(e)(z)` for an injection `e : γ⁺ → P(γ)` in `V` and an element `z` of `j(γ⁺)`
that is no `j(ξ)`. As in the paper, `j(γ⁺)` is ill-founded because each subset of `γ` in `Ult(V, G)`
is constructed there before `j(γ⁺)`: if `j(γ⁺)` is wellfounded, then it is constructed in `V[G]`,
and so it is in `V`. -/
theorem remark1_22 (hL : ∀ x : V, InL ∅ x) (G : Generic (towF o α h)) {γ : V} (hγ : IsCard γ)
    (hγω : omega ⊆ γ) (hc : IsCritOf (uf G).j (csucc γ)) :
    (∀ x : (uf G).Ult, InL ∅ x) ∧ (∃ u : (uf G).Ult, u ⊆ (uf G).j γ ∧ ∀ x, u ≠ (uf G).j x) ∧
      IllFounded G ((uf G).j (csucc γ)) := by
  have hF : Crit.Full (uf G) γ := hc.2.1 γ (mem_csucc_self hγ.1)
  have hnew : ∃ u : (uf G).Ult, u ⊆ (uf G).j γ ∧ ∀ x, u ≠ (uf G).j x := by
    obtain ⟨e, he⟩ : csucc γ ≼ᶜ power γ := csucc_leC_iff.2 (not_power_leC γ)
    obtain ⟨-, -, z, hz, h1⟩ := hc
    refine ⟨app ((uf G).j e) z, ?_, fun x hx => ?_⟩
    · exact (up_j_iff (P := fun _ c => ∀ z, z ∈ c 1 → app (c 0) z ⊆ c 2) (by prove_up) (uf G)
        ![e, csucc γ, γ]).2 (fun z hz => mem_power.1 (he.1.app_mem hz)) z hz
    · obtain ⟨ξ, hξ, h2⟩ := Crit.exists_eq_j_of_app _ he hz hx
      exact h1 ξ hξ h2
  refine ⟨(up_j_iff (P := fun A (_ : Fin 1 → A) => ∀ x : A, InL ∅ x) (by prove_up) (uf G)
    ![∅]).2 hL, hnew, by_contra fun hwf => ?_⟩
  obtain ⟨u, hu, h1⟩ := hnew
  obtain ⟨A, g, r, hA⟩ := (up_j_iff (P := fun _ c => ∀ x, x ⊆ c 0 →
    ∃ A g r, Crit.IsCodedModel (c 0) x A g r) (by unfold Crit.IsCodedModel; prove_up) (uf G)
    ![γ]).2 (fun x hx => Crit.exists_coded_model hL hγ.1 hγω hx) u hu
  obtain ⟨x, hx⟩ := Crit.exists_eq_j_of_isCodedModel hγ.1 hF hu hA hwf
  exact h1 x hx

/-- **Extra Credit 1.23** (`q:1.23`). The answer to the question is yes: if the limit ordinal
`α > ω` is not a `ℶ`-fixed point, then some condition of `ℙ_{<α}` forces that the critical point of
the generic embedding is at least `α`. The condition is `{V_β}` for some `β < α` with
`|V_β| ≥ |α|`. It forces `j(V_β) = j[V_β]`, and therefore `j(γ) = j[γ]` for all `γ < α`. -/
theorem extraCredit1_23 (h : Suits none α) (hα : ¬ IsBethFixed α) :
    ∃ β, β ∈ α ∧ upair (Vs β) (Vs β) ∈ tow none α ∧
      ∀ G : Generic (towF none α h), upair (Vs β) (Vs β) ∈ G →
        (∀ γ, γ ∈ α → (uf G).j γ = wf G γ) ∧ ∀ l, IsCritOf (uf G).j l → α ⊆ l := by
  obtain ⟨β, hβ, hle⟩ := Crit.exists_leC_Vs h hα
  have hV0 : Vs β ≠ ∅ := by
    obtain ⟨i, hi⟩ := hle
    exact nonempty_iff.2 ⟨_, hi.1.app_mem h.omega_mem⟩
  have hU : sUnion (upair (Vs β) (Vs β)) = Vs β := ext fun z => by simp
  have hV := Vs_mem_Vs h.lim hβ
  refine ⟨β, hβ, mem_tow_none.2 ⟨upair_mem_Vs h.lim hV hV, remark1_10_stat hV0⟩, fun G hG => ?_⟩
  have h1 : im G (Vs β) = (uf G).j (Vs β) := by
    have h2 := (lemma1_11_3 G (G.mem_P hG)).1 hG
    rw [hU] at h2
    exact (up_j_iff (P := fun _ c => ∀ X, X ∈ c 0 → X = c 1) (by prove_up) (uf G)
      ![upair (Vs β) (Vs β), Vs β]).2 (fun X hX => by
        change X ∈ upair (Vs β) (Vs β) at hX
        simpa using hX) _ h2
  have h3 : Crit.Full (uf G) (Vs β) := fun z hz => (lemma1_11_1_im G hV z).1 (h1 ▸ hz)
  have h4 : ∀ γ, γ ∈ α → Crit.Full (uf G) γ := fun γ hγ =>
    Crit.full_of_leC ((leC_of_subset (h.lim.1.1 γ hγ)).trans hle) h3
  refine ⟨fun γ hγ => ?_, fun l hl => (hl.1.mem_or_subset h.lim.1).resolve_left fun hlα => ?_⟩
  · have hγO := h.lim.1.mem hγ
    have hγV := ord_mem_Vs h.lim hγ
    have h5 : im G γ = (uf G).j γ := ext fun z => by
      rw [lemma1_11_1_im G hγV]
      exact ⟨fun ⟨x, hx, he⟩ => he ▸ j_mem_j_iff.2 hx, h4 γ hγ z⟩
    rw [← (lemma1_11_2_collapse G hγV hγO.1).1, h5]
    exact (col_eq_self ((Crit.j_isOrd _).2 hγO).1 (Subset.refl _) (Subset.refl _)).symm
  · obtain ⟨-, -, z, hz, h5⟩ := hl
    obtain ⟨x, hx, he⟩ := h4 l hlα z hz
    exact h5 x hx he

end Larson2012
