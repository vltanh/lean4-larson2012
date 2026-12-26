module

public import Larson2012.Basic.SetTheory.CountablyClosed
public import Larson2012.Sharps.CriticalPoint
public import Larson2012.CompletelyJonsson.StationaryLifts
public import Larson2012.Wellfoundedness.CapturingChains

/-!
# Indiscernibles from a completely Jónsson cardinal (Section 7)

Let `κ` be a completely Jónsson cardinal and `A ∈ V_κ`.

* For some ordinals `l < μ < κ`, the countably closed subsets of `V_μ` that contain `l` and the
  elements of `A`, but not all ordinals below `l`, form a condition of `ℙ_{<κ}`
  (`exists_seqClosed_cond`).
* Therefore an elementary submodel `Y` of some `V_θ` has a countably closed trace on some `V_μ` with
  `μ < κ`, contains `l` and does not contain all ordinals below `l`, and `|Y ∩ κ| = κ`
  (`IsComplJonsson.exists_submodel`).
* The collapse of `Y ∩ L_κ(A)` is `L_κ(A)`. The converse of the collapsing map is an elementary
  embedding of `L_κ(A)` with a critical point `γ < l`, and the trace of `Y` gives the countable
  completeness that the partition argument at `γ` needs (`IsComplJonsson.exists_isEMTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {A Y l δ θ κ μ : V}

/-! ### A condition of the tower -/

private theorem csucc_mem_of_inacc (hκ : IsInacc κ) (hδ : δ ∈ κ) : csucc δ ∈ κ := by
  obtain ⟨γ, hγ, h1⟩ := hκ.2.2 δ hδ
  have h2 : csucc δ ∈ csucc γ :=
    mem_csucc.2 ⟨isOrd_csucc δ, (csucc_leC_iff.2 (not_power_leC δ)).trans h1⟩
  exact hκ.1.isCard.csucc_subset hγ _ h2

/-- The countably closed subsets of `V_μ` that contain `l` and the elements of `A`, but not all
ordinals below `l`. -/
noncomputable def seqCond (A l μ : V) : V := sep (power (Vs μ)) fun Z =>
  A ⊆ Z ∧ l ∈ Z ∧ SeqClosed Z ∧ ¬ l ⊆ Z

/-- For an inaccessible cardinal `κ` and `A ∈ V_κ`, some set `seqCond A l μ` with `l < μ < κ` is a
condition of `ℙ_{<κ}`. The ordinal `l` is the successor of a cardinal `ν = 2^m` with `|A| ≤ m`, and
`μ` is a successor cardinal. -/
theorem exists_seqClosed_cond (hκ : IsInacc κ) (hA : A ∈ Vs κ) : ∃ l μ, l ∈ μ ∧ μ ∈ κ ∧
    IsLim μ ∧ omega ∈ μ ∧ A ∈ Vs μ ∧ IsStatIn (power (Vs μ)) (Vs μ) (seqCond A l μ) := by
  have hl := hκ.1.1
  have hκO := hl.1
  -- the cardinal `ν`
  obtain ⟨m, hm⟩ : ∃ m, m = A ∪ csucc omega := ⟨_, rfl⟩
  have hmω : csucc omega ⊆ m := fun z hz => hm ▸ mem_union.2 (.inr hz)
  have hω1 : omega ∈ (csucc omega : V) := omega_mem_csucc (Subset.refl _)
  have hω2 : omega ⊆ (csucc omega : V) := (isOrd_csucc _).1 _ hω1
  have hm' : omega ≼ᶜ m := leC_of_subset (Subset.trans hω2 hmω)
  have hmκ : m ∈ Vs κ := hm ▸ union_mem_Vs hl hA
    (ord_mem_Vs hl (csucc_mem_of_inacc hκ hκ.2.1))
  obtain ⟨ν, hν⟩ : ∃ ν, ν = card (power m) := ⟨_, rfl⟩
  have h1 : power m ≼ᶜ ν := hν ▸ leC_card _
  have h2 : ν ≼ᶜ power m := hν ▸ card_leC _
  have hνC : IsCard ν := hν ▸ isCard_card _
  have hνκ : ν ∈ κ := hν ▸ (sizeLt_iff_card_mem hκO).1 (hκ.sizeLt_of_mem (power_mem_Vs hl hmκ))
  have h3 : funcs omega ν ≼ᶜ ν := by
    refine funcs_omega_leC (.refl ν) ?_
    exact ((funcs_omega_leC h2 (funcs_omega_power_leC hm'))).trans h1
  have h4 : csucc omega ⊆ ν := (isCard_csucc omega).subset_of_leC hνC.1
    ((leC_of_subset hmω).trans ((leC_power_self m).trans h1))
  have hων : omega ⊆ ν := Subset.trans hω2 h4
  have hAν : A ≼ᶜ ν := (leC_of_subset fun z hz => hm ▸ mem_union.2 (.inl hz)).trans
    ((leC_power_self m).trans h1)
  -- the ordinals `l` and `μ`
  obtain ⟨l, hl'⟩ : ∃ l, l = csucc ν := ⟨_, rfl⟩
  have hlκ : l ∈ κ := hl' ▸ csucc_mem_of_inacc hκ hνκ
  have hlO : IsOrd l := hκO.mem hlκ
  obtain ⟨η, hη, hAη⟩ := mem_Vs'.1 hA
  have hηO := hκO.mem hη
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = η ∪ l := ⟨_, rfl⟩
  have hξκ : ξ ∈ κ := hξ ▸ hκO.union_mem hη hlκ
  have hξO := hκO.mem hξκ
  have hlξ : l ⊆ ξ := fun z hz => hξ ▸ mem_union.2 (.inr hz)
  have hωl : omega ⊆ l := Subset.trans hων (hl' ▸ subset_csucc hνC.1)
  have hωξ : omega ⊆ ξ := Subset.trans hωl hlξ
  have hμR := isReg_csucc (leC_of_subset hωξ)
  have hμ := csucc_mem_of_inacc hκ hξκ
  have hξμ := mem_csucc_self hξO
  have hlμ : l ∈ csucc ξ := hlO.mem_of_subset_of_mem hμR.1.1 hlξ hξμ
  have hωμ : omega ∈ csucc ξ := omega_mem_csucc hωξ
  have hAμ : A ∈ Vs (csucc ξ) := mem_Vs'.2 ⟨ξ, hξμ, Subset.trans hAη
    (Vs_mono hηO hξO fun z hz => hξ ▸ mem_union.2 (.inl hz))⟩
  refine ⟨l, csucc ξ, hlμ, hμ, hμR.1, hωμ, hAμ, isStatIn_iff.2 ⟨nonempty_iff.2 ⟨A, hAμ⟩,
    fun Z hZ => ((mem_sep (by prove_def)).1 hZ).1, fun F hF => ?_⟩⟩
  have h10 : A ∪ upair l l ⊆ Vs (csucc ξ) := fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact isTrans_Vs hμR.1.1 _ hAμ z hz
    · rw [mem_upair, or_self] at hz; exact hz ▸ ord_mem_Vs hμR.1 hlμ
  have h11 : A ∪ upair l l ≼ᶜ ν := by
    refine union_leC_ord hνC.1 hων hAν (leC_of (F := fun _ => ∅)
      (fun _ _ => hων _ empty_mem_omega) fun a b ha hb _ => ?_)
    rw [mem_upair, or_self] at ha hb; rw [ha, hb]
  obtain ⟨Z, h5, h6, h7, h8, h9⟩ := exists_seqClosed hF (seqClosed_Vs hμR hωμ) h10 hνC.1 h4 h3 h11
  refine ⟨Z, (mem_sep (by prove_def)).2 ⟨mem_power.2 h6, fun z hz => h5 z (mem_union.2 (.inl hz)),
    h5 l (mem_union.2 (.inr (by simp))), h8, fun h12 => ?_⟩, mem_power.2 h6, h7⟩
  exact not_csucc_leC ν (hl' ▸ (leC_of_subset h12).trans h9)

/-! ### The elementary submodel -/

/-- Every parameter `p ∈ V_θ` belongs to an elementary submodel `X` of `V_θ` with `X ∩ ⋃ a ∈ a`, for
a stationary set `a`. -/
theorem Stat.exists_isElemSub_trace {a p : V} (ha : Stat a) (haθ : sUnion a ⊆ Vs θ)
    (hp : p ∈ Vs θ) : ∃ X, IsElemSub X (Vs θ) ∧ p ∈ X ∧ X ∩ sUnion a ∈ a := by
  obtain ⟨g, hg, h1⟩ := remark1_2_mem (nonempty_iff.2 ⟨p, hp⟩)
  obtain ⟨f, hf, h2⟩ := exists_closedSeq_and hg
    (show IsFunc (lam (FinSeq (Vs θ)) fun _ => p) (FinSeq (Vs θ)) (Vs θ) from
      (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hp)
  obtain ⟨B, hB, hBa, hBcl⟩ := ha.exists_closed_trace haθ hf
  obtain ⟨h3, h4⟩ := h2 B hB hBcl
  have hpB := app_empty_mem h4
  rw [app_lam (empty_mem_FinSeq _)] at hpB
  exact ⟨B, h1 B hB h3, hpB, hBa⟩

/-- For a completely Jónsson cardinal `κ` and `A ∈ V_κ`, there is an elementary submodel `Y` of a
set `V_θ` that contains `L_κ(A)`, has `κ` ordinals below `κ`, has a countably closed trace on some
`V_μ`, and does not contain all ordinals below some element `l < μ` of `Y`. -/
theorem IsComplJonsson.exists_submodel (hκ : IsComplJonsson κ) (hA : A ∈ Vs κ) :
    ∃ θ Y l μ, IsLim θ ∧ omega ∈ θ ∧ IsElemSub Y (Vs θ) ∧ A ∈ Y ∧ Lv A κ ∈ Y ∧ l ∈ Y ∧ A ⊆ Y ∧
      l ∈ μ ∧ μ ∈ κ ∧ IsLim μ ∧ omega ∈ μ ∧ A ∈ Vs μ ∧ SeqClosed (Y ∩ Vs μ) ∧ ¬ l ⊆ Y ∧
      κ ≼ᶜ Y ∩ κ := by
  obtain ⟨l, μ, hlμ, hμκ, hμ, hωμ, hAμ, h1⟩ := exists_seqClosed_cond hκ.1 hA
  have hκl := hκ.1.1.1
  have hsub : Vs μ ⊆ Vs κ := Vs_mono hμ.1 hκl.1 (hκl.1.1 _ hμκ)
  obtain ⟨h2, h3⟩ := h1.stat
  have h4 : seqCond A l μ ∈ Vs κ := isTrans_Vs hκl.1 _
    (power_mem_Vs hκl (power_mem_Vs hκl (Vs_mem_Vs hκl hμκ))) _
    (mem_power.2 fun Z hZ => ((mem_sep (by prove_def)).1 hZ).1)
  obtain ⟨h5, h6⟩ := (hκ.2 _ (mem_tow_none.2 ⟨h4, h2⟩)).stat
  obtain ⟨θ, hθ, hωθ, hp⟩ := exists_isLim_omega_mem_Vs (opair (Vs κ) (opair A (Lv A κ)))
  have hκθ : Vs κ ∈ Vs θ := isTrans_Vs hθ.1 _ (isTrans_Vs hθ.1 _ hp _ (mem_upair.2 (.inl rfl))) _
    (mem_upair.2 (.inl rfl))
  obtain ⟨Y, hY, hpY, h7⟩ := h5.exists_isElemSub_trace (h6 ▸ isTrans_Vs hθ.1 _ hκθ) hp
  obtain ⟨-, h8⟩ := hY.of_opair_mem hθ hpY
  obtain ⟨hAY, hLY⟩ := hY.of_opair_mem hθ h8
  obtain ⟨-, h9, h10⟩ := (mem_sep (by prove_def)).1 h7
  rw [h6, h3] at h9
  have h11 : Y ∩ Vs κ ∩ Vs μ = Y ∩ Vs μ := ext fun z => by
    rw [mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  rw [h11] at h9
  obtain ⟨-, h12, h13, h14, h15⟩ := (mem_sep (by prove_def)).1 h9
  have h16 : Y ∩ sUnion (jonssonSet κ (seqCond A l μ)) ∩ κ ⊆ Y ∩ κ := fun z hz =>
    mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩
  refine ⟨θ, Y, l, μ, hθ, hωθ, hY, hAY, hLY, (mem_inter.1 h13).1,
    fun z hz => (mem_inter.1 (h12 z hz)).1, hlμ, hμκ, hμ, hωμ, hAμ, h14,
    fun h => h15 fun z hz => ?_, h10.trans (leC_of_subset h16)⟩
  exact mem_inter.2 ⟨h z hz, isTrans_Vs hμ.1 _ (ord_mem_Vs hμ hlμ) z hz⟩

/-! ### The collapse -/

/-- Let `Y ≺ V_θ` contain `L_κ(A)` and the elements of `A`, for an inaccessible cardinal `κ`. If
`|Y ∩ κ| = κ`, then the collapse of `Y ∩ L_κ(A)` is `L_κ(A)`. The least ordinal `γ` that is not in
`Y` is the critical point of the converse of the collapsing map, and its image is at most `l` if
`l ∈ Y` and `γ < l < κ`. -/
theorem IsElemSub.exists_isCrit (hB : IsBase A) (hκ : IsInacc κ) (hA : A ∈ Vs κ) (hθ : IsLim θ)
    (hω : omega ∈ θ) (hY : IsElemSub Y (Vs θ)) (hL : Lv A κ ∈ Y) (hAY : A ⊆ Y) (hl : l ∈ Y)
    (hlκ : l ∈ κ) (hlY : ¬ l ⊆ Y) (hc : κ ≼ᶜ Y ∩ κ) : ∃ ρ γ γ', IsCrit A κ ρ γ γ' ∧ γ ∈ l ∧
      γ' ⊆ l ∧ γ ⊆ Y ∧ γ ∉ Y ∧ dom ρ = Y ∩ Lv A κ := by
  have hκO := hκ.1.1.1
  have hZ := hκ.isZFs_Lv hA
  have hT := isTrans_Lv A κ
  obtain ⟨S, hS⟩ : ∃ S, S = Y ∩ Lv A κ := ⟨_, rfl⟩
  have hSm : ∀ {x}, x ∈ S ↔ x ∈ Y ∧ x ∈ Lv A κ := fun {x} => hS ▸ mem_inter
  have hSE : IsElemSub S (Lv A κ) :=
    hS ▸ hY.inter hθ hω hL (nonempty_iff.2 ⟨A, self_mem_Lv A κ⟩)
  have hAS : A ⊆ S := fun a ha => hSm.2 ⟨hAY a ha, hT _ (self_mem_Lv A κ) a ha⟩
  have hdS : dhull (Lv A κ) S ⊆ S := fun x hx => by
    obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
    obtain ⟨y, hy, h2⟩ := hSE.exists_snoc hd hs h1.1 ((h1.2 x h1.1).2 rfl)
    exact (h1.2 y (hSE.1 y hy)).1 h2 ▸ hy
  obtain ⟨β, ρ, hβ, hZβ, hC, hdom, honto, hfA⟩ := exists_collapse_dhull hB hκO hZ hAS hSE.1
  replace hdom : ∀ x, (∃ y, opair x y ∈ ρ) ↔ x ∈ S := fun x =>
    (hdom x).trans ⟨hdS x, subset_dhull hSE.1 x⟩
  have hordκ : ∀ x, x ∈ κ → x ∈ Lv A κ := ord_subset_Lv A hκO
  have hordβ : ∀ x, x ∈ β → x ∈ Lv A β := ord_subset_Lv A hβ
  have hord : ∀ {x y}, opair x y ∈ ρ → (x ∈ κ ↔ y ∈ β) := fun {x y} hxy => by
    have := hZ.isZF
    have := hZβ.isZF
    have hx := hC.fst_mem hxy
    have hy := hC.snd_mem hxy
    have h1 := hC.up_iff (P := fun _ v => IsOrd (v 0)) (by prove_up) (c := ![⟨x, hx⟩])
      (c' := ![⟨y, hy⟩]) fun i => by fin_cases i; exact hxy
    have h2 := ((setEmb hZ.1).isOrd_iff (x := ⟨x, hx⟩)).trans
      (h1.trans ((setEmb hZβ.1).isOrd_iff (x := ⟨y, hy⟩)).symm)
    exact ⟨fun h => hZβ.mem_of_isOrd hβ (h2.1 (hκO.mem h)) hy,
      fun h => hZ.mem_of_isOrd hκO (h2.2 (hβ.mem h)) hx⟩
  -- the collapse has the height `κ`
  have h1 : β ⊆ κ := by
    have h2 : ∀ y, y ∈ β → ∀ x, opair x y ∈ ρ → y ⊆ x := fun y =>
      mem_induction (P := fun y => y ∈ β → ∀ x, opair x y ∈ ρ → y ⊆ x) (by prove_def)
        (fun y ih hy x hxy => by
          have hxO := hκO.mem ((hord hxy).2 hy)
          refine (hxO.not_mem_iff (hβ.mem hy)).1 fun hxy' => ?_
          have hxβ := hβ.trans hxy' hy
          obtain ⟨x', hx'⟩ := honto x (hordβ x hxβ)
          exact mem_irrefl x' (ih x hxy' hxβ x' hx' x' ((hC.mem_iff hx' hxy).2 hxy'))) y
    intro y hy
    obtain ⟨x, hx⟩ := honto y (hordβ y hy)
    exact (hβ.mem hy).mem_of_subset_of_mem hκO (h2 y hy x hx) ((hord hx).2 hy)
  have h2 : κ ⊆ β := by
    refine hκ.1.isCard.subset_of_leC hβ (hc.trans ?_)
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun x y => opair x y ∈ ρ) (Y ∩ κ) fun x hx =>
      (hdom x).2 (hSm.2 ⟨(mem_inter.1 hx).1, hordκ x (mem_inter.1 hx).2⟩)
    exact leC_of (F := app g) (fun x hx => (hord (hg x hx)).1 (mem_inter.1 hx).2)
      fun x x' hx hx' h => (hC.eq_iff (hg x hx) (hg x' hx')).2 h
  obtain rfl := SetModel.Subset.antisymm h1 h2
  -- the critical point
  have hlO := hβ.mem hlκ
  obtain ⟨δ, hδ, hδY⟩ : ∃ δ, δ ∈ l ∧ δ ∉ Y := by
    by_contra h; push Not at h; exact hlY h
  obtain ⟨γ, hγO, hγY, hγ⟩ := (hlO.mem hδ).exists_least (P := fun δ => δ ∉ Y) hδY
  replace hγ : γ ⊆ Y := fun ξ hξ => not_not.1 (hγ ξ hξ)
  have hγl : γ ∈ l := by
    by_contra h
    exact hδY (hγ δ ((hγO.not_mem_iff hlO).1 h δ hδ))
  have hγβ := hβ.trans hγl hlκ
  have hfix : ∀ ξ, ξ ∈ γ → opair ξ ξ ∈ ρ := fun ξ =>
    mem_induction (P := fun ξ => ξ ∈ γ → opair ξ ξ ∈ ρ) (by prove_def) (fun ξ ih hξ => by
      obtain ⟨y, hy⟩ := (hdom ξ).2 (hSm.2 ⟨hγ ξ hξ, hordκ ξ (hβ.trans hξ hγβ)⟩)
      have h3 := hC.eq_of_fix hT honto hy fun z hz => ih z hz (hγO.trans hz hξ)
      rwa [h3] at hy) ξ
  obtain ⟨γ', hγ'⟩ := honto γ (hordβ γ hγβ)
  have hγ'S := hSm.1 ((hdom γ').1 ⟨γ, hγ'⟩)
  have hγ'O := hβ.mem ((hord hγ').2 hγβ)
  have hlt : γ ∈ γ' := by
    rcases hγO.trichotomy hγ'O with h | rfl | h
    · exact h
    · exact (hγY hγ'S.1).elim
    · exact (mem_irrefl _ ((hC.eq_iff (hfix γ' h) hγ').1 rfl ▸ h)).elim
  have hdom' : dom ρ = S := ext fun x => mem_dom.trans (hdom x)
  refine ⟨ρ, γ, γ', ⟨hB, hβ, hZ, hC, honto, hdom' ▸ hdS, hfA, hγβ, hγ', hlt, hfix⟩, hγl,
    (hlO.not_mem_iff hγ'O).1 fun h => ?_, hγ, hγY, hdom'.trans hS⟩
  obtain ⟨l', hl'⟩ := (hdom l).2 (hSm.2 ⟨hl, hordκ l hlκ⟩)
  have h3 := (hC.mem_iff hl' hγ').1 h
  have h4 := (hC.eq_iff hl' (hfix l' h3)).2 rfl
  exact mem_asymm (h4 ▸ h3 : l ∈ γ) hγl

/-! ### The theory with all its models -/

/-- **Indiscernibles from a completely Jónsson cardinal.** Let `κ` be completely Jónsson, and let
`A ∈ V_κ` have no natural number as an element, contain the elements of its elements up to
hereditarily finite sets, and be uniformly definable in the levels `L_β(A)` that are models of ZF
from elements of `A`. Then some `B` is the theory of remarkable indiscernibles with the models
`Γ(B, α)` for all ordinals `α`.

The partition argument is applied at the critical point `γ` of an embedding of `L_κ(A)` whose range
is the trace of a submodel `Y ≺ V_θ`. The countably closed trace of `Y` on `V_μ` gives that `γ` has
an uncountable cofinality, and that a countable sequence `r` of relations of `Y` belongs to `Y`.
Therefore the statement that some `ξ < j(γ)` above `α` is homogeneous for `r` reflects from `γ` to
an ordinal of `Y` below `j(γ)`, which is an ordinal below `γ`. -/
theorem IsComplJonsson.exists_isEMTheory (hκ : IsComplJonsson κ) (hA : A ∈ Vs κ) (hB : IsBase A) :
    ∃ B, IsEMTheory A B := by
  obtain ⟨θ, Y, l, μ, hθ, hω, hY, hAY, hL, hl, hAY', hlμ, hμκ, hμ, hωμ, hAμ, hcl, hlY, hc⟩ :=
    hκ.exists_submodel hA
  have hκO := hκ.1.1.1.1
  obtain ⟨ρ, γ, γ', h, hγl, hγ'l, hγY, hγY', hdom⟩ := hY.exists_isCrit hB hκ.1 hA hθ hω hL hAY' hl
    (hκO.trans hlμ hμκ) hlY hc
  have hγO := h.crit_isOrd
  have hωY := hY.omega_mem hθ hω
  have hVμ := isTrans_Vs hμ.1
  have hlVμ := ord_mem_Vs hμ hlμ
  have hYμ : ∀ {f}, IsFunc f omega (Y ∩ Vs μ) → f ∈ Y := fun hf => (mem_inter.1 (hcl _ hf)).1
  refine h.exists_isEMTheory (dc_of_choice V) (fun f hf => ?_) fun r hr hrk hhom α hα => ?_
  · -- the cofinality of `γ` is uncountable
    have hfY := hYμ (hf.isFn.isFunc fun k hk => mem_inter.2 ⟨hγY _ (hf.app_mem hk),
      hVμ _ hlVμ _ ((hμ.1.mem hlμ).trans (hf.app_mem hk) hγl)⟩)
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = sUnion (ran f) := ⟨_, rfl⟩
    have hσY : σ ∈ Y := hσ ▸ hY.app_mem_of_defF hθ (F := fun f => sUnion (ran f)) (by prove_in) hfY
    have hran : ∀ x, x ∈ ran f → x ∈ γ := fun x hx => by
      obtain ⟨k, hk⟩ := mem_ran.1 hx
      exact (mem_prod.1 (hf.1 _ hk)).elim fun a ⟨b, _, hb, h1⟩ => (opair_inj.1 h1).2 ▸ hb
    have hσO : IsOrd σ := hσ ▸ isOrd_sUnion fun x hx => hγO.mem (hran x hx)
    have hσγ : σ ⊆ γ := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.1 (hσ ▸ hx)
      exact hγO.trans hxy (hran y hy)
    have h1 : σ ∈ γ := ((hσO.subset_iff hγO).1 hσγ).resolve_right fun h' => hγY' (h' ▸ hσY)
    refine ⟨succ σ, h.crit_isLim.2.2 _ h1, fun k hk => ?_⟩
    refine (hγO.mem (hf.app_mem hk)).mem_of_subset_of_mem hσO.succ (fun x hx => ?_)
      (mem_succ.2 (.inr rfl))
    exact hσ ▸ mem_sUnion.2 ⟨_, mem_ran.2 ⟨k, hf.isFn.opair_app_mem hk⟩, hx⟩
  · -- the reflection of the homogeneous ordinal
    have hE : sentences A ∈ Y := by
      have h1 := hY.app_mem_of_defF hθ (F := fun a => prod (Vs omega) (FinSeq (a ∪ omega)))
        (by prove_in) hAY
      exact h1
    have hγ'Y : γ' ∈ Y := (mem_inter.1 (hdom ▸ mem_dom.2 ⟨γ, h.crit⟩)).1
    have hQ : prod (sentences A) (FinSeq γ') ∈ Vs μ :=
      prod_mem_Vs hμ (prod_mem_Vs hμ (Vs_mem_Vs hμ hωμ) (FinSeq_mem_Vs hμ hωμ
        (union_mem_Vs hμ hAμ (ord_mem_Vs hμ hωμ))))
        (FinSeq_mem_Vs hμ hωμ (isTrans_mem_Vs hμ hγ'l hlVμ))
    have hrY := hYμ (hr.isFunc fun k hk => mem_inter.2
      ⟨(mem_inter.1 (hdom ▸ (hrk k hk).1)).1, isTrans_mem_Vs hμ (hrk k hk).2 hQ⟩)
    have hαY := hγY α hα
    obtain ⟨ξ, hξ, hξγ', hαξ, h1⟩ := hY.exists_mem (P := fun ξ => ξ ∈ γ' ∧ α ∈ ξ ∧
      ∀ k, k ∈ omega → ∀ s, s ∈ FinSeq ξ → ∀ x, x ∈ sentences A →
        (opair x (snoc s ξ) ∈ app r k ↔ opair x s ∈ app r (succ k))) (by prove_in)
      ⟨γ, isTrans_Vs hθ.1 _ (hY.1 _ hγ'Y) _ h.lt, h.lt, hα, fun k hk s hs x hx =>
        hhom k γ s x hk (by simp) hs hx⟩
    refine ⟨ξ, ?_, hαξ, fun k ξ' s x hk hξ' hs hx => ?_⟩
    · -- an ordinal of `Y` below `γ'` has an image below `γ`, which is fixed
      have h2 : ξ ∈ dom ρ := hdom ▸ mem_inter.2 ⟨hξ, isTrans_Lv A κ _ (h.cor.fst_mem h.crit) _ hξγ'⟩
      obtain ⟨y, hy⟩ := mem_dom.1 h2
      have h3 := (h.cor.mem_iff hy h.crit).1 hξγ'
      exact (h.cor.eq_iff hy (h.fix y h3)).2 rfl ▸ h3
    · rw [mem_upair, or_self] at hξ'
      subst hξ'
      exact h1 k hk s hs x hx

/-- **The sharp of `A` from a completely Jónsson cardinal**, for every set `A` of reals with
`L(A) ∩ ℝ = A`. -/
theorem exists_isSharp_of_isComplJonsson (hκ : IsComplJonsson κ) (hA : IsRealsOf A) :
    ∃ B, IsSharp A B :=
  let ⟨B, hB⟩ := hκ.exists_isEMTheory (hA.mem_Vs hκ.1.1.1 hκ.1.2.1) hA.isBase
  ⟨B, hA, hB⟩

end Larson2012
