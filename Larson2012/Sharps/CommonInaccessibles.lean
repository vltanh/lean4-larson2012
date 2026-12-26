module

public import Larson2012.Sharps.InaccessibleIndiscernibles
public import Larson2012.Sharps.LimitCollapse

/-!
# Inaccessible cardinals that are common to `V` and to the generic ultrapower

`d = ⟨δ_i : i < ω⟩` is an increasing sequence of Woodin cardinals with the supremum `λ`, and `G` is
a generic filter that contains the condition of Section 7, such that `j(λ)` is an ordinal `γ` below
an inaccessible cardinal `α`, at most the height of the tower.

* `supSeq_mem_j`: `λ < j(μ)` for every uncountable cardinal `μ`, because the elements of the
  condition are countable.
* `exists_isInaccSeq_wf`: the ordinals `j(δ_i)` are inaccessible cardinals of the ultrapower between
  `λ` and `α`, so they are inaccessible cardinals of `V`. The finite initial segments of the
  sequence `j(d)` belong to `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d α β γ μ n : V} {h : Suits none β}
  {G : Generic (towF none β h)}

/-- For an uncountable cardinal `μ` the ordinal `j(μ)` is greater than `λ`: for every `X` in the
condition the order type of `X ∩ λ` is countable. -/
theorem supSeq_mem_j (hd : IsWoodinSeq d) (hG : ctblGenSeq d ∈ G) (hμ : IsCard μ)
    (hω : omega ∈ μ) : wf G (supSeq d) ∈ (uf G).j μ := by
  have hdO := hd.isLim_supSeq.1.1
  have hU : supSeq d ⊆ sUnion (ctblGenSeq d) := by
    rw [show sUnion (ctblGenSeq d) = Vs (succ (supSeq d)) from
      stat_sUnion (exercise5_3_countable hd).to_power]
    exact fun ξ hξ => Vs_subset_succ hdO ξ (ord_subset_Vs_self hdO ξ hξ)
  have hjO : IsOrd ((uf G).j μ) :=
    (up_j_iff (P := fun M (c : Fin 1 → M) => IsOrd (c 0)) (by prove_up) (uf G) ![μ]).2 hμ.1
  have h3 : ∀ X, X ∈ ctblGenSeq d → ot (X ∩ supSeq d) ∈ μ := fun X hX => by
    have h4 : X ≼ᶜ omega := ((mem_sep (by prove_def)).1 (mem_inter.1 hX).2).2.1
    have hO : ∀ x, x ∈ X ∩ supSeq d → IsOrd x := fun x hx => hdO.mem (mem_inter.1 hx).2
    have h5 : ot (X ∩ supSeq d) ≼ᶜ omega :=
      (ot_leC hO).trans ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h4)
    exact (hμ.mem_iff (isOrd_ot hO)).2 fun h6 => hμ.2 _ hω (h6.trans h5)
  have h7 := j_wf_iff_onLevel (β := μ) hG hdO hU
  have h8 : wf G (supSeq d) ⊆ (uf G).j μ := by
    refine h7.2.2.2 ?_
    rw [show sep (ctblGenSeq d) (fun X => ot (X ∩ supSeq d) ⊆ μ) = ctblGenSeq d from
      SetModel.ext fun X => ⟨fun hX => ((mem_sep (by prove_def)).1 hX).1,
        fun hX => (mem_sep (by prove_def)).2 ⟨hX, hμ.1.1 _ (h3 X hX)⟩⟩]
    exact ⟨hG, rfl⟩
  refine (((isOrd_wf hdO).1.subset_iff hjO).1 h8).resolve_right fun h0 => ?_
  have h10 := h7.2.1.1 h0.symm
  obtain ⟨X, hX⟩ := OnLevel.exists_mem h10 h10
  obtain ⟨h11, h12⟩ := (mem_sep (by prove_def)).1 hX.1
  have h13 := h3 X h11
  rw [← h12] at h13
  exact mem_irrefl _ h13

/-- **Common inaccessible cardinals.** Suppose that `j(λ)` is an ordinal `γ < α`. For each `n < ω`
the restriction of the sequence `j(d)` to `n + 1` is an increasing sequence of inaccessible
cardinals of the ultrapower. It belongs to `V`, and its values are inaccessible cardinals of `V`
between `λ` and `γ`. -/
theorem exists_isInaccSeq_wf (hd : IsWoodinSeq d) (hα : IsInacc α) (hαβ : α ⊆ β)
    (hdα : supSeq d ∈ α) (hG : ctblGenSeq d ∈ G) (hγ : γ ∈ α) (hj : (uf G).j (supSeq d) = wf G γ)
    (hn : n ∈ (omega : V)) : ∃ t κ, t ∈ FinSeq γ ∧ κ ∈ γ ∧ IsInaccSeq t n κ ∧
      IsInaccSeq (wf G t) (wf G n) (wf G κ) ∧ supSeq d ∈ κ ∧ ∀ i, i ∈ n → supSeq d ∈ app t i := by
  have hαO := hα.1.1.1
  have hVV := Vs_mono hαO h.lim.1 hαβ
  have hγα := ord_mem_Vs hα.1.1 hγ
  have := hα.isZFC_Vs
  let ε := wfEmbOf G hαO hαβ
  obtain ⟨D, hD⟩ : ∃ D, D = (uf G).j d := ⟨_, rfl⟩
  -- the sequence `j(d)` in the ultrapower
  have h1 : ∀ i, i ∈ (omega : (uf G).Ult) → IsInacc (app D i) ∧ app D i ∈ app D (succ i) ∧
      app D i ∈ wf G γ := by
    rw [hD, ← hj]
    refine (up_j_iff (P := fun M (c : Fin 2 → M) => ∀ i, i ∈ (omega : M) → IsInacc (app (c 0) i) ∧
      app (c 0) i ∈ app (c 0) (succ i) ∧ app (c 0) i ∈ c 1) (by unfold IsInacc; prove_up) (uf G)
        ![d, supSeq d]).2 fun i hi => ⟨isInacc_woodinSeq hd hi, hd.2.2 i hi, hd.isLim_supSeq.2 i hi⟩
  have hω : ∀ i, i ∈ (omega : V) → wf G i ∈ (omega : (uf G).Ult) ∧
      app D (wf G i) = (uf G).j (app d i) := fun i hi => by
    have h2 : (uf G).j i = wf G i := j_eq_wf_of_mem_Vs_omega (ord_mem_Vs isLim_omega hi)
    rw [← h2, hD]
    exact ⟨(up_j_iff (P := fun M (c : Fin 1 → M) => c 0 ∈ (omega : M)) (by prove_up) (uf G)
      ![i]).2 hi, (up_j_iff (P := fun M (c : Fin 3 → M) => app (c 0) (c 1) = c 2) (by prove_up)
        (uf G) ![d, i, app d i]).2 rfl⟩
  have h2 := isInaccSeq_lam (fun i hi => (h1 i hi).1) (fun i hi => (h1 i hi).2.1) (hω n hn).1
  -- its restriction belongs to `V`
  obtain ⟨κ, hκ, h3⟩ := (mem_wf (hVV _ hγα)).1 (h1 _ (hω n hn).1).2.2
  have h4 : lam (wf G n) (app D) ∈ ε (FinSeq ⟨γ, hγα⟩) := by
    rw [ε.map_FinSeq]
    exact mem_FinSeq.2 ⟨_, (hω n hn).1, (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact (h1 i (mem_omega_subset (hω n hn).1 _ hi)).2.2⟩
  obtain ⟨t, ht, h5⟩ := ε.mem_map.1 h4
  have hκV := isTrans_Vs hαO _ hγα _ hκ
  have hnV : n ∈ Vs α := ord_mem_Vs hα.1.1 (hαO.trans hn hα.2.1)
  have h6 : wf G (t : V) = lam (wf G n) (app D) := h5.symm
  have h7 : IsInaccSeq (wf G t) (wf G n) (wf G κ) := by rw [h6, ← h3]; exact h2
  have h8 : IsInaccSeq (t : V) n κ := (full_setEmb_Vs hα.1.1).isInaccSeq_map
    (t := t) (N := ⟨n, hnV⟩) (κ := ⟨κ, hκV⟩) (ε.isInaccSeq_of_map h7)
  have h9 : (t : V) ∈ FinSeq γ := by
    have h9 := (setEmb (isTrans_Vs hαO)).mem_iff.2 ht
    rwa [(setEmb (isTrans_Vs hαO)).map_FinSeq] at h9
  -- the values are above `λ`
  have h10 : ∀ i x, i ∈ (omega : V) → x ∈ Vs α → app D (wf G i) = wf G x → supSeq d ∈ x :=
    fun i x hi hx h10 => by
      have h11 := supSeq_mem_j hd hG (isInacc_woodinSeq hd hi).1.isCard
        (isInacc_woodinSeq hd hi).2.1
      rwa [← (hω i hi).2, h10, wf_mem_wf_iff (hVV _ (ord_mem_Vs hα.1.1 hdα)) (hVV _ hx)] at h11
  refine ⟨t, κ, h9, hκ, h8, h7, h10 n κ hn hκV h3, fun i hi => ?_⟩
  have hxV : app (t : V) i ∈ Vs α := isTrans_Vs hαO _ hκV _ (h8.2.1.1.app_mem hi)
  refine h10 i _ (mem_omega_subset hn _ hi) hxV ?_
  have h11 : ε (app t ⟨i, isTrans_Vs hαO _ hnV _ hi⟩) = app (wf G t) (wf G i) := ε.map_app _ _
  have h12 : wf G i ∈ wf G n := (mem_wf (hVV _ hnV)).2 ⟨i, hi, rfl⟩
  rw [h6, app_lam h12] at h11
  rw [← h11]
  exact congrArg (wf G) ((setEmb (isTrans_Vs hαO)).map_app t ⟨i, isTrans_Vs hαO _ hnV _ hi⟩)

end Larson2012
