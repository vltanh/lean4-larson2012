module

public import Larson2012.Sharps.InaccessibleIndiscernibles
public import Larson2012.Sharps.LimitCollapse

/-!
# Inaccessible cardinals that are common to `V` and to the generic ultrapower

`d = ⟨δ_i : i < ω⟩` is an increasing sequence of Woodin cardinals with the supremum `λ`, and `G` is
a generic filter whose traces on the towers `ℚ_{<δ_i}` are generic, such that `j(λ)` is an ordinal
`γ` below an inaccessible cardinal `α`, at most the height of the tower.

* `supSeq_mem_j`: `λ < j(μ)` for every inaccessible cardinal `μ`.
* `exists_isInaccSeq_wf`: the ordinals `j(δ_i)` are inaccessible cardinals of the ultrapower between
  `λ` and `α`, so they are inaccessible cardinals of `V`. The finite initial segments of the
  sequence `j(d)` belong to `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d α β γ μ n : V} {h : Suits none β}
  {G : Generic (towF none β h)} {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
  {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
  {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}

/-- For an inaccessible cardinal `μ` the ordinal `j(μ)` is greater than `λ`. The filter `G`
contains conditions of the towers `ℚ_{<δ_i}`, whose elements are countable, so that `ξ ≤ j(ω₁)` for
every `ξ < λ`. -/
theorem supSeq_mem_j (hd : IsWoodinSeq d) (hdβ : supSeq d ∈ β) (hN : IsLimModel G h' G' N jN k)
    (hμ : IsInacc μ) : wf G (supSeq d) ∈ (uf G).j μ := by
  have hdO := hd.isLim_supSeq.1.1
  have hjO : ∀ {ζ : V}, IsOrd ζ → IsOrd ((uf G).j ζ) := fun {ζ} hζ =>
    (up_j_iff (P := fun M (c : Fin 1 → M) => IsOrd (c 0)) (by prove_up) (uf G) ![ζ]).2 hζ
  have hc : IsCard (csucc (omega : V)) := isCard_csucc _
  have hω : omega ∈ csucc (omega : V) := mem_csucc.2 ⟨isOrd_omega, .refl _⟩
  have h1 : wf G (supSeq d) ⊆ (uf G).j (csucc omega) := fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_wf (ord_mem_Vs h.lim hdβ)).1 hz
    obtain ⟨i, hi, hξi⟩ := hd.mem_supSeq.1 hξ
    have hL := isLim_woodinSeq hd hi
    have hξO : IsOrd (succ ξ) := (hdO.mem hξ).succ
    obtain ⟨a, ha, h2⟩ := gen_exists_subset (G' i hi) (ord_mem_Vs hL (hL.2.2 _ hξi))
    have h3 := mem_tow_some.1 ((G' i hi).mem_P ha)
    have h4 : ∀ X, X ∈ a → ot (X ∩ succ ξ) ⊆ csucc omega := fun X hX => by
      have hO : ∀ x, x ∈ X ∩ succ ξ → IsOrd x := fun x hx => hξO.mem (mem_inter.1 hx).2
      exact hc.1.1 _ (mem_csucc.2 ⟨isOrd_ot hO, (ot_leC hO).trans
        ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (h3.2.2 X hX).1)⟩)
    have h5 : a ∈ G := ((hN.trace i hi a).1 ha).1
    refine (j_wf_iff_onLevel (β := csucc omega) h5 hξO h2).2.2.2 ?_ _ ((mem_wf
      (ord_mem_Vs h.lim (h.lim.2.2 _ (h.lim.1.trans hξ hdβ)))).2 ⟨ξ, mem_succ.2 (.inr rfl), rfl⟩)
    rw [show sep a (fun X => ot (X ∩ succ ξ) ⊆ csucc omega) = a from SetModel.ext fun X =>
      ⟨fun hX => ((mem_sep (by prove_def)).1 hX).1, fun hX => (mem_sep (by prove_def)).2
        ⟨hX, h4 X hX⟩⟩]
    exact ⟨h5, rfl⟩
  exact (isOrd_wf hdO).1.mem_of_subset_of_mem (hjO hμ.1.1.1) h1
    (j_mem_j_iff.2 (csucc_mem_of_isInacc hμ hμ.2.1))

/-- **Common inaccessible cardinals.** Suppose that `j(λ)` is an ordinal `γ < α`. For each `n < ω`
the restriction of the sequence `j(d)` to `n + 1` is an increasing sequence of inaccessible
cardinals of the ultrapower. It belongs to `V`, and its values are inaccessible cardinals of `V`
between `λ` and `γ`. -/
theorem exists_isInaccSeq_wf (hd : IsWoodinSeq d) (hα : IsInacc α) (hαβ : α ⊆ β)
    (hdα : supSeq d ∈ α) (hN : IsLimModel G h' G' N jN k) (hγ : γ ∈ α)
    (hj : (uf G).j (supSeq d) = wf G γ) (hn : n ∈ (omega : V)) :
    ∃ t κ, t ∈ FinSeq γ ∧ κ ∈ γ ∧ IsInaccSeq t n κ ∧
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
      have h11 := supSeq_mem_j hd (hαβ _ hdα) hN (isInacc_woodinSeq hd hi)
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
