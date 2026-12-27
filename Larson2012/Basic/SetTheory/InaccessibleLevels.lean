module

public import Larson2012.Basic.SetTheory.ConstructibleFragment
public import SetModel.StationaryTower.HullPair
public import SetModel.Determinacy.MartinSteelInV

/-!
# Inaccessible cardinals in transitive sets and classes

* `IsInacc.exists_isZFC_level`: for an inaccessible cardinal `κ` there are arbitrarily large limit
  ordinals `Θ < κ` such that `V_Θ` is an elementary submodel of `V_κ` and thus a model of ZFC.
* `EndEmb.isInacc_of_map`: an inaccessible cardinal is inaccessible in every transitive class that
  contains it and satisfies ZFC.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V]

/-- A transitive set that is an elementary subset satisfies the same formulas. -/
theorem TV.rIn_iff_of_isTrans [IsZF V] {H T : V} (h : TV H T) (hH : IsTrans H) (hT : IsTrans T)
    {k : ℕ} (φ : L.BoundedFormula Empty k) {c : Fin k → V} (hc : ∀ i, c i ∈ H) :
    RIn H φ c ↔ RIn T φ c := by
  have h1 : ∀ x, x ∈ H → col H x = x := fun x hx => col_eq_self hH (Subset.refl _) (hH x hx)
  have h2 : clp H = H := ext fun z => mem_clp.trans
    ⟨fun ⟨x, hx, hz⟩ => by rwa [hz, h1 x hx], fun hz => ⟨z, hz, (h1 z hz).symm⟩⟩
  have h3 := h.rIn hT φ hc
  rwa [h2, show (fun i => col H (c i)) = c from funext fun i => h1 _ (hc i)] at h3

/-- A finite subset of `V_C`, for a limit ordinal `C`, is a subset of `V_ξ` for some `ξ < C`. -/
theorem exists_subset_Vs_of_fins [IsZF V] {C t : V} (hC : IsLim C)
    (ht : t ∈ fins (Vs C)) : ∃ ξ, ξ ∈ C ∧ t ⊆ Vs ξ := by
  refine fins_induction (P := fun t => ∃ ξ, ξ ∈ C ∧ t ⊆ Vs ξ) ?_ (fun s x _ hx ih => ?_) ht
  · obtain ⟨ξ, hξ⟩ := hC.2.1
    exact ⟨ξ, hξ, fun z hz => (notMem_empty z hz).elim⟩
  · obtain ⟨ξ, hξ, h⟩ := ih
    have hx := (mem_Vs hC.1).1 hx
    have hO := hC.1.union_mem hξ (hC.2.2 _ hx)
    refine ⟨_, hO, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact Vs_mono (hC.1.mem hξ) (hC.1.mem hO) (fun w hw => mem_union.2 (.inl hw)) z (h z hz)
    · obtain rfl : z = x := by simpa using hz
      exact (mem_Vs (hC.1.mem hO)).2 (mem_union.2 (.inr (mem_succ.2 (.inr rfl))))

/-- A finite sequence of elements of `V_C`, for a limit ordinal `C`, is a sequence of elements of
`V_ξ` for some `ξ < C`. -/
theorem exists_Vs_of_FinSeq [IsZF V] {C s : V} (hC : IsLim C) (hs : s ∈ FinSeq (Vs C)) :
    ∃ ξ, ξ ∈ C ∧ s ∈ FinSeq (Vs ξ) := by
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hs
  obtain ⟨ξ, hξ, h2⟩ := exists_subset_Vs_of_fins hC (ran_mem_fins hn h1)
  exact ⟨ξ, hξ, mem_FinSeq.2 ⟨n, hn, h1.isFn.isFunc fun i hi =>
    h2 _ (mem_ran.2 ⟨i, h1.opair_app_mem hi⟩)⟩⟩

variable [IsZFC V]

/-- Below an inaccessible cardinal `κ` there are arbitrarily large limit ordinals `Θ` such that
`V_Θ` is a model of ZFC. The argument finds elementary submodels `V_Θ` of `V_κ`. -/
theorem IsInacc.exists_isZFC_level {κ ξ : V} (hκ : IsInacc κ) (hξ : ξ ∈ κ) :
    ∃ Θ, Θ ∈ κ ∧ ξ ∈ Θ ∧ IsLim Θ ∧ IsZFC (setSub (Vs Θ)) := by
  have hl := hκ.isLim
  have hs := hκ.smallCard
  obtain ⟨f, hf, h1⟩ := exists_closedSeq_TV (T := Vs κ) (nonempty_iff.2 ⟨_, ord_mem_Vs hl hξ⟩)
  have hrk : ∀ x, x ∈ κ → bigU (FinSeq (Vs x)) (fun s => succ (rk (app f s))) ∈ κ := fun x hx => by
    have hsz : SizeLt (FinSeq (Vs x)) κ := hκ.sizeLt_of_mem
      (FinSeq_mem_Vs hl hκ.2.1 (Vs_mem_Vs hl hx))
    exact hs.sup_mem (F := fun s => rk (app f s)) hsz (by prove_def) fun s hs' =>
      (mem_Vs hl.1).1 (hf.app_mem (FinSeq_mono (Vs_mono (hl.1.mem hx) hl.1 (hl.1.1 x hx)) _ hs'))
  obtain ⟨Θ, hΘ, hΘl, hΘc⟩ := hκ.exists_closed_lim
    (θ := fun x => bigU (FinSeq (Vs x)) (fun s => succ (rk (app f s))) ∪ succ ξ) (by prove_def)
    fun x hx => hl.1.union_mem (hrk x hx) (hl.2.2 _ hξ)
  have hsub := Vs_mono hΘl.1 hl.1 (hl.1.1 _ hΘ)
  have hξΘ : ξ ∈ Θ := hΘl.1.1 _ (hΘc _ (empty_mem_lim hΘl)) _
    (mem_union.2 (.inr (mem_succ.2 (.inr rfl))))
  have h2 := h1 (Vs Θ) hsub fun s hs' => by
    obtain ⟨x, hx, hsx⟩ := exists_Vs_of_FinSeq hΘl hs'
    refine (mem_Vs hΘl.1).2 (hΘl.1.1 _ (hΘc x hx) _ (mem_union.2 (.inl ?_)))
    exact (mem_bigU (by prove_def)).2 ⟨s, hsx, mem_succ.2 (.inr rfl)⟩
  have := hκ.isZFC_Vs
  let e : setSub (Vs Θ) ↪ₑ[L] setSub (Vs κ) := elemOf (fun x => ⟨x, hsub _ x.property⟩)
    fun n φ c => by
      rw [← SetModel.rIn_iff, ← SetModel.rIn_iff]
      exact (h2.rIn_iff_of_isTrans (isTrans_Vs hΘl.1) (isTrans_Vs hl.1) φ fun i =>
        (c i).property).symm
  refine ⟨Θ, hΘ, hξΘ, hΘl, ?_⟩
  have : setSub (Vs Θ) ⊨ ZFC := (e.theory_model_iff ZFC).2 models_ZFC
  infer_instance

/-- An ordinal that is an inaccessible cardinal in a larger model is one in every transitive class
that satisfies ZFC. -/
theorem EndEmb.isInacc_of_map {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZF U] (e : EndEmb W U) {δ : W} (hδ : IsInacc (e δ)) : IsInacc δ := by
  refine ⟨⟨e.isLim_iff.1 hδ.1.1, fun ξ hξ f hf => ?_⟩,
    e.mem_iff.1 (by rw [e.map_omega]; exact hδ.2.1), fun ξ hξ => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := hδ.1.2 (e ξ) (e.mem_iff.2 hξ) (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun η hη => e.mem_iff.1 (by rw [e.map_app]; exact h1 _ (e.mem_iff.2 hη))⟩
  · obtain ⟨c, hc, h2, h3⟩ := exists_card (power ξ)
    rcases hc.1.mem_or_subset (e.isOrd_iff.1 hδ.1.1.1) with h5 | h5
    · exact ⟨c, h5, h2⟩
    · obtain ⟨β, hβ, h6⟩ := hδ.2.2 (e ξ) (e.mem_iff.2 hξ)
      have h7 : e (power ξ) ⊆ power (e ξ) := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hx
        exact mem_power.2 (e.subset_iff.2 (mem_power.1 hy))
      exact (hδ.1.isCard.2 β hβ
        ((e.leC ((leC_of_subset h5).trans h3)).trans ((leC_of_subset h7).trans h6))).elim

end SetModel
