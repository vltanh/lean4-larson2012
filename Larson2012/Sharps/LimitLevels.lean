module

public import Larson2012.CompletelyJonsson.EmbeddingBound
public import Larson2012.Sharps.LimitCollapse
public import Larson2012.Wellfoundedness.CollapsedLevels

/-!
# Levels of the limit model inside the ultrapower

`N` is the limit model of Section 7, `m : N → Ult(V, G)` its embedding in the ultrapower, and `α` an
inaccessible cardinal above `λ`, at most the height of the tower of `G`.

* `exists_cl_fn`: for a set `S ∈ V_α` of functions, the map `f ↦ [f]_G` on `S` belongs to
  `Ult(V, G)`.
* `IsLimModel.exists_range_level`: for `Θ < α` the image under `m` of the level `V_{j(Θ)}` of `N`
  belongs to `Ult(V, G)`.
* `IsLimModel.exists_level_emb`: thus this level is isomorphic to a transitive set of `Ult(V, G)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {α β : V}

/-- For an inaccessible `α` and a set `S ∈ V_α`, the ultrapower contains a function that maps each
function `f ∈ S` with domain in `G` to its class: `[f]_G = j(f)(j[⋃ dom f])`, and the restriction of
`j` to a level of `V` belongs to the ultrapower. -/
theorem exists_cl_fn (hα : IsInacc α) (hαβ : α ⊆ β) {h : Suits none β}
    (G : Generic (towF none β h)) {S : V} (hS : S ∈ Vs α) :
    ∃ F : (uf G).Ult, ∀ f a, f ∈ S → a ∈ G → IsFn f a → app F (wf G f) = cl G f := by
  have hαO := hα.1.1.1
  have := hα.isZFC_Vs
  let ε := wfEmbOf G hαO hαβ
  have hVV := Vs_mono hαO h.lim.1 hαβ
  obtain ⟨g, -, hg⟩ := exists_j_restrict (G := G) (hVV _ (tc_singleton_mem_Vs hα.1.1 hS))
  have hT := isTrans_tc (upair S S)
  have hST : S ∈ tc (upair S S) := self_mem_tc_singleton S
  refine ⟨lam (wf G S) fun w => app (app g w) (repl (sUnion (dom w)) (app g)),
    fun f a hf ha hfa => ?_⟩
  have hfV := isTrans_Vs hαO _ hS _ hf
  have hfT := hT _ hST _ hf
  have hU : ∀ x, x ∈ sUnion a → x ∈ tc (upair S S) := fun x hx => by
    obtain ⟨Y, hY, hx⟩ := mem_sUnion.1 hx
    have h1 := hT _ hfT _ (hfa.opair_app_mem hY)
    exact hT _ (hT _ (hT _ h1 (upair Y Y) (by simp [opair])) Y (by simp)) _ hx
  have h1 : sUnion (dom (wf G f)) = wf G (sUnion a) := by
    have h2 := ε.map_sUnion (dom ⟨f, hfV⟩)
    rw [ε.map_dom] at h2
    have h3 : ((sUnion (dom (⟨f, hfV⟩ : setSub (Vs α))) : setSub (Vs α)) : V) = sUnion a := by
      have h4 := (setEmb (isTrans_Vs hαO)).map_sUnion (dom (⟨f, hfV⟩ : setSub (Vs α)))
      rw [(setEmb (isTrans_Vs hαO)).map_dom] at h4
      exact h4.trans (congrArg sUnion hfa.dom_eq)
    rw [← h3]
    exact h2.symm
  have haV : sUnion a ∈ Vs β := isTrans_mem_Vs h.lim hU (tc_singleton_mem_Vs h.lim (hVV _ hS))
  rw [app_lam ((mem_wf (hVV _ hS)).2 ⟨f, hf, rfl⟩), hg f hfT, remark1_12_form G ha hfa, h1]
  refine congrArg _ (SetModel.ext fun z => ?_)
  rw [mem_repl (by prove_def), mem_im haV]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_wf haV).1 hw
    exact ⟨x, hx, hg x (hU x hx)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨wf G x, (mem_wf haV).2 ⟨x, hx, rfl⟩, (hg x (hU x hx)).symm⟩

namespace IsLimModel

variable {d Θ : V} {h : Suits none β} {G : Generic (towF none β h)}
  {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
  {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
  {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}

/-- The embedding of `N` in the ultrapower commutes with the embeddings of `V`. -/
theorem emb_jN (hN : IsLimModel G h' G' N jN k) {m : N ↪ₑ[L] (uf G).Ult}
    (hm : ∀ i hi f b, b ∈ G' i hi → IsFn f b → m (k i hi (cl (G' i hi) f)) = cl G f) (x : V) :
    m (jN x) = (uf G).j x := by
  obtain ⟨a, ha⟩ := (G' ∅ empty_mem_omega).exists_mem
  rw [← hN.comm ∅ empty_mem_omega, ← cl_const ha x, hm ∅ empty_mem_omega _ a ha (isFn_lam a),
    cl_const ((hN.trace _ _ _).1 ha).1 x]

theorem _root_.Larson2012.emb_mem_iff {N M : Type u} [L.Structure N] [L.Structure M] [IsZF N]
    [IsZF M] (m : N ↪ₑ[L] M) {x y : N} : m x ∈ m y ↔ x ∈ y :=
  UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) m ![x, y]

/-- For `Θ < α` the image under `m` of the level `V_{j(Θ)}` of the limit model belongs to the
ultrapower: its elements are the classes of the functions with values in `V_Θ` and domain in one of
the filters `G_i`. -/
theorem exists_range_level [IsZF N] (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    {m : N ↪ₑ[L] (uf G).Ult}
    (hm : ∀ i hi f b, b ∈ G' i hi → IsFn f b → m (k i hi (cl (G' i hi) f)) = cl G f)
    (hα : IsInacc α) (hαβ : α ⊆ β) (hdα : supSeq d ∈ α) (hΘ : Θ ∈ α) :
    ∃ A : (uf G).Ult, ∀ w, w ∈ A ↔ ∃ x, x ∈ jN (Vs Θ) ∧ w = m x := by
  have hαO := hα.1.1.1
  have hVV := Vs_mono hαO h.lim.1 hαβ
  have hdO := hαO.mem hdα
  have hΘO := hαO.mem hΘ
  have hi' : ∀ i, i ∈ (omega : V) → tow (some omega) (app d i) ⊆ Vs (supSeq d) := fun i hi b hb =>
    Vs_mono (isOrd_woodinSeq hd hi) hdO (woodinSeq_subset_supSeq hd hi) _ (mem_tow_some.1 hb).1
  let S : V := bigU omega fun i => fnS (tow (some omega) (app d i)) (Vs (succ Θ))
  have hS : ∀ f, f ∈ S ↔ ∃ i, i ∈ (omega : V) ∧
      f ∈ fnS (tow (some omega) (app d i)) (Vs (succ Θ)) := fun f => mem_bigU (by prove_def)
  have hSV : S ∈ Vs α := by
    refine isTrans_mem_Vs hα.1.1 (fun f hf => ?_) (power_mem_Vs hα.1.1 (prod_mem_Vs hα.1.1
      (Vs_mem_Vs hα.1.1 hdα) (Vs_mem_Vs hα.1.1 (hα.1.1.2.2 _ hΘ))))
    obtain ⟨i, hi, hf⟩ := (hS f).1 hf
    obtain ⟨h1, h2, h3⟩ := mem_fnS.1 hf
    exact mem_power.2 fun p hp => by
      obtain ⟨Y, hY, rfl⟩ := h2.mem_iff.1 hp
      exact opair_mem_prod.2 ⟨isTrans_Vs hdO _ (hi' i hi _ h1) _ hY, h3 Y hY⟩
  obtain ⟨F, hF⟩ := exists_cl_fn hα hαβ G hSV
  obtain ⟨v, hv⟩ := lemma1_11_4 G (hαβ _ hdα)
  have := hα.isZFC_Vs
  have hdom : ∀ f, f ∈ S → dom (wf G f) = wf G (dom f) := fun f hf => by
    have hfV := isTrans_Vs hαO _ hSV _ hf
    have h1 := (wfEmbOf G hαO hαβ).map_dom ⟨f, hfV⟩
    refine h1.symm.trans (congrArg (wf G) ?_)
    exact (setEmb (isTrans_Vs hαO)).map_dom ⟨f, hfV⟩
  have hdV : ∀ f, f ∈ S → dom f ∈ Vs (supSeq d) := fun f hf => by
    obtain ⟨i, hi, hf⟩ := (hS f).1 hf
    exact hi' i hi _ (mem_fnS.1 hf).1
  have hdG : ∀ f, f ∈ S → (dom (wf G f) ∈ v ↔ dom f ∈ G) := fun f hf => by
    rw [hdom f hf, hv]
    constructor
    · rintro ⟨b, hb, hbV, h1⟩
      rwa [(wf_eq_wf_iff (hVV _ (Vs_mono hdO hαO (hαO.1 _ hdα) _ (hdV f hf)))
        (hVV _ (Vs_mono hdO hαO (hαO.1 _ hdα) _ hbV))).1 h1]
    · exact fun h1 => ⟨_, h1, hdV f hf, rfl⟩
  refine ⟨sep (repl (sep (wf G S) fun w => dom w ∈ v) (app F)) fun y => y ∈ (uf G).j (Vs Θ),
    fun w => ?_⟩
  rw [mem_sep (by prove_def), mem_repl (by prove_def), ← hN.emb_jN hm]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h2⟩
    obtain ⟨hy, h1⟩ := (mem_sep (by prove_def)).1 hy
    obtain ⟨f, hf, rfl⟩ := (mem_wf (hVV _ hSV)).1 hy
    obtain ⟨i, hi, hfi⟩ := (hS f).1 hf
    have h3 := (hdG f hf).1 h1
    have h4 := mem_fnS.1 hfi
    have h5 : dom f ∈ G' i hi := (hN.trace i hi _).2 ⟨h3, h4.1⟩
    rw [hF f _ hf h3 h4.2.1, ← hm i hi f _ h5 h4.2.1] at h2 ⊢
    exact ⟨_, (emb_mem_iff m).1 h2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, (emb_mem_iff m).2 hx⟩
    obtain ⟨i, hi, y, rfl⟩ := hN.surj x
    obtain ⟨f, rfl⟩ := (uf (G' i hi)).cls_surjective y
    obtain ⟨a, ha⟩ := (G' i hi).exists_mem
    have hd' : dom (lam a fun _ => Vs Θ) = a := (isFn_lam _).dom_eq
    have hcF : IsFn (lam a fun _ => Vs Θ) (dom (lam a fun _ => Vs Θ)) := by
      rw [hd']; exact isFn_lam a
    have hΘV : Vs Θ ∈ Vs (succ Θ) := by rw [Vs_succ hΘO]; exact mem_power.2 (Subset.refl _)
    rw [← hN.comm i hi, emb_mem_iff (k i hi), ← cl_const ha,
      cl_eq_cls ha (isFn_lam a (F := fun _ => Vs Θ))] at hx
    obtain ⟨f₂, h1, h2⟩ := exists_fnS_of_mem (isTrans_Vs hΘO.succ) ⟨_, hΘV⟩
      (f := fncOf (G' i hi) ha (isFn_lam a (F := fun _ => Vs Θ))) (mem_fnS.2
        ⟨hd'.symm ▸ (G' i hi).mem_P ha, hcF, fun Y hY => by
          have hY : Y ∈ dom (lam a fun _ => Vs Θ) := hY
          rw [hd'] at hY
          exact (app_lam (F := fun _ => Vs Θ) hY).symm ▸ hΘV⟩) hx
    have h3 : dom f₂.val ∈ G' i hi := by rw [f₂.isFn.dom_eq]; exact f₂.dm_mem
    have h4 : IsFn f₂.val (dom f₂.val) := by rw [f₂.isFn.dom_eq]; exact f₂.isFn
    have h5 : f₂.val ∈ S := (hS _).2 ⟨i, hi, h1⟩
    have h6 := ((hN.trace i hi _).1 h3).1
    refine ⟨wf G f₂.val, (mem_sep (by prove_def)).2
      ⟨(mem_wf (hVV _ hSV)).2 ⟨_, h5, rfl⟩, (hdG _ h5).2 h6⟩, ?_⟩
    rw [hF _ _ h5 h6 h4, ← hm i hi _ _ h3 h4, ← h2]
    exact congrArg (fun u => m (k i hi u)) (cl_eq_cls h3 h4).symm

/-- **A level of the limit model in the ultrapower.** For `Θ < α` such that `V_{j(Θ)}` is a model of
ZF in the limit model `N`, this level of `N` is isomorphic to a transitive part of `Ult(V, G)`. The
isomorphism `E` is the collapse of the image of the level under the embedding of `N` in
`Ult(V, G)`. It identifies `j(x)` with `x` for `x ∈ V_ω`, its values belong to the level `V_{j(Θ)}`
of `Ult(V, G)`, and every ordinal below `Θ` is a value of `E`, because `β ≤ E(j(β))`. -/
theorem exists_level_emb [IsZF N] (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    {m : N ↪ₑ[L] (uf G).Ult}
    (hm : ∀ i hi f b, b ∈ G' i hi → IsFn f b → m (k i hi (cl (G' i hi) f)) = cl G f)
    (hα : IsInacc α) (hαβ : α ⊆ β) (hdα : supSeq d ∈ α) (hΘ : Θ ∈ α) (hΘl : IsLim Θ)
    (hΘω : omega ∈ Θ) [IsZF (setSub (jN (Vs Θ)))] :
    ∃ E : EndEmb (setSub (jN (Vs Θ))) (uf G).Ult,
      (∀ x, x ∈ Vs (omega : V) → ∀ hx, E ⟨jN x, hx⟩ = wf G x) ∧
      (∀ x, E x ∈ Vs ((uf G).j Θ)) ∧ ∀ ξ, ξ ∈ Θ → ∃ x, E x = wf G ξ := by
  have hjj : ∀ x y, jN x ∈ jN y ↔ x ∈ y := fun x y => emb_mem_iff jN
  have hαO := hα.1.1.1
  have hVV := Vs_mono hαO h.lim.1 hαβ
  have hVΘ := isTrans_Vs hΘl.1
  have hT : IsTrans (jN (Vs Θ)) :=
    (UP.map_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) jN ![Vs Θ]).2 hVΘ
  obtain ⟨A, hA⟩ := hN.exists_range_level hd hm hα hαβ hdα hΘ
  let i : setSub (jN (Vs Θ)) → (uf G).Ult := fun x => m x
  have hcov : IsCov i A := by
    refine ⟨fun w hw => ?_, fun y z hy hz => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hA w).1 hw
      exact ⟨⟨x, hx⟩, rfl⟩
    · exact (hA _).2 ⟨z, z.property, rfl⟩
  have hiA : ∀ x, i x ∈ A := fun x => (hA _).2 ⟨x, x.property, rfl⟩
  obtain ⟨E, hE⟩ := exists_covered_collapse (i := i)
    (fun x y => (emb_mem_iff m).trans coe_mem_coe) (fun x y hxy => Subtype.ext (m.injective hxy))
    fun x => ⟨A, hcov, hiA x⟩
  replace hE : ∀ x, E x = col A (m x) := fun x => hE x A hcov (hiA x)
  have hjΘ : IsOrd ((uf G).j Θ) :=
    (up_j_iff (P := fun M (c : Fin 1 → M) => IsOrd (c 0)) (by prove_up) (uf G) ![Θ]).2 hΘl.1
  refine ⟨E, fun x hx hx' => ?_, fun x => ?_, ?_⟩
  · have h4 : ∀ y, y ∈ Vs (omega : V) → m (jN y) = wf G y := fun y hy => by
      rw [hN.emb_jN hm, j_eq_wf_of_mem_Vs_omega hy]
    have hωV : Vs (omega : V) ∈ Vs β := Vs_mem_Vs h.lim h.omega_mem
    have h5 : wf G (Vs (omega : V)) ⊆ A := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (mem_wf hωV).1 hz
      exact (hA _).2 ⟨jN y, (hjj _ _).2 (Vs_mono isOrd_omega hΘl.1 (hΘl.1.1 _ hΘω) y hy),
        (h4 y hy).symm⟩
    rw [hE, h4 x hx]
    exact col_eq_self (isTrans_wf hωV (isTrans_Vs isOrd_omega)) h5
      ((wf_subset_wf_iff (h.mem_Vs_of_mem hx hωV) hωV).2 (isTrans_Vs isOrd_omega x hx))
  · rw [hE, mem_Vs hjΘ]
    have h1 : m x ∈ Vs ((uf G).j Θ) := by
      rw [← j_Vs, ← hN.emb_jN hm]; exact (emb_mem_iff m).2 x.property
    exact (isOrd_rk _).mem_of_subset_of_mem hjΘ (rk_col_subset A (m x)) ((mem_Vs hjΘ).1 h1)
  · have hΘV := hVV _ (ord_mem_Vs hα.1.1 hΘ)
    obtain ⟨g, -, hg⟩ := exists_j_restrict (G := G) hΘV
    have hmem : ∀ ξ, ξ ∈ Θ → jN ξ ∈ jN (Vs Θ) := fun ξ hξ => (hjj _ _).2 (ord_mem_Vs hΘl hξ)
    have hEj : ∀ ξ (hξ : ξ ∈ Θ), E ⟨_, hmem ξ hξ⟩ = col A (app g (wf G ξ)) := fun ξ hξ => by
      rw [hE, hg ξ hξ, hN.emb_jN hm]
    have hEO : ∀ ξ (hξ : ξ ∈ Θ), IsOrd (E ⟨_, hmem ξ hξ⟩) := fun ξ hξ => by
      rw [E.isOrd_iff, ← (setEmb hT).isOrd_iff]
      exact (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) jN ![ξ]).2 (hΘl.1.mem hξ)
    have key : ∀ ξ (hξ : ξ ∈ Θ), wf G ξ ⊆ E ⟨_, hmem ξ hξ⟩ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ξ₀, hξ₀, h0⟩ := hcon
      obtain ⟨u, hu, h1, hmin⟩ := exists_minimal (x := wf G Θ)
        (P := fun u => ¬ u ⊆ col A (app g u))
        ⟨_, (mem_wf hΘV).2 ⟨ξ₀, hξ₀, rfl⟩, by rwa [← hEj ξ₀ hξ₀]⟩
      obtain ⟨ξ, hξ, rfl⟩ := (mem_wf hΘV).1 hu
      rw [← hEj ξ hξ] at h1
      refine h1 fun z hz => ?_
      obtain ⟨η, hη, rfl⟩ := (mem_wf (h.mem_Vs_of_mem hξ hΘV)).1 hz
      have hηΘ := hΘl.1.trans hη hξ
      have h2 : wf G η ⊆ E ⟨_, hmem η hηΘ⟩ := by
        by_contra h3
        exact hmin _ hz ((mem_wf hΘV).2 ⟨η, hηΘ, rfl⟩) (by rwa [← hEj η hηΘ])
      exact (isOrd_wf (hΘl.1.mem hηΘ)).1.mem_of_subset_of_mem (hEO ξ hξ) h2
        (E.mem_iff.2 (coe_mem_coe.1 ((hjj _ _).2 hη)))
    intro ξ hξ
    have hξ' := hΘl.2.2 _ hξ
    obtain ⟨x, -, hx⟩ := E.mem_map.1 (key _ hξ' _ ((mem_wf (h.mem_Vs_of_mem hξ' hΘV)).2
      ⟨ξ, mem_succ.2 (.inr rfl), rfl⟩))
    exact ⟨x, hx.symm⟩

end IsLimModel

end Larson2012
