module

public import Larson2012.StationaryTower.WellfoundedPart
public import Larson2012.Basic.SetTheory.Measurable

/-!
# The collapse of the generic ultrapower

A Mostowski collapse `π` of `Ult(V, G)` onto a transitive class of `V[G]`, as in `IsCollOf`.

* `IsCollOf.emb`: the map `π`, as an isomorphism with a transitive class.
* `IsCollOf.map_wf`: the collapse identifies `wf G x` with `x`, for `x ∈ V_α`.
* `EndEmb.map_cof`: an isomorphism with a transitive class preserves the cofinality of an ordinal if
  the class contains the functions from smaller ordinals to it.
* `EndEmb.map_isMeasurable`: it preserves the measurability of an ordinal if the class contains the
  elements of some `V_d`, for a limit ordinal `d` above it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u v

namespace SetModel.EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

theorem map_cof (e : EndEmb W U) {l : W} (hl : IsOrd l)
    (h : ∀ β, β ∈ cof l → ∀ f, IsFunc f (e β) (e l) → ∃ g, f = e g) : cof (e l) = e (cof l) := by
  obtain ⟨h1, ⟨f, hf, h2⟩, h3⟩ := cof_spec hl
  have h4 : cof (e l) ⊆ e (cof l) :=
    cof_subset_of_cofinal (e.isOrd_iff.2 h1) (e.isFunc_iff.2 hf) (e.forall_mem.2 fun β hβ => by
      obtain ⟨ξ, hξ, h4⟩ := h2 β hβ
      exact ⟨e ξ, e.mem_iff.2 hξ, by rw [← e.map_app]; exact e.subset_iff.2 h4⟩)
  refine ((isOrd_cof _).subset_iff (e.isOrd_iff.2 h1)).1 h4 |>.resolve_left fun h5 => ?_
  obtain ⟨β, hβ, h6⟩ := e.mem_map.1 h5
  obtain ⟨g, hg, h7⟩ := (cof_spec (e.isOrd_iff.2 hl)).2.1
  rw [h6] at hg h7
  obtain ⟨g, rfl⟩ := h β hβ g hg
  refine h3 β hβ ⟨g, e.isFunc_iff.1 hg, fun ζ hζ => ?_⟩
  obtain ⟨ξ, hξ, h8⟩ := e.exists_mem.1 (h7 _ (e.mem_iff.2 hζ))
  exact ⟨ξ, hξ, e.subset_iff.1 (by rwa [e.map_app])⟩

/-- An isomorphism with a transitive class that contains the elements of `V_d`, for a limit ordinal
`d` above the image of `κ`, preserves the measurability of `κ`. -/
theorem map_isMeasurable (e : EndEmb W U) {κ : W} {d : U} (hκ : Larson2012.IsMeasurable κ)
    (hd : IsLim d) (hκd : e κ ∈ d) (h : ∀ x, x ∈ Vs d → ∃ u, x = e u) :
    Larson2012.IsMeasurable (e κ) := by
  obtain ⟨hκc, hω, D, hD, hD'⟩ := hκ
  have h1 : ∀ x, x ⊆ e κ → ∃ u, x = e u ∧ u ⊆ κ := fun x hx => by
    obtain ⟨u, rfl⟩ := h x (isTrans_mem_Vs hd hx (ord_mem_Vs hd hκd))
    exact ⟨u, rfl, e.subset_iff.1 hx⟩
  have h2 : e D ∈ Vs d := isTrans_mem_Vs hd (e.forall_mem.2 fun A hA =>
    mem_power.2 (e.subset_iff.2 (hD.subset A hA))) (power_mem_Vs hd (ord_mem_Vs hd hκd))
  have h3 : ∀ γ y f, γ ∈ e κ → y ∈ Vs d → IsFunc f γ y → ∃ u, f = e u := fun γ y f hγ hy hf =>
    h f (isTrans_mem_Vs hd hf.1 (prod_mem_Vs hd (ord_mem_Vs hd (hd.1.trans hγ hκd)) hy))
  refine ⟨⟨e.isOrd_iff.2 hκc.1, e.forall_mem.2 fun α hα ⟨f, hf⟩ => ?_⟩, ?_, e D,
    ⟨e.forall_mem.2 fun A hA => e.subset_iff.2 (hD.subset A hA), ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := h f (isTrans_mem_Vs hd hf.1.1 (prod_mem_Vs hd (ord_mem_Vs hd hκd)
      (ord_mem_Vs hd (hd.1.trans (e.mem_iff.2 hα) hκd))))
    exact hκc.2 α hα ⟨u, e.isInj_iff.1 hf⟩
  · rw [← e.map_omega]; exact e.mem_iff.2 hω
  · rw [← e.map_empty, e.mem_iff]; exact hD.empty_notMem
  · intro A B hA hAB hB
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    obtain ⟨B, rfl, hB'⟩ := h1 B hB
    exact e.mem_iff.2 (hD.mono A B hA' (e.subset_iff.1 hAB) hB')
  · intro A hA
    obtain ⟨A, rfl, hA'⟩ := h1 A hA
    rw [← e.map_sdiff, e.mem_iff, e.mem_iff]
    exact hD.ultra A hA'
  · intro γ f hγ hf
    obtain ⟨f, rfl⟩ := h3 γ _ f hγ h2 hf
    obtain ⟨γ, hγ', rfl⟩ := e.mem_map.1 hγ
    rw [← e.map_sep (P := fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) fun s _ => ?_, e.mem_iff]
    · exact hD.complete γ f hγ' (e.isFunc_iff.1 hf)
    · rw [e.forall_mem]
      exact forall_congr' fun ξ => imp_congr_right fun _ => by rw [← e.map_app, e.mem_iff]
  · exact e.forall_mem.2 fun ξ hξ => by
      rw [← e.map_upair, e.mem_iff]; exact hD' ξ hξ

end SetModel.EndEmb

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α : V} {h : Suits o α}
  {G : Generic (towF o α h)} {π : (uf G).Ult → G.Ext}

theorem IsCollOf.injective (hπ : IsCollOf G π) : Function.Injective π := fun x y h1 =>
  ext fun z => by rw [← hπ.mem_iff, ← hπ.mem_iff, h1]

/-- The collapse of the ultrapower, as an isomorphism with a transitive class of `V[G]`. -/
noncomputable def IsCollOf.emb (hπ : IsCollOf G π) : EndEmb (uf G).Ult G.Ext where
  toFun := π
  mem_iff' := hπ.mem_iff
  inj := hπ.injective
  exists_eq' x u hu := hπ.trans x u hu

@[simp] theorem IsCollOf.emb_apply (hπ : IsCollOf G π) (x : (uf G).Ult) : hπ.emb x = π x := rfl

/-- The collapse of the ultrapower identifies `wf G x` with `x`. The function
`t ↦ (Y ↦ col (T ∩ Y) t)` on a transitive set `T` belongs to `V`, so that the set of the `t ∈ T`
with `π (wf G t) ≠ t` belongs to `V[G]`, and it has no `∈`-minimal element. -/
theorem IsCollOf.map_wf (hπ : IsCollOf G π) {x : V} (hx : x ∈ Vs α) :
    π (wf G x) = G.chkEmb x := by
  obtain ⟨T, hT, ht, hxT, -⟩ := exists_isTrans_mem h.lim hx hx
  obtain ⟨a, ha, hTa⟩ := gen_exists_subset G hT
  have hF : DT fun c : Fin 1 → V => lam a fun Y => col (T ∩ Y) (c 0) := by prove_def
  obtain ⟨g, hg⟩ := hπ.amenable (repl T fun t => lam a fun Y => col (T ∩ Y) t)
  have h1 : ∀ t, t ∈ T → ∀ y, opair (G.chkEmb (lam a fun Y => col (T ∩ Y) t)) y ∈ g ↔
      y = π (wf G t) := fun t ht' y => by
    rw [wf_eq_cl_col ht ht' ha hTa]
    exact hg _ ((mem_repl hF).2 ⟨t, ht', rfl⟩) ⟨a, ha, isFn_lam a⟩ y
  let F := lam T fun t => lam a fun Y => col (T ∩ Y) t
  let B : G.Ext := sep (G.chkEmb T) fun t => opair (app (G.chkEmb F) t) t ∉ g
  have hB : ∀ t, t ∈ T → (G.chkEmb t ∈ B ↔ G.chkEmb t ≠ π (wf G t)) := fun t ht' => by
    rw [mem_sep, ← G.chkEmb.map_app, app_lam ht' hF, not_iff_not.2 (h1 t ht' _)]
    exact and_iff_right (G.chkEmb.mem_iff.2 ht')
  by_contra h2
  obtain ⟨u, hu, h3⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hB x hxT).2 (Ne.symm h2)⟩)
  obtain ⟨t, ht', rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hu).1
  refine (hB t ht').1 hu (ext fun z => ?_)
  have h4 : ∀ s, s ∈ t → π (wf G s) = G.chkEmb s := fun s hs => by
    by_contra h5
    exact h3 _ (G.chkEmb.mem_iff.2 hs) ((hB s (ht _ ht' _ hs)).2 (Ne.symm h5))
  have htα := h.mem_Vs_of_mem ht' hT
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := G.chkEmb.mem_map.1 hz
    rw [← h4 s hs, hπ.mem_iff]
    exact (mem_wf htα).2 ⟨s, hs, rfl⟩
  · intro hz
    obtain ⟨y, rfl⟩ := hπ.trans _ _ hz
    obtain ⟨s, hs, rfl⟩ := (mem_wf htα).1 ((hπ.mem_iff _ _).1 hz)
    rw [h4 s hs]
    exact G.chkEmb.mem_iff.2 hs

end Larson2012
