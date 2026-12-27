module

public import Larson2012.Basic.SetTheory.CollapseMaps
public import Larson2012.Basic.SetTheory.InternalIterations
public import Larson2012.Basic.SetTheory.DefinableFunctions
public import Larson2012.External.Presat.EndExtension

/-!
# The collapses of the iterated hulls are iterated ultrapowers

Let `U` be a `κ`-complete nonprincipal ultrafilter on the uncountable cardinal `κ`, let `Λ > κ` be a
regular cardinal, and let `X` be an elementary submodel of `V_Λ` of size less than `κ` with `U ∈ X`.

* `IsExtendable.isUltEmb`: let `Y = X[γ]` be the hull of `X` and of a seed `γ ∈ ⋂ (X ∩ U)`. The
  transitive collapse of `Y` is the ultrapower of the transitive collapse of `X` by the image of
  `U`, with the map induced by the inclusion `X ⊆ Y`. This is Remark 1.21 of P. B. Larson, *Notes on
  getting presaturation from collapsing a Woodin cardinal*, where `U` is normal.
* `IsExtendable.col_mem_col_iff_seed`, `IsExtendable.exists_eq_app_seed`: the image of `U` is the
  ultrafilter of the point `γ̄`, the collapse of `γ`, and `γ̄` generates the ultrapower.
* `IsExtendable.isIteration`: the transitive collapses of the stages of the chain `hullChain`, with
  the maps induced by the inclusions, are the iteration of the transitive collapse of `X` of length
  `κ` by the image of `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {Λ g c X κ U : V}

namespace IsExtendable

variable {γ : V} (h : IsExtendable Λ g c κ U X) (hγ : IsSeed κ U X γ)

include h hγ

theorem mem_iff_seed_mem {A : V} (hA : A ∈ X) (hAκ : A ⊆ κ) : A ∈ U ↔ γ ∈ A := by
  have hl := h.lim
  have hE := h.elem.isElemSub hl h.alg
  have hκX := h.meas.mem_of_mem hl h.alg h.elem h.mem
  refine ⟨hγ.2 A hA, fun h1 => by_contra fun h2 => ?_⟩
  have h3 : sep κ (fun ξ => ξ ∈ A) = A := ext fun z => by
    rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨hAκ z h, h⟩⟩
  have h4 : κ \ A ∈ U := by
    have h5 := (h.meas.compl.ae_or_not (fun ξ => ξ ∈ A) (by prove_def)).resolve_left
      (by rwa [h3])
    have h6 : κ \ A = sep κ fun ξ => ξ ∉ A := ext fun z => by rw [mem_sdiff, mem_sep]
    rwa [h6]
  have h5 : κ \ A ∈ X := hE.app_mem_of_defF hl (F := fun A => κ \ A) (by prove_in) hA
  exact (mem_sdiff.1 (hγ.2 _ h5 h4)).2 h1

theorem isElem_hullAt_seed : IsElem (Vs Λ) g c (hullAt Λ g c X γ) :=
  isElem_hullAt h.alg h.elem (hγ.mem_Vs h.lim h.elem h.meas h.mem)

theorem subset_hullAt_seed : X ⊆ hullAt Λ g c X γ :=
  subset_hullAt h.alg h.elem (hγ.mem_Vs h.lim h.elem h.meas h.mem)

theorem seed_mem_hullAt : γ ∈ hullAt Λ g c X γ :=
  mem_hullAt_self h.alg h.elem (hγ.mem_Vs h.lim h.elem h.meas h.mem)

/-- The image `W` of `U` in the transitive collapse `M` of `X` is the ultrafilter of the point `γ̄`,
the image of the seed `γ` in the transitive collapse of `X[γ]`: for a subset `A ∈ M` of the image of
`κ`, `A ∈ W` if and only if `γ̄ ∈ i(A)`, for the map `i` that is induced by the inclusion
`X ⊆ X[γ]`. -/
theorem col_mem_col_iff_seed {A : V} (hA : A ∈ clp X) (hAκ : A ⊆ col X κ) : A ∈ col X U ↔
    col (hullAt Λ g c X γ) γ ∈ app (colMap X (hullAt Λ g c X γ)) A := by
  have hl := h.lim
  have hE := h.elem.isElemSub hl h.alg
  have hext := hE.isExt_Vs hl
  have hκX := h.meas.mem_of_mem hl h.alg h.elem h.mem
  have hext' := ((h.isElem_hullAt_seed hγ).isElemSub hl h.alg).isExt_Vs hl
  obtain ⟨A, hAX, rfl⟩ := mem_clp.1 hA
  have h1 : A ⊆ κ := by
    by_contra h1
    obtain ⟨z, hz⟩ : ∃ z, z ∈ A ∧ z ∉ κ := by
      by_contra h2
      push Not at h2
      exact h1 h2
    obtain ⟨z, hzX, hzA, hzκ⟩ := hE.exists_mem (P := fun z => z ∈ A ∧ z ∉ κ) (by prove_in)
      ⟨z, isTrans_Vs hl.1 _ (hE.1 A hAX) z hz.1, hz⟩
    exact hzκ ((hext.col_mem_iff hzX).1 (hAκ _ (col_mem_col hzA hzX)))
  rw [hext.col_mem_iff hAX, app_colMap hext (h.subset_hullAt_seed hγ) hAX,
    hext'.col_mem_iff (h.seed_mem_hullAt hγ)]
  exact h.mem_iff_seed_mem hγ hAX h1

/-- Each element of the transitive collapse of `X[γ]` is `i(f)(γ̄)` for a function `f` in the
transitive collapse of `X` whose domain is the image of `κ`. -/
theorem exists_eq_app_seed (hΛ : IsReg Λ) {z : V} (hz : z ∈ clp (hullAt Λ g c X γ)) :
    ∃ f, f ∈ fnsIn (clp X) (col X κ) ∧ z = app (app (colMap X (hullAt Λ g c X γ)) f)
      (col (hullAt Λ g c X γ) γ) := by
  have hl := h.lim
  have hE := h.elem.isElemSub hl h.alg
  have hE' := (h.isElem_hullAt_seed hγ).isElemSub hl h.alg
  have hκX := h.meas.mem_of_mem hl h.alg h.elem h.mem
  obtain ⟨y, hy, rfl⟩ := mem_clp.1 hz
  rw [hγ.hullAt_eq hl h.alg h.elem h.meas hΛ hκX] at hy
  obtain ⟨f, hf, rfl⟩ := (mem_repl (by prove_def)).1 hy
  obtain ⟨hfX, hfκ⟩ := (mem_sep).1 hf
  exact ⟨col X f, mem_fnsIn.2 ⟨col_mem_clp hfX, hE.isFn_col hl hfX hfκ.isFn⟩, by
    rw [app_colMap (hE.isExt_Vs hl) (h.subset_hullAt_seed hγ) hfX,
      hE'.col_app hl (h.subset_hullAt_seed hγ f hfX) (h.seed_mem_hullAt hγ)]⟩

/-- **Remark 1.21** of P. B. Larson, *Notes on getting presaturation from collapsing a Woodin
cardinal*. The transitive collapse of the hull `X[γ]` is the ultrapower of the transitive collapse
`M` of `X` by the image of `U`, formed with the functions in `M`. The map induced by the inclusion
`X ⊆ X[γ]` is the embedding `i` of the ultrapower, and the class of `f` is `i(f)(γ̄)`, where `γ̄` is
the image of `γ`. The remark is about a normal ultrafilter, and normality is not needed. -/
theorem isUltEmb (hΛ : IsReg Λ) : IsUltEmb (clp X) (col X U) (col X κ)
    (clp (hullAt Λ g c X γ)) (colMap X (hullAt Λ g c X γ)) := by
  have hl := h.lim
  have hE := h.elem.isElemSub hl h.alg
  have hE' := (h.isElem_hullAt_seed hγ).isElemSub hl h.alg
  have hext := hE.isExt_Vs hl
  have hext' := hE'.isExt_Vs hl
  have hκX := h.meas.mem_of_mem hl h.alg h.elem h.mem
  have hsub := h.subset_hullAt_seed hγ
  let Y : V := hullAt Λ g c X γ
  have hγY : γ ∈ Y := h.seed_mem_hullAt hγ
  let e : V := lam (fnsIn (clp X) (col X κ)) fun f => app (app (colMap X Y) f) (col Y γ)
  have he' : ∀ f, f ∈ fnsIn (clp X) (col X κ) →
      app e f = app (app (colMap X Y) f) (col Y γ) := fun f hf => app_lam hf
  -- the class of the collapse of `f ∈ X` is the collapse of `f(γ)`
  have he : ∀ f, f ∈ X → col X f ∈ fnsIn (clp X) (col X κ) → app e (col X f) = col Y (app f γ) :=
    fun f hf hfn => by
      rw [he' _ hfn, app_colMap hext hsub hf, ← hE'.col_app hl (hsub f hf) hγY]
  have hfns : ∀ f, f ∈ fnsIn (clp X) (col X κ) → ∃ x, x ∈ X ∧ f = col X x := fun f hf =>
    mem_clp.1 (mem_fnsIn.1 hf).1
  refine ⟨isTrans_clp _, isFunc_colMap hext hsub, e, (isFn_lam _).isFunc fun f hf => ?_,
    fun z hz => ?_, fun f f' hf hf' => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hfns f hf
    exact he x hx hf ▸ col_mem_clp (hE'.app_mem' hl (hsub x hx) hγY)
  · obtain ⟨f, hf, rfl⟩ := h.exists_eq_app_seed hγ hΛ hz
    exact ⟨f, hf, (he' f hf).symm⟩
  · obtain ⟨x, hx, rfl⟩ := hfns f hf
    obtain ⟨y, hy, rfl⟩ := hfns f' hf'
    have h1 := hE'.app_mem' hl (hsub x hx) hγY
    have h2 := hE'.app_mem' hl (hsub y hy) hγY
    have hγκ : γ ∈ κ := hγ.1
    rw [he x hx hf, he y hy hf']
    constructor
    · rw [hext'.col_mem_iff h1, ← hE.col_sep hl (R := fun a b => a ∈ b) (by prove_def)
        (fun a b ha _ => hext.col_mem_iff ha) hx hy]
      have h3 : sep κ (fun ξ => app x ξ ∈ app y ξ) ∈ X :=
        hE.app_mem_of_defF hl (F := fun x => sep κ fun ξ => app x ξ ∈ app y ξ)
          (DefF.sep hl hE (F := fun _ => κ) (P := fun x ξ => app x ξ ∈ app y ξ) (by prove_in)
            (by prove_in) fun _ => by prove_def) hx
      rw [hext.col_mem_iff h3, h.mem_iff_seed_mem hγ h3 fun z hz => ((mem_sep).1 hz).1, mem_sep]
      exact (and_iff_right hγκ).symm
    · rw [← hE.col_sep hl (R := fun a b => a = b) (by prove_def)
        (fun a b ha hb => ⟨hext.col_inj ha hb, congrArg _⟩) hx hy]
      have h3 : sep κ (fun ξ => app x ξ = app y ξ) ∈ X :=
        hE.app_mem_of_defF hl (F := fun x => sep κ fun ξ => app x ξ = app y ξ)
          (DefF.sep hl hE (F := fun _ => κ) (P := fun x ξ => app x ξ = app y ξ) (by prove_in)
            (by prove_in) fun _ => by prove_def) hx
      rw [hext.col_mem_iff h3, h.mem_iff_seed_mem hγ h3 fun z hz => ((mem_sep).1 hz).1, mem_sep]
      exact ⟨fun h4 => ⟨hγκ, hext'.col_inj h1 h2 h4⟩, fun h4 => congrArg _ h4.2⟩
  · obtain ⟨x, hxX, rfl⟩ := mem_clp.1 hx
    obtain ⟨h1, h2⟩ := hE.col_lam_const hl hκX hxX
    have h3 : col X (lam κ fun _ => x) ∈ fnsIn (clp X) (col X κ) :=
      mem_fnsIn.2 ⟨col_mem_clp h1, hE.isFn_col hl h1 (isFn_lam κ)⟩
    rw [← h2]
    refine ⟨col_mem_clp h1, ?_⟩
    rw [he _ h1 h3, app_colMap hext hsub hxX, app_lam hγ.1]

end IsExtendable

/-! ### The iteration -/

variable (Λ g c X κ U) in
/-- The sequence `⟨M_α : α ≤ κ⟩` of the transitive collapses of the stages of the chain of the
iterated hulls of `X`. -/
noncomputable def hullIter : V := lam (succ κ) fun α => clp (hullChain Λ g c X κ U α)

variable (Λ g c X κ U) in
/-- The maps `i_{αβ} : M_α → M_β`, for `α ≤ β ≤ κ`, that are induced by the inclusions of the stages
of the chain of the iterated hulls of `X`. -/
noncomputable def hullIterMap : V := lam (prod (succ κ) (succ κ)) fun p =>
  colMap (hullChain Λ g c X κ U (pfst p)) (hullChain Λ g c X κ U (psnd p))

theorem app_hullIter {α : V} (hα : α ∈ succ κ) :
    app (hullIter Λ g c X κ U) α = clp (hullChain Λ g c X κ U α) := app_lam hα

theorem app_hullIterMap {α β : V} (hα : α ∈ succ κ) (hβ : β ∈ succ κ) :
    app (hullIterMap Λ g c X κ U) (opair α β) =
      colMap (hullChain Λ g c X κ U α) (hullChain Λ g c X κ U β) := by
  rw [hullIterMap, app_lam (opair_mem_prod.2 ⟨hα, hβ⟩), pfst_opair, psnd_opair]

/-- **The collapses of the iterated hulls are the iteration** (`ex:4.7-iteration`, the general
form). Let `Λ` be a regular cardinal, and let `M` be the transitive collapse of `X`. The transitive
collapses `M_α` of the stages of the chain, for `α ≤ κ`, with the maps induced by the inclusions of
the stages, are the iteration of `M` of length `κ` by the image of `U`. -/
theorem IsExtendable.isIteration (h : IsExtendable Λ g c κ U X) (hΛ : IsReg Λ) :
    IsIteration (clp X) (col X U) (col X κ) κ (hullIter Λ g c X κ U) (hullIterMap Λ g c X κ U) := by
  have hl := h.lim
  have hκ := h.meas.card.1
  have hO : ∀ {α}, α ∈ succ κ → IsOrd α := fun hα => hκ.succ.mem hα
  have hE : ∀ {α}, α ∈ succ κ → IsElemSub (hullChain Λ g c X κ U α) (Vs Λ) := fun hα =>
    (h.isElem_hullChain (((hO hα).mem_succ_iff hκ).1 hα) (hO hα)).isElemSub hl h.alg
  have hext : ∀ {α}, α ∈ succ κ → IsExt (hullChain Λ g c X κ U α) := fun hα =>
    (hE hα).isExt_Vs hl
  have hs : ∀ {α β}, β ∈ succ κ → α ∈ succ β → α ∈ succ κ ∧
      hullChain Λ g c X κ U α ⊆ hullChain Λ g c X κ U β := fun {α β} hβ hα => by
    have h1 := (hO hβ).succ.mem hα
    have h2 := (h1.mem_succ_iff (hO hβ)).1 hα
    exact ⟨(h1.mem_succ_iff hκ).2 (Subset.trans h2 (((hO hβ).mem_succ_iff hκ).1 hβ)),
      hullChain_mono h2⟩
  have h0 : ∅ ∈ succ κ := (isOrd_empty.mem_succ_iff hκ).2 fun z hz => (notMem_empty z hz).elim
  have hself : ∀ {α : V}, α ∈ succ α := fun {α} => mem_succ.2 (.inr rfl)
  refine ⟨by rw [app_hullIter h0, hullChain_empty], fun α hα => ?_, fun α β hβ hα => ?_,
    fun α β x y hβ hα hx hy => ?_, fun α x hα hx => ?_, fun α β γ x hγ hβ hα hx => ?_,
    fun α hα => ?_, fun β z hβ hβl hz => ?_⟩
  · rw [app_hullIter hα]; exact isTrans_clp _
  · obtain ⟨h1, h2⟩ := hs hβ hα
    rw [app_hullIter h1, app_hullIter hβ, app_hullIterMap h1 hβ]
    exact isFunc_colMap (hext h1) h2
  · obtain ⟨h1, h2⟩ := hs hβ hα
    rw [app_hullIter h1] at hx hy
    rw [app_hullIterMap h1 hβ]
    exact app_colMap_mem_iff (hext h1) (hext hβ) h2 hx hy
  · rw [app_hullIter hα] at hx
    obtain ⟨x, hxα, rfl⟩ := mem_clp.1 hx
    rw [app_hullIterMap hα hα, app_colMap (hext hα) (Subset.refl _) hxα]
  · obtain ⟨h1, h2⟩ := hs hγ hβ
    obtain ⟨h3, h4⟩ := hs h1 hα
    rw [app_hullIter h3] at hx
    obtain ⟨x, hxα, rfl⟩ := mem_clp.1 hx
    rw [app_hullIterMap h1 hγ, app_hullIterMap h3 h1, app_hullIterMap h3 hγ,
      app_colMap (hext h3) h4 hxα, app_colMap (hext h1) h2 (h4 x hxα),
      app_colMap (hext h3) (Subset.trans h4 h2) hxα]
  · have h1 : α ∈ succ κ := mem_succ.2 (.inl hα)
    have h2 : succ α ∈ succ κ := mem_succ.2 (.inl (h.meas.isLim.2.2 α hα))
    have hX : hullChain Λ g c X κ U ∅ = X := hullChain_empty
    have h3 := subset_hullChain (Λ := Λ) (g := g) (c := c) (X := X) (κ := κ) (U := U) α
    have hEX := (h.elem.isElemSub hl h.alg).isExt_Vs hl
    rw [app_hullIter h1, app_hullIter h2, app_hullIterMap h0 h1, app_hullIterMap h1 h2, hX,
      app_colMap hEX h3 h.mem, app_colMap hEX h3 (h.meas.mem_of_mem hl h.alg h.elem h.mem),
      h.hullChain_succ hα]
    exact (h.hullChain_of_mem hα).isUltEmb (h.hullChain_of_mem hα).isSeed hΛ
  · rw [app_hullIter hβ] at hz
    obtain ⟨x, hx, rfl⟩ := mem_clp.1 hz
    obtain ⟨α, hα, hx⟩ := (mem_hullChain_lim hβl).1 hx
    obtain ⟨h1, h2⟩ := hs hβ (mem_succ.2 (.inl hα))
    refine ⟨α, hα, _, by rw [app_hullIter h1]; exact col_mem_clp hx, ?_⟩
    rw [app_hullIterMap h1 hβ, app_colMap (hext h1) h2 hx]

end Larson2012
