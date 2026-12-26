module

public import Larson2012.Basic.SetTheory.NormalUltrapower
public import Larson2012.Wellfoundedness.CapturingEmbeddings

/-!
# Supercompact embeddings and normal measures

Let `κ` be an uncountable cardinal and `l ≥ κ` an ordinal.

* `IsSupercompactFor.exists_strongEmb`: the embeddings of Definition 3.14, in the form in which the
  embedding argument of Theorem 3.10 uses them.
* `IsSupercompactFor.exists_isNormalMeasure`: if `j` is an embedding of Definition 3.14, then the
  sets `A` of subsets of `l` of size less than `κ` with `j[l] ∈ j(A)` form a normal measure.
* `isSupercompactFor_of_isNormalMeasure`: the ultrapower of `V_θ` by a normal measure gives an
  embedding of Definition 3.14.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l U θ : V}

/-- The ultrapower of `V_θ` by a normal measure on the set of the subsets of `l` of size less than
`κ` gives an embedding of Definition 3.14. -/
theorem isSupercompactFor_of_isNormalMeasure (hκ : IsCard κ) (hω : omega ∈ κ) (hl : IsOrd l)
    (hκl : κ ⊆ l) (hU : IsNormalMeasure U κ l) : IsSupercompactFor κ l := by
  intro θ hθ hκθ hlθ
  have hL := hθ.1
  have hS := hθ.smallCard (hL.1.trans hω hκθ)
  obtain ⟨c, hc⟩ := exists_isMeasureUltMap hU hω (Vs θ)
  have hM := isTrans_Vs hL.1
  have h0 : ∅ ∈ Vs θ := ord_mem_Vs hL (empty_mem_lim hL)
  have hκM : κ ⊆ Vs θ := fun x hx => ord_mem_Vs hL (hL.1.trans hx hκθ)
  have hlM : succ l ⊆ Vs θ := fun x hx => ord_mem_Vs hL (hL.1.trans hx (hL.2.2 _ hlθ))
  have hE := hc.isElemEmb hU hω hM h0
  -- the ordinals up to `l` belong to `j(κ)`
  have h1 : ∀ ξ, ξ ∈ succ l → ξ ∈ app (lam (Vs θ) fun x => app c (lam (Pk κ l) fun _ => x)) κ :=
    fun ξ hξ => by
      obtain ⟨h2, h3⟩ := hc.app_ot hU hω hM hl hlM ξ hξ
      have hκV := ord_mem_Vs hL hκθ
      rw [app_lam hκV]
      nth_rw 1 [← h3]
      rw [hc.mem_iff hU hω hM h2 (mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
        rwa [app_lam hs]))]
      refine hU.ae_of_forall (by prove_def) fun s hs => ?_
      rw [app_lam hs, app_lam hs]
      have hO : ∀ x, x ∈ s ∩ ξ → IsOrd x := fun x hx =>
        hl.mem ((mem_Pk.1 hs).1 x (mem_inter.1 hx).1)
      obtain ⟨α, hα, h4⟩ := (mem_Pk.1 hs).2
      refine ((isOrd_ot hO).mem_or_subset hκ.1).resolve_right fun h5 => hκ.2 α hα ?_
      exact (leC_of_subset h5).trans ((ot_leC hO).trans
        ((leC_of_subset fun x hx => (mem_inter.1 hx).1).trans h4))
  refine ⟨_, _, hc.isTrans, hE, ⟨fun α hα => ?_, h1 κ ?_⟩, h1 l (mem_succ.2 (.inr rfl)),
    fun f hf => hc.mem_of_isFunc hU hω hM hl hlM (fun x y => upair_mem_Vs hL)
      (fun x hx hs => ?_) hf⟩
  · rw [app_lam (hκM α hα)]
    exact hc.app_const_of_mem hU hω hM hκ.1 hκM hα
  · exact hκ.1.mem_of_subset_of_mem hl.succ hκl (mem_succ.2 (.inr rfl))
  · obtain ⟨α, hα, h2⟩ := hs
    exact hS.mem_Vs ⟨α, hL.1.trans hα hκθ, h2⟩ hx

/-- The embeddings of Definition 3.14, in the form in which the embedding argument of Theorem 3.10
uses them. -/
theorem IsSupercompactFor.exists_strongEmb (h : IsSupercompactFor κ l) (hκ : IsOrd κ)
    (hω : omega ∈ κ) (hθ : IsReg θ) (hκθ : κ ∈ θ) (hlθ : l ∈ θ) : ∃ N j, StrongEmb ∅ κ ∅ θ N j ∧
      l ∈ app j κ ∧ ∀ f, IsFunc f l N → f ∈ N := by
  obtain ⟨N, j, hN, hj, hc, hl, hf⟩ := h θ hθ hκθ hlθ
  have hL := hθ.1
  have hωθ := hL.1.trans hω hκθ
  have hM := isTrans_Vs hL.1
  have hκM := ord_mem_Vs hL hκθ
  have := isZT_Vs hL hωθ
  have hlim := hj.setEmb.isLim_crit hM hN hκ hκM hc
  have h0 : Vs (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
    obtain ⟨β, hβ, -⟩ := mem_Vs'.1 hz
    exact notMem_empty _ hβ
  refine ⟨N, j, ⟨hθ.smallCard hωθ, hκθ, hlim.1, hlim.2, hN, hj.setEmb, hc, ?_, ?_, ?_⟩, hl, hf⟩
  · have h1 := hc.1 ∅ (empty_mem_lim hlim.1)
    rw [← h1, hj.setEmb.mem_iff (ord_mem_Vs hL (empty_mem_lim hL)) hκM]
    exact empty_mem_lim hlim.1
  · rw [show Vs (∅ : V) = ∅ from h0]
    exact fun z hz => absurd hz (by simp)
  · rw [show Vs (∅ : V) = ∅ from h0]
    exact ext fun z => by simp

section Embedding

variable {N j A l' : V} (h : StrongEmb A κ l' θ N j)
include h

theorem _root_.SetModel.StrongEmb.ran_mem {x : V} (hx : x ∈ N) : ran x ∈ N := by
  have := h.isZT'
  have h1 : ((ran (⟨x, hx⟩ : setSub N) : setSub N) : V) = ran x := (setEmb h.trans).map_ran _
  exact h1 ▸ Subtype.property _

theorem _root_.SetModel.StrongEmb.opair_mem {x y : V} (hx : x ∈ N) (hy : y ∈ N) :
    opair x y ∈ N := by
  have := h.isZT'
  have h1 : ((opair (⟨x, hx⟩ : setSub N) ⟨y, hy⟩ : setSub N) : V) = opair x y :=
    (setEmb h.trans).map_opair _ _
  exact h1 ▸ Subtype.property _

/-- If `N` is closed under sequences of length `l`, then it contains its subsets of the form
`{F(ξ) : ξ < l}`. -/
theorem _root_.SetModel.StrongEmb.repl_mem (hf : ∀ f, IsFunc f l N → f ∈ N) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (hFN : ∀ ξ, ξ ∈ l → F ξ ∈ N) : repl l F ∈ N := by
  have h1 : IsFunc (lam l F) l N := (isFn_lam l hF).isFunc fun ξ hξ => by
    rw [app_lam hξ hF]; exact hFN ξ hξ
  rw [show repl l F = ran (lam l F) from ext fun z => by
    rw [mem_repl hF, mem_ran]
    refine exists_congr fun ξ => ⟨fun ⟨hξ, hz⟩ => (mem_lam hF).2 ⟨ξ, hξ, by rw [hz]⟩, fun hz => ?_⟩
    obtain ⟨ξ', hξ', h2⟩ := (mem_lam hF).1 hz
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact ⟨hξ', rfl⟩]
  exact h.ran_mem (hf _ h1)

/-- If `l < j(κ)` and `N` is closed under sequences of length `l`, then the pointwise image `j[l]`
belongs to `N`, and `N` satisfies that it is a subset of `j(l)` of size less than `j(κ)`. -/
theorem _root_.SetModel.StrongEmb.image_mem_Pk (hlθ : l ∈ θ) (hl : l ∈ app j κ)
    (hf : ∀ f, IsFunc f l N → f ∈ N) : repl l (app j) ∈ app j (Pk κ l) := by
  have := h.isZT
  have hμ := h.card.1.1
  have hlμ := ord_mem_Vs hμ hlθ
  have hκμ := ord_mem_Vs hμ h.κ_mem
  have hP : Pk κ l ∈ Vs θ :=
    isTrans_mem_Vs hμ (fun z hz => ((mem_sep (by prove_def)).1 hz).1) (power_mem_Vs hμ hlμ)
  have hQ : prod l κ ∈ Vs θ := prod_mem_Vs hμ hlμ hκμ
  have hj : ∀ {ξ}, ξ ∈ l → app j ξ ∈ app j l := fun hξ =>
    (h.emb.mem_iff (isTrans_Vs hμ.1 _ hlμ _ hξ) hlμ).2 hξ
  have hjN : ∀ {ξ}, ξ ∈ l → app j ξ ∈ N := fun hξ => h.trans _ (h.app_mem hlμ) _ (hj hξ)
  have hlN : ∀ {ξ}, ξ ∈ l → ξ ∈ N := fun hξ =>
    h.trans _ (h.trans _ (h.app_mem hκμ) _ hl) _ hξ
  -- the inverse of `j` on `j[l]`
  let F : V := repl l fun ξ => opair (app j ξ) ξ
  have h1 : F ∈ app j (power (prod l κ)) := by
    refine h.mem_app_power hQ (h.repl_mem hf (by prove_def) fun ξ hξ =>
      h.opair_mem (hjN hξ) (hlN hξ)) fun z hz => ?_
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
    have h2 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 → ∀ α, α ∈ c 1 →
      ∀ ξ, ξ ∈ α → ∃ p, p ∈ c 2 ∧ p = opair x ξ) (by prove_d0) ![l, κ, prod l κ]
      (by simp [Fin.forall_fin_succ, hlμ, hκμ, hQ])).2 (fun x hx α hα ξ hξ =>
        ⟨_, opair_mem_prod.2 ⟨hx, h.lim.1.trans hξ hα⟩, rfl⟩)
    obtain ⟨p, hp, rfl⟩ := h2 _ (hj hξ) l hl ξ hξ
    exact hp
  refine (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 → ∀ f, f ∈ c 1 → ∀ α,
    α ∈ c 2 → (∀ y, y ∈ x → ∃ β, β ∈ α ∧ opair y β ∈ f) → (∀ y, y ∈ x → ∀ z, z ∈ x → ∀ β, β ∈ α →
      opair y β ∈ f → opair z β ∈ f → y = z) → x ∈ c 3) (by prove_d0)
    ![power l, power (prod l κ), κ, Pk κ l] (by simp [Fin.forall_fin_succ, hκμ, hP,
      power_mem_Vs hμ hlμ, power_mem_Vs hμ hQ])).2 (fun x hx f _ α hα h2 h3 => ?_) _
    (h.mem_app_power hlμ (h.repl_mem hf (by prove_def) fun ξ hξ => hjN hξ) fun z hz => ?_) F h1 l hl
    (fun y hy => ?_) fun y hy z hz β hβ h2 h3 => ?_
  · obtain ⟨g, hg, h4⟩ := exists_fn (R := fun y β => β ∈ α ∧ opair y β ∈ f) x h2
    exact mem_Pk.2 ⟨mem_power.1 hx, α, hα, leC_of (F := app g) (fun y hy => (h4 y hy).1)
      fun y z hy hz h5 => h3 y hy z hz _ (h4 y hy).1 (h4 y hy).2 (h5 ▸ (h4 z hz).2)⟩
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact hj hξ
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact ⟨ξ, hξ, mem_repl_of_mem hξ (by prove_def)⟩
  · obtain ⟨ξ, -, h4⟩ := (mem_repl (by prove_def)).1 h2
    obtain ⟨ζ, -, h5⟩ := (mem_repl (by prove_def)).1 h3
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    rfl

end Embedding

/-- If `j` is an embedding of Definition 3.14, then the sets `A` of subsets of `l` of size less than
`κ` with `j[l] ∈ j(A)` form a normal measure. -/
theorem IsSupercompactFor.exists_isNormalMeasure (hs : IsSupercompactFor κ l) (hκ : IsOrd κ)
    (hω : omega ∈ κ) (hl : IsOrd l) : ∃ U, IsNormalMeasure U κ l := by
  obtain ⟨θ, hθ, hκθ, hlθ⟩ : ∃ θ, IsReg θ ∧ κ ∈ θ ∧ l ∈ θ :=
    ⟨_, isReg_csucc (x := κ ∪ l) (leC_of_subset fun z hz => mem_union.2 (.inl (hκ.trans hz hω))),
      mem_csucc.2 ⟨hκ, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩,
      mem_csucc.2 ⟨hl, leC_of_subset fun z hz => mem_union.2 (.inr hz)⟩⟩
  obtain ⟨N, j, h, hlj, hf⟩ := hs.exists_strongEmb hκ hω hθ hκθ hlθ
  have := h.isZT
  have hμ := h.card.1.1
  have hlμ := ord_mem_Vs hμ hlθ
  let P : V := Pk κ l
  let a : V := repl l (app j)
  have ha : a ∈ app j P := h.image_mem_Pk hlθ hlj hf
  have hP : P ∈ Vs θ :=
    isTrans_mem_Vs hμ (fun z hz => ((mem_sep (by prove_def)).1 hz).1) (power_mem_Vs hμ hlμ)
  have hs : ∀ {A}, A ⊆ P → A ∈ Vs θ := fun hA => isTrans_mem_Vs hμ hA hP
  let U : V := sep (power P) fun A => a ∈ app j A
  have hU : ∀ {A}, A ∈ U ↔ A ⊆ P ∧ a ∈ app j A := by
    intro A
    rw [mem_sep (by prove_def), mem_power]
  refine ⟨U, fun A hA => (hU.1 hA).1, fun h0 => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun γ f hγ hf => ?_, fun x hx => ?_, fun f hf hS => ?_⟩
  · have h2 := (hU.1 h0).2
    rw [h.emb.map_empty h.isTrans_Vs h.trans] at h2
    exact notMem_empty _ h2
  · obtain ⟨h3, h4⟩ := hU.1 hA
    exact hU.2 ⟨hB, (h.emb.subset_iff h.isTrans_Vs h.trans (hs h3) (hs hB)).2 hAB _ h4⟩
  · have h2 : P \ A ⊆ P := fun z hz => (mem_sdiff.1 hz).1
    refine ((h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ y, y ∈ c 0 → y ∈ c 1 ∨ y ∈ c 2)
      (by prove_d0) ![P, A, P \ A] (by simp [Fin.forall_fin_succ, hP, hs hA, hs h2])).2
      (fun y hy => ?_) a ha).imp (fun h3 => hU.2 ⟨hA, h3⟩) fun h3 => hU.2 ⟨h2, h3⟩
    by_cases h3 : y ∈ A
    · exact .inl h3
    · exact .inr (mem_sdiff.2 ⟨hy, h3⟩)
  · let X : V := sep P fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ
    have hX : X ⊆ P := fun y hy => ((mem_sep (by prove_def)).1 hy).1
    have hγκ : ∀ {ξ}, ξ ∈ κ → ξ ∈ Vs θ := fun hξ => h.mem_of_mem (ord_mem_Vs h.lim hξ)
    have hfμ : f ∈ Vs θ := isTrans_mem_Vs hμ (y := prod γ (power P)) (fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 p hp)
      exact mem_prod.2 ⟨a, b, ha, mem_power.2 (hU.1 hb).1, rfl⟩)
      (prod_mem_Vs hμ (hγκ hγ) (power_mem_Vs hμ hP))
    refine hU.2 ⟨hX, (h.emb.d0_iff h.isTrans_Vs h.trans
      (P := fun _ c => ∀ y, y ∈ c 0 → (∀ i, i ∈ c 1 → y ∈ app (c 2) i) → y ∈ c 3) (by prove_d0)
      ![P, γ, f, X] (by simp [Fin.forall_fin_succ, hP, hγκ hγ, hfμ, hs hX])).2
      (fun y hy h2 => show y ∈ X from (mem_sep (by prove_def)).2 ⟨hy, h2⟩) a ha fun i hi' => ?_⟩
    change i ∈ app j γ at hi'
    rw [h.crit.1 γ hγ] at hi'
    change a ∈ app (app j f) i
    have hi := hκ.trans hi' hγ
    have h1 := (h.emb.map_app h.isTrans_Vs h.trans hfμ (hγκ hi)).2
    rw [h.crit.1 i hi] at h1
    rw [← h1]
    exact (hU.1 (hf.app_mem hi')).2
  · have hxμ := isTrans_Vs hμ.1 _ hlμ x hx
    let X : V := sep P fun s => x ∈ s
    have hX : X ⊆ P := fun y hy => ((mem_sep (by prove_def)).1 hy).1
    refine hU.2 ⟨hX, (h.emb.d0_iff h.isTrans_Vs h.trans
      (P := fun _ c => ∀ s, s ∈ c 0 → c 1 ∈ s → s ∈ c 2) (by prove_d0)
      ![P, x, X] (by simp [Fin.forall_fin_succ, hP, hxμ, hs hX])).2
      (fun s hs hxs => show s ∈ X from (mem_sep (by prove_def)).2 ⟨hs, hxs⟩) a ha ?_⟩
    exact mem_repl_of_mem hx (by prove_def)
  · have hfμ : f ∈ Vs θ := isTrans_mem_Vs hμ hf.1 (prod_mem_Vs hμ hP hlμ)
    let S : V := sep P fun s => app f s ∈ s
    obtain ⟨h2, h3⟩ : S ⊆ P ∧ a ∈ app j S := hU.1 hS
    -- the value of `j(f)` at `j[l]` is `j(x)` for some `x < l`
    obtain ⟨y, hy, h4⟩ := (h.emb.d0_iff h.isTrans_Vs h.trans
      (P := fun _ c => ∀ s, s ∈ c 0 → ∃ y, y ∈ s ∧ opair s y ∈ c 1) (by prove_d0)
      ![S, f] (by simp [Fin.forall_fin_succ, hs h2, hfμ])).2
      (fun s (hs : s ∈ S) => by
        obtain ⟨hsP, h4⟩ := (mem_sep (by prove_def)).1 hs
        exact ⟨_, h4, hf.opair_app_mem hsP⟩) a h3
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
    have hxμ := isTrans_Vs hμ.1 _ hlμ x hx
    let X : V := sep P fun s => app f s = x
    have hX : X ⊆ P := fun y hy => ((mem_sep (by prove_def)).1 hy).1
    exact ⟨x, hU.2 ⟨hX, (h.emb.d0_iff h.isTrans_Vs h.trans
      (P := fun _ c => ∀ s, s ∈ c 0 → opair s (c 1) ∈ c 2 → s ∈ c 3) (by prove_d0)
      ![P, x, f, X] (by simp [Fin.forall_fin_succ, hP, hxμ, hfμ, hs hX])).2
      (fun s hs hxs => show s ∈ X from (mem_sep (by prove_def)).2
        ⟨hs, ((hf.opair_mem_iff hs).1 hxs).symm⟩) a ha h4⟩⟩

end Larson2012
