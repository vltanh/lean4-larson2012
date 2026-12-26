module

public import Larson2012.External.Presat.EndExtension
public import Larson2012.Basic.SetTheory.DependentChoice

/-!
# Normal ultrafilters on a measurable cardinal

* `IsMeasOn.exists_isNormalOn`: a measurable cardinal carries a normal ultrafilter. It is the image
  of a given `κ`-complete ultrafilter under a least function that is not bounded almost everywhere.
* `IsMeasOn.exists_const_Vs`: for a normal ultrafilter, an operation `F` with `F(ξ) ∈ V_ξ` almost
  everywhere is constant almost everywhere.
* `IsMeasOn.ae_diag`: if `R x ξ` holds for almost all `ξ`, for each `x ∈ V_κ`, then for almost all
  `ξ` it holds for all `x ∈ V_ξ`.
* `IsMeasOn.ae_isInacc`: almost all ordinals are strongly inaccessible cardinals.

## Reference

* A. Kanamori, *The Higher Infinite*, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ : V}

/-- An ordinal is a subset of the rank-initial segment of its height. -/
theorem ord_subset_Vs_self {α : V} (hα : IsOrd α) : α ⊆ Vs α := fun β hβ =>
  (mem_Vs hα).2 (by rwa [rk_ord (hα.mem hβ)])

namespace IsMeasOn

/-- There is a function `f` on `κ` that is not bounded almost everywhere, such that every function
that is less than `f` almost everywhere is bounded almost everywhere. -/
theorem exists_least_unbounded (hU : IsMeasOn U κ) : ∃ f, IsFunc f κ κ ∧
    (∀ β, β ∈ κ → sep κ (fun s => β ∈ app f s) ∈ U) ∧
    ∀ h, IsFunc h κ κ → sep κ (fun s => app h s ∈ app f s) ∈ U →
      ∃ β, β ∈ κ ∧ sep κ (fun s => β ∈ app h s) ∉ U := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ f, f ∈ power (prod κ κ) ∧ IsFunc f κ κ ↔ IsFunc f κ κ := fun f =>
    ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1, h⟩⟩
  have hid : IsFunc (lam κ fun s => s) κ κ := (isFn_lam _).isFunc fun s hs => by rwa [app_lam hs]
  obtain ⟨g, -, -, hg⟩ := exists_dependent_seq (S := power (prod κ κ)) (x₀ := lam κ fun s => s)
    (P := fun _ f => IsFunc f κ κ ∧ ∀ β, β ∈ κ → sep κ (fun s => β ∈ app f s) ∈ U)
    (R := fun _ f h => sep κ (fun s => app h s ∈ app f s) ∈ U) (mem_power.2 hid.1)
    ⟨hid, fun β hβ => hU.compl.ae_mono (hU.ae_gt hβ) fun s hs h => by rwa [app_lam hs]⟩
    fun n f _ _ ⟨h1, h2⟩ => by
      obtain ⟨h, h3, h4, h5⟩ := hcon f h1 h2
      exact ⟨h, mem_power.2 h3.1, ⟨h3, h5⟩, h4⟩
  obtain ⟨s, -, h1⟩ := hU.compl.exists_of_ae (hU.compl.ball (I := omega)
    (R := fun n s => app (app g (succ n)) s ∈ app (app g n) s) ⟨_, hU.omega_mem, .refl _⟩
    fun n hn => (hg n hn).2.2)
  -- an infinite descending sequence
  have h2 : ∀ x : V, ∀ n, n ∈ (omega : V) → app (app g n) s ≠ x := fun x =>
    mem_induction (P := fun x => ∀ n, n ∈ (omega : V) → app (app g n) s ≠ x) (by prove_def)
      (fun x ih n hn hx => ih _ (hx ▸ h1 n hn) (succ n) (succ_mem_omega hn) rfl) x
  exact h2 _ ∅ empty_mem_omega rfl

/-- **A measurable cardinal carries a normal ultrafilter.** -/
theorem exists_isNormalOn (hU : IsMeasOn U κ) : ∃ D, IsMeasOn D κ ∧ IsNormalOn D κ := by
  classical
  obtain ⟨f, hf, h1, h2⟩ := hU.exists_least_unbounded
  let D : V := sep (power κ) fun A => sep κ (fun s => app f s ∈ A) ∈ U
  have hD : ∀ A, A ∈ D ↔ A ⊆ κ ∧ sep κ (fun s => app f s ∈ A) ∈ U := fun A => by
    rw [mem_sep, mem_power]
  have hDs : ∀ {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)),
      sep κ P ∈ D ↔ sep κ (fun s => P (app f s)) ∈ U := fun {P} hP => by
    have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => hP.comp₁ hf
    have h0 : sep κ P ⊆ κ := fun s hs => ((mem_sep hP).1 hs).1
    rw [hD, and_iff_right h0]
    exact ⟨fun h => hU.compl.ae_mono h fun s hs h3 => ((mem_sep hP).1 h3).2,
      fun h => hU.compl.ae_mono h fun s hs h3 => (mem_sep hP).2 ⟨hf.app_mem hs, h3⟩⟩
  refine ⟨D, ⟨hU.card, hU.omega_mem, ⟨fun A hA => ((hD A).1 hA).1, fun h0 => ?_,
    fun A B hA hAB hB => (hD B).2 ⟨hB, hU.compl.ae_mono ((hD A).1 hA).2 fun s _ hs => hAB _ hs⟩,
    fun A hA => ?_, fun γ g hγ hg => ?_⟩, fun ξ hξ h0 => ?_⟩, fun g hg h3 => ?_⟩
  · obtain ⟨s, -, hs⟩ := hU.compl.exists_of_ae ((hD _).1 h0).2
    exact notMem_empty _ hs
  · refine (hU.compl.ae_or_not (fun s => app f s ∈ A)).imp (fun h => (hD A).2 ⟨hA, h⟩) fun h =>
      (hD _).2 ⟨fun s hs => (mem_sdiff.1 hs).1, hU.compl.ae_mono h fun s hs h3 =>
        mem_sdiff.2 ⟨hf.app_mem hs, h3⟩⟩
  · exact (hDs (by prove_def)).2 (hU.compl.ball (R := fun ξ s => app f s ∈ app g ξ)
      ⟨γ, hγ, .refl _⟩ fun ξ hξ => ((hD _).1 (hg.app_mem hξ)).2)
  · obtain ⟨s, -, h3, h4⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hU.omega_subset
      ((hD _).1 h0).2 (h1 ξ hξ))
    rw [mem_upair, or_self] at h3
    exact mem_irrefl _ (h3 ▸ h4)
  · have h4 := (hDs (P := fun ξ => app g ξ ∈ ξ) (by prove_def)).1 h3
    -- the composition with `f` is bounded, so it is constant almost everywhere
    let h : V := lam κ fun s => if app g (app f s) ∈ κ then app g (app f s) else ∅
    have h5 : ∀ s, s ∈ κ → app h s = if app g (app f s) ∈ κ then app g (app f s) else ∅ :=
      fun s hs => app_lam hs (by prove_def)
    have hh : IsFunc h κ κ := (isFn_lam _ (by prove_def)).isFunc fun s hs => by
      change app h s ∈ κ
      rw [h5 s hs]
      split_ifs with h6
      exacts [h6, empty_mem_lim hU.isLim]
    have h6 : ∀ s, s ∈ κ → app g (app f s) ∈ app f s → app h s = app g (app f s) :=
      fun s hs h7 => by rw [h5 s hs, ite_eq_left (hU.card.1.trans h7 (hf.app_mem hs))]
    obtain ⟨β, hβ, h7⟩ := h2 h hh (hU.compl.ae_mono h4 fun s hs h7 => by rwa [h6 s hs h7])
    have hβO := hU.card.1.mem hβ
    obtain ⟨α, -, h8⟩ := hU.compl.exists_const hU.omega_subset (I := succ β) (F := app h)
      ⟨_, hU.isLim.2.2 _ hβ, .refl _⟩ (hU.compl.ae_mono
        ((hU.compl.ae_not_iff hU.omega_subset).2 h7) fun s hs h8 =>
        ((hU.card.1.mem (hh.app_mem hs)).mem_succ_iff hβO).2
          ((hβO.not_mem_iff (hU.card.1.mem (hh.app_mem hs))).1 h8))
    refine ⟨α, (hDs (P := fun ξ => app g ξ = α) (by prove_def)).2 ?_⟩
    exact hU.compl.ae_mono (hU.compl.ae_and hU.omega_subset h4 h8) fun s hs h9 =>
      (h6 s hs h9.1).symm.trans h9.2

variable (hU : IsMeasOn U κ) (hN : IsNormalOn U κ)

include hU hN

/-- For a normal ultrafilter on `κ`, an operation `F` with `F(ξ) ∈ V_ξ` for almost all `ξ` is
constant almost everywhere. -/
theorem exists_const_Vs {F : V → V} (h : sep κ (fun s => F s ∈ Vs s) ∈ U)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ y, y ∈ Vs κ ∧ sep κ (fun s => F s = y) ∈ U := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hκO := hU.card.1
  have h1 : ∀ s, s ∈ κ → app (lam κ fun s => rk (F s)) s = rk (F s) := fun s hs => app_lam hs
  obtain ⟨α, h2⟩ := hN (lam κ fun s => rk (F s)) (isFn_lam _) (hU.compl.ae_mono h fun s hs h2 => by
    rw [h1 s hs]; exact (mem_Vs (hκO.mem hs)).1 h2)
  have h3 := hU.compl.ae_and hU.omega_subset h h2
  have hα : α ∈ κ := by
    obtain ⟨s, hs, h4, h5⟩ := hU.compl.exists_of_ae h3
    rw [h1 s hs] at h5
    exact h5 ▸ hκO.trans ((mem_Vs (hκO.mem hs)).1 h4) hs
  have hα' := hU.isLim.2.2 _ hα
  obtain ⟨y, hy, h4⟩ := hU.compl.exists_const hU.omega_subset (F := F)
    (hU.isInacc.sizeLt_Vs hα') (hU.compl.ae_mono h2 fun s hs h4 => by
      rw [h1 s hs] at h4
      exact h4 ▸ mem_Vs_succ_rk (F s))
  exact ⟨y, Vs_mono (hκO.mem hα') hκO (hκO.1 _ hα') y hy, h4⟩

/-- **Diagonal intersections** for a normal ultrafilter on `κ`: if for each `x ∈ V_κ` the relation
`R x ξ` holds for almost all `ξ`, then for almost all `ξ` it holds for all `x ∈ V_ξ`. -/
theorem ae_diag {R : V → V → Prop} (h : ∀ x, x ∈ Vs κ → sep κ (R x) ∈ U)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    sep κ (fun s => ∀ x, x ∈ Vs s → R x s) ∈ U := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => hR.comp₂ hf hg
  refine (hU.compl.ae_or_not _).resolve_right fun h1 => ?_
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun s x => ¬ (∀ x, x ∈ Vs s → R x s) → x ∈ Vs s ∧ ¬ R x s) κ
    fun s _ => by
      by_cases h2 : ∀ x, x ∈ Vs s → R x s
      · exact ⟨∅, fun h3 => (h3 h2).elim⟩
      · push Not at h2
        obtain ⟨x, h2, h3⟩ := h2
        exact ⟨x, fun _ => ⟨h2, h3⟩⟩
  obtain ⟨y, hy, h2⟩ := hU.exists_const_Vs hN (F := app G)
    (hU.compl.ae_mono h1 fun s hs h3 => (hG s hs h3).1)
  obtain ⟨s, hs, ⟨h3, h4⟩, h5⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hU.omega_subset
    (hU.compl.ae_and hU.omega_subset h1 h2) (h y hy))
  exact (hG s hs h3).2 (h4 ▸ h5)

/-- For a normal ultrafilter on `κ`, almost all ordinals are strongly inaccessible cardinals. -/
theorem ae_isInacc : sep κ IsInacc ∈ U := by
  have hκO := hU.card.1
  have hord : ∀ x, x ∈ Vs κ → IsOrd x → x ∈ κ := fun x hx hO => ord_of_mem_Vs hU.isLim hO hx
  have h1 := hU.ae_diag hN (R := fun x s => IsOrd x → succ x ∈ s) fun x hx => by
    by_cases hO : IsOrd x
    · exact hU.compl.ae_mono (hU.ae_gt (hU.isLim.2.2 _ (hord x hx hO))) fun s _ hs _ => hs
    · exact hU.compl.ae_of_forall fun s _ h => (hO h).elim
  have h2 := hU.ae_diag hN (R := fun x s => IsOrd x → SizeLt (power x) s) fun x hx => by
    by_cases hO : IsOrd x
    · obtain ⟨μ, hμ, h2⟩ := hU.isInacc.2.2 x (hord x hx hO)
      exact hU.compl.ae_mono (hU.ae_gt hμ) fun s _ hs _ => ⟨μ, hs, h2⟩
    · exact hU.compl.ae_of_forall fun s _ h => (hO h).elim
  have h3 := hU.ae_diag hN (R := fun x s => IsOrd x → ∀ f, IsFunc f x s →
      ∃ β, β ∈ s ∧ ∀ ξ, ξ ∈ x → app f ξ ∈ β) fun x hx => by
    by_cases hO : IsOrd x
    · have hxκ := hord x hx hO
      refine (hU.compl.ae_or_not _).resolve_right fun h3 => ?_
      obtain ⟨G, -, hG⟩ := exists_fn (R := fun s f => ¬ (IsOrd x → ∀ f, IsFunc f x s →
          ∃ β, β ∈ s ∧ ∀ ξ, ξ ∈ x → app f ξ ∈ β) → IsFunc f x s ∧
            ¬ ∃ β, β ∈ s ∧ ∀ ξ, ξ ∈ x → app f ξ ∈ β) κ fun s _ => by
        by_cases h4 : ∀ f, IsFunc f x s → ∃ β, β ∈ s ∧ ∀ ξ, ξ ∈ x → app f ξ ∈ β
        · exact ⟨∅, fun h5 => (h5 fun _ => h4).elim⟩
        · push Not at h4
          obtain ⟨f, h4, h5⟩ := h4
          exact ⟨f, fun _ => ⟨h4, by push Not; exact h5⟩⟩
      -- the functions agree almost everywhere with one function, which is bounded
      obtain ⟨H, hH, hH'⟩ := exists_fn (R := fun ξ y => y ∈ κ ∧
          sep κ (fun s => app (app G s) ξ = y) ∈ U) x fun ξ hξ => by
        have h4 := hU.compl.ae_mono h3 (Q := fun s => app (app G s) ξ ∈ s) fun s hs h4 =>
          (hG s hs h4).1.app_mem hξ
        obtain ⟨y, hy, h5⟩ := hU.exists_const_Vs hN (F := fun s => app (app G s) ξ)
          (hU.compl.ae_mono h4 fun s hs h5 => ord_subset_Vs_self (hκO.mem hs) _ h5)
        obtain ⟨s, hs, h6, h7⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hU.omega_subset h4 h5)
        exact ⟨y, h7 ▸ hκO.trans h6 hs, h5⟩
      obtain ⟨β, hβ, h4⟩ := hU.isReg.2 x hxκ H (hH.isFunc fun ξ hξ => (hH' ξ hξ).1)
      obtain ⟨s, hs, ⟨h5, h6⟩, h7⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hU.omega_subset
        (hU.compl.ae_and hU.omega_subset h3 (hU.compl.ball
          (R := fun ξ s => app (app G s) ξ = app H ξ) ⟨x, hxκ, .refl _⟩ fun ξ hξ => (hH' ξ hξ).2))
        (hU.ae_gt hβ))
      exact (hG s hs h5).2 ⟨β, h7, fun ξ hξ => by rw [h6 ξ hξ]; exact h4 ξ hξ⟩
    · exact hU.compl.ae_of_forall fun s _ h => (hO h).elim
  refine hU.compl.ae_mono (hU.compl.ae_and hU.omega_subset (hU.compl.ae_and hU.omega_subset h1 h2)
    (hU.compl.ae_and hU.omega_subset h3 (hU.ae_gt hU.omega_mem))) fun s hs h4 => ?_
  obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h4
  have hsO := hκO.mem hs
  have hV : ∀ x, x ∈ s → x ∈ Vs s ∧ IsOrd x := fun x hx =>
    ⟨ord_subset_Vs_self hsO x hx, hsO.mem hx⟩
  exact ⟨⟨⟨hsO, ⟨_, h7⟩, fun x hx => h4 x (hV x hx).1 (hV x hx).2⟩, fun x hx f hf =>
    h6 x (hV x hx).1 (hV x hx).2 f hf⟩, h7, fun x hx => h5 x (hV x hx).1 (hV x hx).2⟩

end IsMeasOn

end Larson2012
