module

public import Larson2012.Basic.SetTheory.ConstructibleFragment
public import Larson2012.Basic.SetTheory.ExtensionalCollapse
public import Larson2012.StationaryTower.CriticalPointLemmas

/-!
# Generic ultrapowers of a model of `V = L`

The steps of the proof of Remark 1.22. If `V = L`, then every subset `x` of an infinite cardinal `γ`
is an element of a transitive set `A` of size `γ` that satisfies the fragment `lSent` of `V = L`
(`exists_coded_model`). If a subset `u` of `γ` belongs to `Ult(V, G)`, then such a set `A ∋ u`
exists in `Ult(V, G)`, coded by a function on `j(γ)`. If `j(γ) = j[γ]`, then `V[G]` has the
relation on `γ` that codes the membership relation of `A` (`exists_ext_rel`). If this relation is
wellfounded in `V[G]`, then its collapse is a transitive set of `V[G]` that satisfies `lSent`, so that `u` is
constructible and `u ∈ V` (`exists_eq_j_of_isCodedModel`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012.Crit

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set `A` is transitive, satisfies the fragment `lSent` of `V = L`, and has the element `x`.
It is the image of `γ` under the function `h`, and `r` is a function from `γ` to `γ⁺` that preserves
the membership relation of the values of `h`. -/
def IsCodedModel {V : Type u} [L.Structure V] [IsZF V] (γ x A h r : V) : Prop :=
  IsLModel A ∧ x ∈ A ∧ (∀ ξ, ξ ∈ γ → app h ξ ∈ A) ∧
    (∀ y, y ∈ A → ∃ ξ, ξ ∈ γ ∧ y = app h ξ) ∧ (∀ ξ, ξ ∈ γ → app r ξ ∈ csucc γ) ∧
    ∀ ξ η, ξ ∈ γ → η ∈ γ → app h ξ ∈ app h η → app r ξ ∈ app r η

/-- If `V = L`, then every subset of an infinite cardinal `γ` belongs to a coded model. -/
theorem exists_coded_model (hL : ∀ x : V, InL ∅ x) {γ x : V} (hγ : IsOrd γ) (hω : omega ⊆ γ)
    (hx : x ⊆ γ) : ∃ A h r, IsCodedModel γ x A h r := by
  have hS : IsTrans (γ ∪ upair x x) := fun y hy z hz => by
    rcases mem_union.1 hy with hy | hy
    · exact mem_union.2 (.inl (hγ.1 y hy z hz))
    · rw [mem_upair, or_self] at hy
      exact mem_union.2 (.inl (hx z (hy ▸ hz)))
  obtain ⟨A, hA, hSA, hAγ⟩ := exists_isLModel hL hγ hω hS (union_leC_ord hγ hω
    (.refl γ) (upair_self_leC x (hω _ empty_mem_omega)))
  have hxA : x ∈ A := hSA _ (mem_union.2 (.inr (by simp)))
  obtain ⟨g, h1, h2⟩ := exists_onto_of_leC (nonempty_iff.2 ⟨x, hxA⟩) (Subset.refl A) hAγ
  -- the rank of `A` is less than `γ⁺`
  have hrk : rk A ∈ csucc γ := by
    have h3 : ∀ y, y ∈ A → rk y ⊆ repl A rk := fun y => by
      refine mem_induction (P := fun y => y ∈ A → rk y ⊆ repl A rk) (by prove_def)
        (fun y ih hy α hα => ?_) y
      obtain ⟨z, hz, h3⟩ := mem_rk.1 hα
      have hzA := hA.1 y hy z hz
      rcases mem_succ.1 h3 with h3 | rfl
      · exact ih z hz hzA α h3
      · exact (mem_repl (by prove_def)).2 ⟨z, hzA, rfl⟩
    refine mem_csucc.2 ⟨isOrd_rk A,
      (leC_of_subset fun α hα => ?_).trans ((repl_leC A (F := rk)).trans hAγ)⟩
    obtain ⟨z, hz, h4⟩ := mem_rk.1 hα
    rcases mem_succ.1 h4 with h4 | rfl
    · exact h3 z hz α h4
    · exact (mem_repl (by prove_def)).2 ⟨z, hz, rfl⟩
  have hr : ∀ ξ, ξ ∈ γ → app (lam γ fun ξ => rk (app g ξ)) ξ = rk (app g ξ) :=
    fun ξ hξ => app_lam hξ
  refine ⟨A, g, lam γ fun ξ => rk (app g ξ), hA, hxA, h1,
    fun y hy => ?_, fun ξ hξ => ?_, fun ξ η hξ hη h3 => ?_⟩
  · obtain ⟨ξ, hξ, h3⟩ := h2 y hy
    exact ⟨ξ, hξ, h3.symm⟩
  · rw [hr ξ hξ]; exact (isOrd_csucc γ).trans (rk_mem (h1 ξ hξ)) hrk
  · rw [hr ξ hξ, hr η hη]; exact rk_mem h3

variable {o : Option V} {α : V} {h : Suits o α} {G : Generic (towF o α h)}

/-- A definable relation between an element of the ultrapower and the values `j(ξ)`, for `ξ ∈ A`,
is a set of `V[G]`. -/
theorem exists_ext_rel {P : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hP : UP.{u} P)
    (v : (uf G).Ult) (A : V) : ∃ E : G.Ext, ∀ ξ η, opair (G.chkEmb ξ) (G.chkEmb η) ∈ E ↔
      ξ ∈ A ∧ η ∈ A ∧ P ⟨(uf G).Ult⟩ ![v, (uf G).j ξ, (uf G).j η] := by
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl v
  obtain ⟨Q, hQ⟩ : ∃ Q : V → V → V → Prop, ∀ X ξ η, Q X ξ η ↔ P ⟨V⟩ ![app f X, ξ, η] :=
    ⟨_, fun _ _ _ => .rfl⟩
  have hQd : ∀ {n : ℕ} {t₁ t₂ t₃ : (Fin n → V) → V}, DT t₁ → DT t₂ → DT t₃ →
      DP fun c => Q (t₁ c) (t₂ c) (t₃ c) := fun {n t₁ t₂ t₃} h1 h2 h3 => by
    refine DP.congr (P := fun c => P ⟨V⟩ fun i =>
      (![fun c => app f (t₁ c), t₂, t₃] : Fin 3 → (Fin n → V) → V) i c)
      ((hP.dp ⟨V⟩).subst fun i => ?_) fun c =>
        (hQ _ _ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
    · fin_cases i
      · change DT fun c => app f (t₁ c); prove_def
      · exact h2
      · exact h3
    · fin_cases i <;> rfl
  have hE : ∀ ξ η, P ⟨(uf G).Ult⟩ ![cl G f, (uf G).j ξ, (uf G).j η] ↔
      OnLevel G (sUnion a) (sep a fun X => Q X ξ η) := fun ξ η => by
    have h1 := up_cl_iff_sep hP (f := ![f, lam a fun _ => ξ, lam a fun _ => η]) ha (fun i => by
      fin_cases i
      · exact hf
      · exact isFn_lam a
      · exact isFn_lam a)
    have h2 : (fun i => cl G ((![f, lam a fun _ => ξ, lam a fun _ => η] : Fin 3 → V) i)) =
        ![cl G f, (uf G).j ξ, (uf G).j η] := funext fun i => by
      fin_cases i
      · rfl
      · exact cl_const ha ξ
      · exact cl_const ha η
    have h3 : ∀ X, X ∈ a → ((fun i => app ((![f, lam a fun _ => ξ, lam a fun _ => η] :
        Fin 3 → V) i) X) = ![app f X, ξ, η]) := fun X hX => funext fun i => by
      fin_cases i
      · rfl
      · exact app_lam hX
      · exact app_lam hX
    rw [h2] at h1
    rw [h1]
    refine iff_of_eq (congrArg _ (ext fun X => ?_))
    rw [mem_sep ((hP.dp ⟨V⟩).subst (t := fun i c => app
      ((![f, lam a fun _ => ξ, lam a fun _ => η] : Fin 3 → V) i) (c 0)) fun i => by prove_def),
      mem_sep (by prove_def)]
    exact and_congr_right fun hX => by rw [hQ, h3 X hX]
  let τ : V := sep (prod (prod A A) (tow o α)) fun z => ∃ ξ η p, z = opair (opair ξ η) p ∧
    p = sep a (fun X => Q X ξ η) ∧ sUnion p = sUnion a
  have hτ : ∀ ξ η p, opair (opair ξ η) p ∈ τ ↔ ξ ∈ A ∧ η ∈ A ∧ p ∈ tow o α ∧
      p = sep a (fun X => Q X ξ η) ∧ sUnion p = sUnion a := fun ξ η p => by
    rw [mem_sep (by prove_def), opair_mem_prod, opair_mem_prod]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ξ', η', p', h4, h5⟩
      obtain ⟨h6, rfl⟩ := opair_inj.1 h4
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
      exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, ξ, η, p, rfl, h4⟩
  refine ⟨G.sel τ, fun ξ η => ?_⟩
  rw [G.mem_sel, hE]
  constructor
  · rintro ⟨z, p, h1, hp, h2⟩
    have h3 : opair ξ η = z := G.chkEmb.inj ((G.chkEmb.map_opair ξ η).trans h2)
    subst h3
    obtain ⟨h4, h5, -, h6, h7⟩ := (hτ ξ η p).1 h1
    exact ⟨h4, h5, h6 ▸ hp, h6 ▸ h7⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, _, (hτ ξ η _).2 ⟨h1, h2, gen_mem_tow h3, rfl, h4⟩, h3,
      (G.chkEmb.map_opair ξ η).symm⟩

/-- The value of `[f]_G` at `j(ξ)` is represented by `X ↦ f(X)(ξ)`. -/
theorem app_cl_j {a f : V} (ha : a ∈ G) (hf : IsFn f a) (ξ : V) :
    app (cl G f) ((uf G).j ξ) = cl G (lam a fun X => app (app f X) ξ) := by
  have h1 := (up_cl_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up)
    (f := ![lam a fun X => app (app f X) ξ, f, lam a fun _ => ξ]) (a := fun _ => a)
    (fun _ => ha) (fun i => by
      fin_cases i
      · exact isFn_lam a
      · exact hf
      · exact isFn_lam a)).2 ⟨a, ha, fun _ => .refl a, fun X hX => by
        have h2 : X ∩ sUnion a = X := inter_eq_left_of (subset_sUnion hX)
        change app (lam a fun X => app (app f X) ξ) (X ∩ sUnion a) =
          app (app f (X ∩ sUnion a)) (app (lam a fun _ => ξ) (X ∩ sUnion a))
        rw [h2, app_lam hX, app_lam hX]⟩
  change cl G (lam a fun X => app (app f X) ξ) = app (cl G f) (cl G (lam a fun _ => ξ)) at h1
  rw [h1, cl_const ha]

/-- Let `u ⊆ j(γ)` belong to a coded model in `Ult(V, G)`, where `j(γ) = j[γ]`. If `V[G]` has no
descending sequence through `j(γ⁺)`, then `u = j(x)` for some `x ∈ V`. -/
theorem exists_eq_j_of_isCodedModel {γ : V} (hγ : IsOrd γ) (hF : Full (uf G) γ)
    {u A g r : (uf G).Ult} (hu : u ⊆ (uf G).j γ) (hA : IsCodedModel ((uf G).j γ) u A g r)
    (hwf : ¬ IllFounded G ((uf G).j (csucc γ))) : ∃ x, u = (uf G).j x := by
  classical
  obtain ⟨hAL, huA, h1, h2, h3, h4⟩ := hA
  let e := G.chkEmb
  have hj : ∀ ξ, ξ ∈ γ → (uf G).j ξ ∈ (uf G).j γ := fun ξ hξ => (j_mem _).2 hξ
  have hsurj : ∀ y, y ∈ A → ∃ ρ, ρ ∈ γ ∧ y = app g ((uf G).j ρ) := fun y hy => by
    obtain ⟨ξ, hξ, rfl⟩ := h2 y hy
    obtain ⟨ρ, hρ, rfl⟩ := hF ξ hξ
    exact ⟨ρ, hρ, rfl⟩
  obtain ⟨E, hE⟩ := exists_ext_rel (P := fun _ c => app (c 0) (c 1) ∈ app (c 0) (c 2))
    (by prove_up) g γ
  obtain ⟨Q, hQ⟩ := exists_ext_rel (P := fun _ c => c 1 = app (c 0) (c 2)) (by prove_up) g γ
  change ∀ ξ η, opair (e ξ) (e η) ∈ E ↔
    ξ ∈ γ ∧ η ∈ γ ∧ app g ((uf G).j ξ) ∈ app g ((uf G).j η) at hE
  change ∀ ξ η, opair (e ξ) (e η) ∈ Q ↔ ξ ∈ γ ∧ η ∈ γ ∧ (uf G).j ξ = app g ((uf G).j η) at hQ
  by_cases hE0 : ∀ B, B ⊆ e γ → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ opair y x ∈ E
  · -- the collapse of the relation `E`
    have hEeq : ∀ ξ η, ξ ∈ γ → η ∈ γ → (∀ w, w ∈ e γ → (opair w (e ξ) ∈ E ↔ opair w (e η) ∈ E)) →
        app g ((uf G).j ξ) = app g ((uf G).j η) := fun ξ η hξ hη h5 => ext fun v => by
      constructor
      · intro hv
        obtain ⟨ρ, hρ, rfl⟩ := hsurj v (hAL.1 _ (h1 _ (hj ξ hξ)) v hv)
        exact ((hE ρ η).1 ((h5 _ (e.mem_iff.2 hρ)).1 ((hE ρ ξ).2 ⟨hρ, hξ, hv⟩))).2.2
      · intro hv
        obtain ⟨ρ, hρ, rfl⟩ := hsurj v (hAL.1 _ (h1 _ (hj η hη)) v hv)
        exact ((hE ρ ξ).1 ((h5 _ (e.mem_iff.2 hρ)).2 ((hE ρ η).2 ⟨hρ, hη, hv⟩))).2.2
    obtain ⟨c, hc, hc'⟩ := exists_collapse_ext (S := e γ) (R := fun y x => opair y x ∈ E)
      (by prove_def) hE0 fun x y z hx hy hz h5 h6 => by
        obtain ⟨ξ, hξ, rfl⟩ := e.mem_map.1 hx
        obtain ⟨η, hη, rfl⟩ := e.mem_map.1 hy
        obtain ⟨ζ, hζ, rfl⟩ := e.mem_map.1 hz
        have h7 := ((hE ξ ζ).1 h6).2.2
        rw [hEeq ξ η hξ hη h5] at h7
        exact (hE η ζ).2 ⟨hη, hζ, h7⟩
    -- the image of the collapse is isomorphic to `A`
    let f : (uf G).Ult → G.Ext := fun v =>
      if hv : ∃ ρ, ρ ∈ γ ∧ v = app g ((uf G).j ρ) then app c (e hv.choose) else ∅
    have hf : ∀ ξ, ξ ∈ γ → f (app g ((uf G).j ξ)) = app c (e ξ) := fun ξ hξ => by
      have hv : ∃ ρ, ρ ∈ γ ∧ app g ((uf G).j ξ) = app g ((uf G).j ρ) := ⟨ξ, hξ, rfl⟩
      obtain ⟨h5, h6⟩ := hv.choose_spec
      have h7 : f (app g ((uf G).j ξ)) = app c (e hv.choose) := dite_eq_left hv
      rw [h7]
      refine ext fun z => ?_
      rw [hc _ (e.mem_iff.2 h5), hc _ (e.mem_iff.2 hξ)]
      refine exists_congr fun y => and_congr_right fun hy => and_congr_left fun _ => ?_
      obtain ⟨ζ, hζ, rfl⟩ := e.mem_map.1 hy
      rw [hE, hE, ← h6]
      exact and_congr_right fun _ => and_congr_left fun _ => iff_of_true h5 hξ
    have hN : ∀ y, y ∈ repl (e γ) (app c) ↔ ∃ ξ, ξ ∈ γ ∧ y = app c (e ξ) := fun y => by
      rw [mem_repl (by prove_def)]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨ξ, hξ, rfl⟩ := e.mem_map.1 hx
        exact ⟨ξ, hξ, rfl⟩
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨_, e.mem_iff.2 hξ, rfl⟩
    have hNt : IsTrans (repl (e γ) (app c)) := fun y hy z hz => by
      obtain ⟨ξ, hξ, rfl⟩ := (hN y).1 hy
      obtain ⟨w, hw, -, rfl⟩ := (hc _ (e.mem_iff.2 hξ) z).1 hz
      obtain ⟨ζ, hζ, rfl⟩ := e.mem_map.1 hw
      exact (hN _).2 ⟨ζ, hζ, rfl⟩
    have hNL : IsLModel (repl (e γ) (app c)) := by
      refine hAL.iso hNt (f := f) (fun x hx => ?_) (fun y hy => ?_) fun x y hx hy => ?_
      · obtain ⟨ξ, hξ, rfl⟩ := hsurj x hx
        exact (hN _).2 ⟨ξ, hξ, hf ξ hξ⟩
      · obtain ⟨ξ, hξ, rfl⟩ := (hN y).1 hy
        exact ⟨_, h1 _ (hj ξ hξ), (hf ξ hξ).symm⟩
      · obtain ⟨ξ, hξ, rfl⟩ := hsurj x hx
        obtain ⟨η, hη, rfl⟩ := hsurj y hy
        rw [hf ξ hξ, hf η hη, hc' _ _ (e.mem_iff.2 hη) (e.mem_iff.2 hξ), hE]
        exact ⟨fun h5 => h5.2.2, fun h5 => ⟨hξ, hη, h5⟩⟩
    -- the collapse is the identity on `γ`
    have hid : ∀ v, ∀ x, opair v x ∈ Q → x ∈ e γ → v ∈ e γ → app c x = v := fun v => by
      refine mem_induction (P := fun v => ∀ x, opair v x ∈ Q → x ∈ e γ → v ∈ e γ → app c x = v)
        (by prove_def) (fun v ih x hvx hx hv => ?_) v
      obtain ⟨η, hη, rfl⟩ := e.mem_map.1 hv
      obtain ⟨ξ, hξ, rfl⟩ := e.mem_map.1 hx
      have h5 := ((hQ η ξ).1 hvx).2.2
      refine ext fun z => ?_
      rw [hc _ hx]
      constructor
      · rintro ⟨y, hy, hyx, rfl⟩
        obtain ⟨ζ, hζ, rfl⟩ := e.mem_map.1 hy
        have h6 := ((hE ζ ξ).1 hyx).2.2
        rw [← h5] at h6
        obtain ⟨η', hη', h7⟩ :=
          hF _ (((j_isOrd _).2 hγ).trans h6 (hj η hη))
        have h8 : η' ∈ η := (j_mem (uf G)).1 (h7 ▸ h6)
        rw [ih _ (e.mem_iff.2 h8) _ ((hQ η' ζ).2 ⟨hη', hζ, h7.symm⟩) hy (e.mem_iff.2 hη')]
        exact e.mem_iff.2 h8
      · intro hz
        obtain ⟨η', h6, rfl⟩ := e.mem_map.1 hz
        have hη' : η' ∈ γ := hγ.trans h6 hη
        have h7 : (uf G).j η' ∈ app g ((uf G).j ξ) := h5 ▸ (j_mem (uf G)).2 h6
        obtain ⟨ζ, hζ, h8⟩ := hsurj _ (hAL.1 _ (h1 _ (hj ξ hξ)) _ h7)
        have h9 := e.mem_iff.2 hζ
        exact ⟨e ζ, h9, (hE ζ ξ).2 ⟨hζ, hξ, h8 ▸ h7⟩,
          (ih _ hz _ ((hQ η' ζ).2 ⟨hη', hζ, h8⟩) h9 (e.mem_iff.2 hη')).symm⟩
    -- the collapse of `u` is constructible in `V[G]`
    obtain ⟨ξ, hξ, rfl⟩ := hsurj u huA
    obtain ⟨δ, -, hδ, h5⟩ := hNL.exists_level ((hN _).2 ⟨ξ, hξ, rfl⟩)
    obtain ⟨y, hy⟩ : ∃ y, app c (e ξ) = e y :=
      e.exists_of_inL (fun _ hα => G.exists_eq_chk_of_isOrd hα) (X := ∅)
        (e.map_empty.symm ▸ ⟨δ, hδ, h5⟩)
    refine ⟨γ ∩ y, ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · obtain ⟨η, hη, rfl⟩ := hF v (hu v hv)
      obtain ⟨ζ, hζ, h6⟩ := hsurj _ (hAL.1 _ huA _ hv)
      have h7 := hid _ _ ((hQ η ζ).2 ⟨hη, hζ, h6⟩) (e.mem_iff.2 hζ) (e.mem_iff.2 hη)
      have h8 : e η ∈ app c (e ξ) := (hc _ (e.mem_iff.2 hξ) _).2
        ⟨e ζ, e.mem_iff.2 hζ, (hE ζ ξ).2 ⟨hζ, hξ, h6 ▸ hv⟩, h7.symm⟩
      rw [hy] at h8
      exact (j_mem _).2 (mem_inter.2 ⟨hη, e.mem_iff.1 h8⟩)
    · rw [j_inter] at hv
      obtain ⟨η, hη, rfl⟩ := hF v (mem_inter.1 hv).1
      have h6 : e η ∈ app c (e ξ) := hy ▸ e.mem_iff.2 ((j_mem _).1 (mem_inter.1 hv).2)
      obtain ⟨w, hw, hwx, h7⟩ := (hc _ (e.mem_iff.2 hξ) _).1 h6
      obtain ⟨ζ, hζ, rfl⟩ := e.mem_map.1 hw
      have h8 := ((hE ζ ξ).1 hwx).2.2
      obtain ⟨η', hη', h9⟩ := hF _ (hu _ h8)
      have h10 := hid _ _ ((hQ η' ζ).2 ⟨hη', hζ, h9.symm⟩) hw (e.mem_iff.2 hη')
      rw [← h7] at h10
      obtain rfl := e.inj h10
      exact h9 ▸ h8
  · -- a descending sequence for `E` gives one through `j(γ⁺)`
    push Not at hE0
    obtain ⟨B, hB, h0, h5⟩ := hE0
    obtain ⟨s, -, hs, hs'⟩ := exists_descending (R := fun y x => opair y x ∈ E) (by prove_def) h0 h5
    refine (hwf ?_).elim
    have hω : ∀ k, k ∈ (omega : V) → e k ∈ (omega : G.Ext) := fun k hk => by
      rw [← e.map_omega]; exact e.mem_iff.2 hk
    have hρ : ∀ k, ∃ ξ, k ∈ (omega : V) → ξ ∈ γ ∧ app s (e k) = e ξ := fun k => by
      by_cases hk : k ∈ (omega : V)
      · obtain ⟨ξ, hξ, h6⟩ := e.mem_map.1 (hB _ (hs _ (hω k hk)))
        exact ⟨ξ, fun _ => ⟨hξ, h6⟩⟩
      · exact ⟨∅, fun h => (hk h).elim⟩
    choose ρ hρ using hρ
    obtain ⟨a, r₀, ha, hr₀, rfl⟩ := exists_cl r
    let R : V := lam γ fun ξ => lam a fun X => app (app r₀ X) ξ
    have hR : ∀ ξ, ξ ∈ γ → app R ξ = lam a fun X => app (app r₀ X) ξ := fun ξ hξ => app_lam hξ
    have hRc : ∀ ξ, ξ ∈ γ → cl G (app R ξ) = app (cl G r₀) ((uf G).j ξ) := fun ξ hξ => by
      rw [hR ξ hξ, app_cl_j ha hr₀]
    refine ⟨lam omega fun k => app (e R) (app s k), isFn_lam _, fun k => app R (ρ k),
      fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
    · rw [app_lam (hω k hk), (hρ k hk).2]
      exact (e.map_app R (ρ k)).symm
    · refine ⟨a, ha, ?_⟩
      change IsFn (app R (ρ k)) a
      rw [hR _ (hρ k hk).1]
      exact isFn_lam a
    · have h6 := (hρ ∅ empty_mem_omega).1
      change cl G (app R (ρ ∅)) ∈ _
      rw [hRc _ h6, j_csucc]
      exact h3 _ (hj _ h6)
    · have h6 := (hρ k hk).1
      have h7 := (hρ _ (succ_mem_omega hk)).1
      change cl G (app R (ρ (succ k))) ∈ cl G (app R (ρ k))
      rw [hRc _ h6, hRc _ h7]
      refine h4 _ _ (hj _ h7) (hj _ h6) ?_
      have h8 := hs' _ (hω k hk)
      have h9 : succ (e k) = e (succ k) := (e.map_succ k).symm
      rw [h9, (hρ k hk).2, (hρ _ (succ_mem_omega hk)).2] at h8
      exact ((hE _ _).1 h8).2.2

end Larson2012.Crit
