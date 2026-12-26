module

public import Larson2012.Wellfoundedness.ExistsCollapse

/-!
# The collapse of a level of a generic ultrapower

The generic ultrapower `Ult(V, G)` need not be wellfounded. If `j(ζ) = γ` for an ordinal `γ` below
the height of the tower, then its level `V_{j(ζ)}` is wellfounded, because the ranks of its elements
are ordinals below `γ`. It is isomorphic to a transitive set of `V[G]`, by a map that sends `wf G x`
to `x` for `x ∈ V_γ` (`exists_level_collapse`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α ζ γ : V} {h : Suits o α}
  {G : Generic (towF o α h)}

theorem eq_lam_of_isFn {f a : V} (hf : IsFn f a) : lam a (app f) = f :=
  (isFn_lam a).ext hf fun _ hx => app_lam hx

theorem j_succ (x : V) : (uf G).j (succ x) = succ ((uf G).j x) :=
  ((up_j_iff (P := fun M (c : Fin 2 → M) => c 1 = succ (c 0)) (by prove_up) (uf G)
    ![x, succ x]).2 rfl)

theorem j_Vs (x : V) : (uf G).j (Vs x) = Vs ((uf G).j x) :=
  ((up_j_iff (P := fun M (c : Fin 2 → M) => c 1 = Vs (c 0)) (by prove_up) (uf G)
    ![x, Vs x]).2 rfl)

/-- Equality of classes in the generic extension. -/
theorem eqr_gen_iff {f g : V} (hf : IsFn f (dom f)) (hg : IsFn g (dom g)) (hfG : dom f ∈ G)
    (hgG : dom g ∈ G) : Eqr G.gen (G.chkEmb f) (G.chkEmb g) ↔ cl G f = cl G g := by
  rw [cl_eq_cls hfG hf, cl_eq_cls hgG hg]
  exact G.eqr_gen.trans (TowerUF.cls_eq (f := fncOf G hfG hf) (g := fncOf G hgG hg)).symm

/-- The rank of the class of a function is represented by the ranks of its values. -/
theorem rk_cl {f a : V} (ha : a ∈ G) (hf : IsFn f a) :
    rk (cl G f) = cl G (lam a fun Y => rk (app f Y)) := by
  have h1 := ut_lam (t := fun _ (c : Fin 1 → _) => rk (c 0)) (by prove_up) ha (F := fun _ => app f)
    fun _ => (by prove_def : DT fun c : Fin 1 → V => app f (c 0))
  rwa [eq_lam_of_isFn hf] at h1

/-- The class of a function with values in `V_{ζ+1}` has a rank at most `j(ζ)`. -/
theorem exists_rk_cl_eq {f : V} (hγ : γ ∈ α) (hj : (uf G).j ζ = wf G γ)
    (hf : f ∈ fnS (tow o α) (Vs (succ ζ))) (hfG : dom f ∈ G) :
    ∃ ξ, ξ ∈ succ γ ∧ rk (cl G f) = wf G ξ := by
  have hγV := ord_mem_Vs h.lim (h.lim.2.2 _ hγ)
  have hf' := (mem_fnS.1 hf).2
  have h1 : cl G (lam (dom f) (app f)) ∈ cl G (lam (dom f) fun _ => Vs (succ ζ)) :=
    (cl_mem_iff hfG hfG (isFn_lam _) (isFn_lam _)).2 ⟨_, hfG, .refl _, .refl _, fun Y hY => by
      have h2 : Y ∩ sUnion (dom f) = Y := ext fun z => by
        rw [mem_inter]; exact and_iff_left_of_imp fun hz => mem_sUnion.2 ⟨Y, hY, hz⟩
      rw [h2, app_lam hY, app_lam hY]
      exact hf'.2 Y hY⟩
  rw [eq_lam_of_isFn hf'.1, cl_const hfG, j_Vs, j_succ, hj, ← wf_succ (ord_mem_Vs h.lim hγ),
    mem_Vs (isOrd_wf (h.lim.1.mem (h.lim.2.2 _ hγ))).1] at h1
  exact (mem_wf hγV).1 h1

/-- If `j(ζ) = γ` for an ordinal `γ < α`, then the relation of membership of the classes of the
functions with values in `V_{ζ+1}` has a Mostowski collapse in `V[G]`: a set of such functions has
an element whose class has minimal rank, and these ranks are represented by the functions
`Y ↦ ot(Y ∩ ξ)`, `ξ ≤ γ`. -/
theorem exists_isColl_level (hζ : IsOrd ζ) (hγ : γ ∈ α) (hj : (uf G).j ζ = wf G γ) :
    ∃ c, IsColl G.gen (G.chkEmb (fnS (tow o α) (Vs (succ ζ)))) c := by
  let i := G.chkEmb
  have hγα : succ γ ∈ α := h.lim.2.2 _ hγ
  have hγV := ord_mem_Vs h.lim hγα
  obtain ⟨S, hS⟩ : ∃ S, S = fnS (tow o α) (Vs (succ ζ)) := ⟨_, rfl⟩
  have hfn : ∀ f, f ∈ S → IsFn f (dom f) := fun f hf => (mem_fnS.1 (hS ▸ hf)).2.1
  rw [← hS]
  let R : G.Ext → G.Ext → Prop := fun f f' => dom f ∈ G.gen ∧ dom f' ∈ G.gen ∧ Er G.gen f f'
  -- the ranks, and the functions that represent the ordinals
  obtain ⟨F, hF⟩ : ∃ F : V, ∀ f, f ∈ S → app F f = lam (dom f) fun Y => rk (app f Y) :=
    ⟨lam S fun f => lam (dom f) fun Y => rk (app f Y), fun f hf => app_lam hf⟩
  obtain ⟨a, ha, haγ⟩ := gen_exists_subset G hγV
  obtain ⟨W, hW⟩ : ∃ W : V, ∀ ξ, ξ ∈ succ γ → app W ξ = lam a fun Y => ot (Y ∩ ξ) :=
    ⟨lam (succ γ) fun ξ => lam a fun Y => ot (Y ∩ ξ), fun ξ hξ => app_lam hξ⟩
  have hdF : ∀ f, f ∈ S → dom (app F f) = dom f := fun f hf => by
    rw [hF f hf]; exact (isFn_lam _).dom_eq
  have hdW : ∀ ξ, ξ ∈ succ γ → dom (app W ξ) = a := fun ξ hξ => by
    rw [hW ξ hξ]; exact (isFn_lam _).dom_eq
  have key : ∀ f ξ, f ∈ S → dom f ∈ G → ξ ∈ succ γ →
      (Eqr G.gen (app (i F) (i f)) (app (i W) (i ξ)) ↔ rk (cl G f) = wf G ξ) :=
    fun f ξ hf hfG hξ => by
      rw [← i.map_app, ← i.map_app, eqr_gen_iff _ _ (by rwa [hdF f hf]) (by rwa [hdW ξ hξ]), hF f hf,
        ← rk_cl hfG (hfn f hf), hW ξ hξ, ← wf_ord_eq_cl ha (h.lim.1.mem (h.lim.1.trans hξ hγα))
          (Subset.trans ((h.lim.1.mem hγα).1 _ hξ) haγ)]
      · rw [hdF f hf, hF f hf]; exact isFn_lam _
      · rw [hdW ξ hξ, hW ξ hξ]; exact isFn_lam _
  have hex : ∀ f, f ∈ S → dom f ∈ G → ∃ ξ, ξ ∈ succ γ ∧ rk (cl G f) = wf G ξ := fun f hf hfG =>
    exists_rk_cl_eq hγ hj (hS ▸ hf) hfG
  obtain ⟨c, hc⟩ := exists_collapse (S := i S) (R := R) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ x, x ∈ B → ∃ f, x = i f ∧ f ∈ S ∧ dom f ∈ G := fun x hx => by
      obtain ⟨f, hf, rfl⟩ := i.mem_map.1 (hB x hx)
      obtain ⟨y, -, hy⟩ := hcon _ hx
      exact ⟨f, rfl, hf, Generic.dom_mem_gen.1 hy.2.1⟩
    obtain ⟨u, hu, ⟨x, hx, hxu⟩, hmin⟩ := exists_minimal (x := i (succ γ))
      (P := fun u => ∃ x, x ∈ B ∧ Eqr G.gen (app (i F) x) (app (i W) u)) (by
        obtain ⟨f, rfl, hf, hfG⟩ := h0 x₀ hx₀
        obtain ⟨ξ, hξ, h1⟩ := hex f hf hfG
        exact ⟨i ξ, i.mem_iff.2 hξ, _, hx₀, (key f ξ hf hfG hξ).2 h1⟩)
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hu
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    obtain ⟨f, rfl, hf, hfG⟩ := h0 x hx
    obtain ⟨g, rfl, hg, hgG⟩ := h0 y hy
    have h1 : cl G g ∈ cl G f := (cl_mem_iff hgG hfG (hfn g hg) (hfn f hf)).2
      (G.er_gen.1 hyx.2.2)
    obtain ⟨η, hη, h2⟩ := hex g hg hgG
    have h3 := rk_mem h1
    rw [h2, (key f ξ hf hfG hξ).1 hxu, wf_mem_wf_iff (h.mem_Vs_of_mem hη hγV)
      (h.mem_Vs_of_mem hξ hγV)] at h3
    exact hmin _ (i.mem_iff.2 h3) (i.mem_iff.2 hη) ⟨_, hy, (key g η hg hgG hη).2 h2⟩
  refine ⟨c, fun f hf hfJ z => (hc f hf z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, h1, rfl⟩; exact ⟨y, hy, h1.1, h1.2.2, rfl⟩
  · rintro ⟨y, hy, h1, h2, rfl⟩; exact ⟨y, hy, ⟨h1, hfJ, h2⟩, rfl⟩

/-- **The collapse of a level.** If `j(ζ) = γ` for an ordinal `γ < α`, then the level `V_{j(ζ)}` of
`Ult(V, G)` is isomorphic to a transitive part of `V[G]`, and the isomorphism identifies `wf G x`
with `x` for `x ∈ V_γ`. -/
theorem exists_level_collapse (hζ : IsOrd ζ) (hγ : γ ∈ α) (hj : (uf G).j ζ = wf G γ) :
    ∃ τ : EndEmb (setSub (Vs ((uf G).j ζ))) G.Ext,
      ∀ x, x ∈ Vs γ → ∀ hx : wf G x ∈ Vs ((uf G).j ζ), τ ⟨_, hx⟩ = G.chkEmb x := by
  let i := G.chkEmb
  obtain ⟨c, hc⟩ := exists_isColl_level hζ hγ hj
  have hN := isTrans_Vs hζ.succ
  have hζV : Vs ζ ∈ Vs (succ ζ) := by rw [Vs_succ hζ]; exact mem_power.2 (Subset.refl _)
  have h0 : ∃ x, x ∈ Vs (succ ζ) := ⟨_, hζV⟩
  have hjO : IsOrd ((uf G).j ζ) := hj ▸ (isOrd_wf (h.lim.1.mem hγ)).1
  have hjT := isTrans_Vs hjO
  -- representatives with values in `V_{ζ+1}`
  have hrep : ∀ x, x ∈ Vs ((uf G).j ζ) →
      ∃ f : (uf G).Fnc, f.val ∈ fnS (tow o α) (Vs (succ ζ)) ∧ (uf G).cls f = x := fun x hx => by
    obtain ⟨a, ha⟩ := G.exists_mem
    obtain ⟨f, rfl⟩ := (uf G).cls_surjective x
    have hd : dom (lam a fun _ => Vs ζ) = a := (isFn_lam _).dom_eq
    refine exists_fnS_of_mem hN h0 (f := fncOf G ha (isFn_lam a (F := fun _ => Vs ζ)))
      (mem_fnS.2 ⟨?_, ?_, fun Y hY => ?_⟩) ?_
    · exact hd.symm ▸ G.mem_P ha
    · exact hd.symm ▸ isFn_lam a
    · have hY : Y ∈ dom (lam a fun _ => Vs ζ) := hY
      rw [hd] at hY
      exact (app_lam (F := fun _ => Vs ζ) hY).symm ▸ hζV
    · rw [← cl_eq_cls, cl_const ha, j_Vs]; exact hx
  have hrep' : ∀ x : setSub (Vs ((uf G).j ζ)), ∃ f : (uf G).Fnc,
      f.val ∈ fnS (tow o α) (Vs (succ ζ)) ∧ (uf G).cls f = x := fun x => hrep x x.property
  choose r hrS hr using hrep'
  let τ : setSub (Vs ((uf G).j ζ)) → G.Ext := fun x => app c (i (r x).val)
  have hτ : ∀ (x : setSub (Vs ((uf G).j ζ))) (f : (uf G).Fnc),
      f.val ∈ fnS (tow o α) (Vs (succ ζ)) → (uf G).cls f = x → τ x = app c (i f.val) :=
    fun x f hf hfx => app_isColl_congr hc (hrS x) hf ((hr x).trans hfx.symm)
  have hmem : ∀ (x : setSub (Vs ((uf G).j ζ))) z, z ∈ τ x ↔ ∃ y, y ∈ x ∧ z = τ y := fun x z => by
    refine (mem_app_isColl hc (hrS x)).trans ⟨?_, ?_⟩
    · rintro ⟨f, hf, h1, rfl⟩
      rw [hr] at h1
      have h2 := hjT _ x.property _ h1
      exact ⟨⟨_, h2⟩, coe_mem_coe.1 h1, (hτ ⟨_, h2⟩ f hf rfl).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hrS y, by rw [hr, hr]; exact coe_mem_coe.2 hy, rfl⟩
  have hinj : Function.Injective τ := fun x y hxy => Subtype.ext (by
    rw [← hr x, ← hr y]
    exact app_isColl_inj hN h0 hc (hrS x) (hrS y) hxy)
  refine ⟨⟨τ, fun x y => ⟨fun h1 => ?_, fun h1 => (hmem y _).2 ⟨x, h1, rfl⟩⟩, hinj,
    fun x u hu => ?_⟩, ?_⟩
  · obtain ⟨z, hz, h2⟩ := (hmem y _).1 h1
    rwa [hinj h2]
  · obtain ⟨y, -, h1⟩ := (hmem x u).1 hu
    exact ⟨y, h1⟩
  -- the values at the elements of `V_γ`
  change ∀ x, x ∈ Vs γ → ∀ hx : wf G x ∈ Vs ((uf G).j ζ), τ ⟨_, hx⟩ = i x
  have hγO := h.lim.1.mem hγ
  have hT := isTrans_Vs hγO
  have hTV : Vs γ ∈ Vs α := Vs_mem_Vs h.lim hγ
  obtain ⟨a, ha, haT⟩ := gen_exists_subset G hTV
  let W : V := lam (Vs γ) fun t => lam a fun Y => col (Vs γ ∩ Y) t
  have hW : ∀ t, t ∈ Vs γ → app W t = lam a fun Y => col (Vs γ ∩ Y) t := fun t ht => app_lam ht
  have key : ∀ t (f : (uf G).Fnc), t ∈ Vs γ →
      (Eqr G.gen (i f.val) (app (i W) (i t)) ↔ (uf G).cls f = wf G t) := fun t f ht => by
    have h1 : dom f.val = f.dm := f.isFn.dom_eq
    have h2 : dom (app W t) = a := by rw [hW t ht]; exact (isFn_lam _).dom_eq
    rw [← i.map_app, eqr_gen_iff (h1.symm ▸ f.isFn) ?_ (h1.symm ▸ f.dm_mem) (h2.symm ▸ ha), hW t ht,
      ← wf_eq_cl_col hT ht ha haT, cl_eq_cls f.dm_mem f.isFn]
    · rfl
    · rw [h2, hW t ht]; exact isFn_lam _
  intro x₀ hx₀ hx₀'
  by_contra hcon
  obtain ⟨u, hu, ⟨x, hx, hxG, h1, h2⟩, hmin⟩ := exists_minimal (x := i (Vs γ))
    (P := fun t => ∃ f, f ∈ i (fnS (tow o α) (Vs (succ ζ))) ∧ dom f ∈ G.gen ∧
      Eqr G.gen f (app (i W) t) ∧ app c f ≠ t)
    ⟨i x₀, i.mem_iff.2 hx₀, i (r ⟨_, hx₀'⟩).val, i.mem_iff.2 (hrS _),
      Generic.dom_mem_gen.2 (by rw [(r _).isFn.dom_eq]; exact (r _).dm_mem),
      (key x₀ _ hx₀).2 (hr ⟨_, hx₀'⟩), hcon⟩
  obtain ⟨t, ht, rfl⟩ := i.mem_map.1 hu
  obtain ⟨f, hf, rfl⟩ := i.mem_map.1 hx
  let f' := toFnc G hf (Generic.dom_mem_gen.1 hxG)
  have hft : (uf G).cls f' = wf G t := (key t f' ht).1 h1
  -- the elements of `t`
  have h3 : ∀ s, s ∈ t → ∀ g : (uf G).Fnc, g.val ∈ fnS (tow o α) (Vs (succ ζ)) →
      (uf G).cls g = wf G s → app c (i g.val) = i s := fun s hs g hg hgs => by
    by_contra h4
    exact hmin _ (i.mem_iff.2 hs) (i.mem_iff.2 (hT t ht s hs)) ⟨_, i.mem_iff.2 hg,
      Generic.dom_mem_gen.2 (by rw [g.isFn.dom_eq]; exact g.dm_mem), (key s g (hT t ht s hs)).2 hgs,
        h4⟩
  refine h2 (SetModel.ext fun z => (mem_app_isColl hc (f := f') hf).trans ⟨?_, fun hz => ?_⟩)
  · rintro ⟨g, hg, h4, rfl⟩
    rw [hft, mem_wf (h.mem_Vs_of_mem ht hTV)] at h4
    obtain ⟨s, hs, h5⟩ := h4
    rw [h3 s hs g hg h5]
    exact i.mem_iff.2 hs
  · obtain ⟨s, hs, rfl⟩ := i.mem_map.1 hz
    have h4 : wf G s ∈ (uf G).cls f' := hft ▸ (mem_wf (h.mem_Vs_of_mem ht hTV)).2 ⟨s, hs, rfl⟩
    obtain ⟨g₀, hg₀⟩ := (uf G).cls_surjective (wf G s)
    obtain ⟨g, hg, h5⟩ := exists_fnS_of_mem hN h0 (f := f') hf (hg₀ ▸ h4)
    exact ⟨g, hg, h5.symm ▸ hg₀ ▸ h4, (h3 s hs g hg (h5.trans hg₀)).symm⟩

end Larson2012
