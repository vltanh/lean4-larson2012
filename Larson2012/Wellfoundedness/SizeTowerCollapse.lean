module

public import Larson2012.StationaryTower.GenericEmbedding
public import Larson2012.Wellfoundedness.ClosedSequences
public import Larson2012.Wellfoundedness.CollapseClosure

/-!
# The generic ultrapower by the size-`χ` tower at a Woodin cardinal

Let `δ` be a Woodin cardinal, `χ < δ` an infinite cardinal, and `G ⊆ ℚ^χ_{<δ}` a generic filter,
with the generic embedding `j : V → M`.

* `exists_j_leC_wf`: `j(χ)` injects in `M` into an ordinal `μ < δ`.
* `isOrdOf_j_csucc`: `j(χ⁺) = δ`, because `δ` is not the range of a function of `V[G]` on `μ`, by
  the version of Exercise 3.12 for the size-`χ` tower.
* `IsCollOf.hereditarily_iff`: `M` and `V[G]` have the same sets that are hereditarily of size less
  than `δ`.
* `IsCollOf.exists_not_mem_Vs`: the levels `V_δ^M` and `V_δ^{V[G]}` are different. Indeed `V[G]` has
  more than `δ` many subsets of the power set of `μ`, and at most `δ` many of them belong to `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ χ : V} {h : Suits (some χ) δ}
  {G : Generic (towF (some χ) δ h)} {π : (uf G).Ult → G.Ext}

/-- In the ultrapower, `j(χ)` injects into some ordinal `μ < δ`. The elements of a condition `a ∈ G`
have size `χ`, and `⋃ a` injects into some `μ < δ`. Almost all sets `Y` with `Y ∩ ⋃ a ∈ a` are
closed under this injection, so that `|Y ∩ μ| ≥ χ`. The function `Y ↦ ot(Y ∩ μ)` represents `μ`. -/
theorem exists_j_leC_wf (hδ : IsInacc δ) (G : Generic (towF (some χ) δ h)) :
    ∃ μ, μ ∈ δ ∧ (uf G).j χ ≼ᶜ wf G μ := by
  obtain ⟨a, ha⟩ := G.exists_mem
  obtain ⟨μ, hμ, i, hi, hinj⟩ := hδ.isBethFixed.sizeLt_of_mem (gen_sUnion_mem_Vs ha)
  have hμO := h.lim.1.mem hμ
  obtain ⟨b, hb, hba, hbU⟩ := gen_exists_ge ha (ord_mem_Vs h.lim hμ)
  have h1 : μ ⊆ sUnion b := hbU ▸ fun z hz => mem_union.2 (.inr hz)
  obtain ⟨f, hf, h2⟩ := exists_seq_of_app (X := sUnion b) (Z := sUnion a) (g := i)
    (stat_iff.1 (gen_stat hb)).1 fun x hx _ => h1 _ (hi.app_mem hx)
  obtain ⟨hc, hcU⟩ := gen_club hb (Subset.refl _) hf
  refine ⟨μ, hμ, ?_⟩
  have h3 : μ ⊆ sUnion (sep b fun A => ClosedSeq f (A ∩ sUnion b)) := by rw [hcU]; exact h1
  rw [wf_ord_eq_cl hc hμO h3, ← cl_const hc]
  refine up_lam_of (P := fun _ c => c 0 ≼ᶜ c 1) (by prove_up) hc
    (F := ![fun _ => χ, fun Y => ot (Y ∩ μ)]) (Fin.forall_fin_two.2 ⟨DT.const χ,
      show DT fun c : Fin 1 → V => ot (c 0 ∩ μ) by prove_def⟩) fun Y hY => ?_
  change χ ≼ᶜ ot (Y ∩ μ)
  obtain ⟨hYb, hYf⟩ := (mem_sep).1 hY
  have hYU := subset_sUnion hYb
  rw [inter_eq_left_of hYU] at hYf
  have h4 : Y ∩ sUnion a ≼ᶜ Y ∩ μ := leC_of (F := app i) (fun x hx => mem_inter.2
    ⟨h2 Y hYU hYf x (mem_inter.1 hx).1 (mem_inter.1 hx).2, hi.app_mem (mem_inter.1 hx).2⟩)
      fun x y hx hy => hinj x y (mem_inter.1 hx).2 (mem_inter.1 hy).2
  exact ((mem_tow_some.1 (gen_mem_tow ha)).2.2 _ (hba.2 Y hYb)).2.trans
    (h4.trans (leC_ot fun x hx => hμO.mem (mem_inter.1 hx).2))

/-- The elements of `j(χ⁺)` have size at most `j(χ)` in the ultrapower. -/
theorem leC_of_mem_j_csucc {u : (uf G).Ult} (hu : u ∈ (uf G).j (csucc χ)) :
    IsOrd u ∧ u ≼ᶜ (uf G).j χ :=
  (up_j_iff (P := fun _ c => ∀ u, u ∈ c 0 → IsOrd u ∧ u ≼ᶜ c 1) (by prove_up) (uf G)
    ![csucc χ, χ]).2 (fun u hu => mem_csucc.1 hu) u hu

/-- **Exercise 3.13**: `j(χ⁺) = δ`. An element `u` of `j(χ⁺)` that is not an ordinal below `δ` would
contain all of them. In `M`, the set `u` has size at most `j(χ)`, and `j(χ)` injects into an ordinal
`μ < δ` (`exists_j_leC_wf`). So some function `s` of `V[G]` maps `μ` onto `δ`. For `ξ < μ` take a
maximal antichain of conditions that decide `s(ξ)`. By the version of Exercise 3.12 for these
antichains, some condition in `G` is compatible with fewer than `δ` many elements of each of them,
so that the values of `s` belong to a set in `V` of size less than `δ` (`exists_small_range`).

If `[χ]^χ ∈ G`, then `j(χ) = χ`, and `χ` many antichains are enough, as in the paper. If `G`
contains a condition whose elements `X` satisfy `|X ∩ χ| < χ`, then `j(χ) > χ`. -/
theorem isOrdOf_j_csucc (hδ : IsWoodin δ) (hχ : χ ∈ δ) (hπ : IsCollOf G π) :
    IsOrdOf G ((uf G).j (csucc χ)) δ := by
  intro u
  refine ⟨fun hu => ?_, fun ⟨ξ, hξ, h1⟩ => h1 ▸ exercise1_13_succ G hξ⟩
  by_contra hcon
  push Not at hcon
  have hO := h.lim.1
  let i := G.chkEmb
  obtain ⟨μ, hμ, hjμ⟩ := exists_j_leC_wf hδ.1 G
  obtain ⟨huO, huχ⟩ := leC_of_mem_j_csucc hu
  obtain ⟨g, hg⟩ := huχ.trans hjμ
  have h1 : i δ ⊆ π u := fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hz
    have hξ' := h.lim.2.2 _ hξ
    rw [← hπ.map_wf (ord_mem_Vs h.lim hξ), hπ.mem_iff]
    refine wf_subset_of_forall_ne hξ' huO (fun ζ hζ => hcon ζ (hO.trans hζ hξ')) _ ?_
    exact (wf_mem_wf_iff (ord_mem_Vs h.lim hξ) (ord_mem_Vs h.lim hξ')).2 (by simp)
  have h2 : i δ ≼ᶜ i μ := (leC_of_subset h1).trans ⟨π g, by
    rw [← hπ.map_wf (ord_mem_Vs h.lim hμ)]; exact hπ.emb.isInj_iff.2 hg⟩
  obtain ⟨s, h3, h4⟩ := exists_onto_of_leC (nonempty_iff.2 ⟨_, i.mem_iff.2 hμ⟩)
    (Subset.refl (i δ)) h2
  have h5 : ∀ ξ, ∃ y, ξ ∈ μ → app s (i ξ) = i y := fun ξ => by
    by_cases hξ : ξ ∈ μ
    · obtain ⟨y, -, h5⟩ := i.mem_map.1 (h3 _ (i.mem_iff.2 hξ))
      exact ⟨y, fun _ => h5⟩
    · exact ⟨∅, fun h' => (hξ h').elim⟩
  choose r hr using h5
  obtain ⟨T, hT, hrT⟩ := exists_small_range hδ hμ (fun _ h => Option.some.inj h ▸ hχ) hr
  obtain ⟨β, hβ, h6⟩ := exists_bound_of_sizeLt_cof h.lim (a := T ∩ δ)
    (hδ.1.1.cof_eq.symm ▸ .mono (leC_of_subset fun _ hz => (mem_inter.1 hz).1) hT) (F := fun x => x)
    (fun x hx => (mem_inter.1 hx).2) (by prove_def)
  obtain ⟨t, ht, h7⟩ := h4 _ (i.mem_iff.2 hβ)
  obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 ht
  have h8 : r ξ = β := i.inj ((hr ξ hξ).symm.trans h7)
  exact mem_irrefl β (h6 β (mem_inter.2 ⟨h8 ▸ hrT ξ hξ, hβ⟩))

variable (hδ : IsWoodin δ) (hχ : χ ∈ δ) (hπ : IsCollOf G π)
include hδ hχ hπ

/-- `j(χ⁺) = δ` in the collapse. -/
theorem IsCollOf.map_j_csucc : π ((uf G).j (csucc χ)) = G.chkEmb δ :=
  hπ.map_isOrdOf (isOrdOf_j_csucc hδ hχ hπ)

/-- The sets of size less than `δ` in `V[G]` have at most the size of some `μ < δ`. -/
theorem IsCollOf.exists_leC_chk :
    ∃ μ, μ ∈ δ ∧ ∀ x : G.Ext, SizeLt x (G.chkEmb δ) → x ≼ᶜ G.chkEmb μ := by
  obtain ⟨μ, hμ, hjμ⟩ := exists_j_leC_wf hδ.1 G
  refine ⟨μ, hμ, fun x ⟨ν, hν, h1⟩ => ?_⟩
  rw [← hπ.map_j_csucc hδ hχ] at hν
  obtain ⟨u, rfl⟩ := hπ.trans _ _ hν
  obtain ⟨g, hg⟩ := (leC_of_mem_j_csucc ((hπ.mem_iff _ _).1 hν)).2.trans hjμ
  exact h1.trans ⟨π g, by
    rw [← hπ.map_wf (ord_mem_Vs h.lim hμ)]; exact hπ.emb.isInj_iff.2 hg⟩

/-- **Exercise 3.13**: if the ultrapower is closed under sequences of length less than `δ`, then `M`
and `V[G]` have the same sets that are hereditarily of size less than `δ`, by induction along the
relation `∈`. -/
theorem IsCollOf.hereditarily_iff (hc : ∀ γ, γ ∈ δ → ClosedUnderSeq G γ) {x : G.Ext} :
    (∃ T, IsTrans T ∧ x ∈ T ∧ SizeLt T (G.chkEmb δ)) ↔
      ∃ u, (∃ T, IsTrans T ∧ u ∈ T ∧ SizeLt T ((uf G).j (csucc χ))) ∧ x = π u := by
  let e := hπ.emb
  constructor
  · rintro ⟨T, hT, hxT, hs⟩
    obtain ⟨μ, hμ, hTμ⟩ := hπ.exists_leC_chk hδ hχ
    have hTμ := hTμ T hs
    obtain ⟨W, hW⟩ : ∃ W : (uf G).Ult, ∀ u, π u ∈ T → u ∈ W := by
      obtain ⟨β, hβ⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk T)
      have hβO : IsOrd β := G.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk T)
      have hjO : IsOrd ((uf G).j β) :=
        (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![β]).2 hβO
      refine ⟨Vs ((uf G).j β), fun u hu => (hπ.mem_Vs_iff hjO).1 ?_⟩
      refine (mem_Vs (hπ.emb.isOrd_iff.2 hjO)).2 (hπ.chk_subset hβO _ ?_)
      rw [hβ]; exact rk_mem hu
    have h1 : ∀ y, y ∈ T → y ∈ π W := fun y => by
      refine mem_induction (P := fun y => y ∈ T → y ∈ π W) (by prove_def) (fun y ih hy => ?_) y
      have h2 : ∀ z, z ∈ y → z ∈ T := hT y hy
      obtain ⟨u, rfl⟩ := hπ.exists_eq_of_leC (hc μ hμ) hμ ((leC_of_subset h2).trans hTμ) fun z hz =>
        hπ.trans _ _ (ih z hz (h2 z hz))
      exact (hπ.mem_iff _ _).2 (hW u hy)
    obtain ⟨t, rfl⟩ := hπ.exists_eq_of_leC (hc μ hμ) hμ hTμ fun z hz => hπ.trans _ _ (h1 z hz)
    obtain ⟨u, rfl⟩ := hπ.trans _ _ hxT
    refine ⟨u, ⟨t, e.isTrans_iff.1 hT, (hπ.mem_iff _ _).1 hxT, wf G μ, ?_, ?_⟩, rfl⟩
    · exact (isOrdOf_j_csucc hδ hχ hπ _).2 ⟨μ, hμ, rfl⟩
    · -- an injection from `T` to `μ` in `V[G]` belongs to `M`
      obtain ⟨g, hg⟩ := hTμ
      have h2 : g ≼ᶜ G.chkEmb μ := by
        refine .trans (leC_of_surj (F := fun x => opair x (app g x)) fun z hz => ?_) ⟨g, hg⟩
        obtain ⟨x, hx, h2⟩ := hg.1.isFn.mem_iff.1 hz
        exact ⟨x, hx, h2.symm⟩
      obtain ⟨g', rfl⟩ := hπ.exists_eq_of_leC (hc μ hμ) hμ h2 fun z hz => by
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hg.1.1 z hz)
        obtain ⟨a, rfl⟩ := hπ.trans _ _ ha
        rw [← hπ.map_wf (ord_mem_Vs h.lim hμ)] at hb
        obtain ⟨b, rfl⟩ := hπ.trans _ _ hb
        exact ⟨opair a b, (e.map_opair a b).symm⟩
      rw [← hπ.map_wf (ord_mem_Vs h.lim hμ)] at hg
      exact ⟨g', e.isInj_iff.1 hg⟩
  · rintro ⟨u, ⟨T, hT, huT, ν, hν, g, hg⟩, rfl⟩
    refine ⟨π T, hπ.emb.isTrans_iff.2 hT, (hπ.mem_iff _ _).2 huT, π ν, ?_, π g,
      hπ.emb.isInj_iff.2 hg⟩
    rw [← hπ.map_j_csucc hδ hχ]
    exact (hπ.mem_iff _ _).2 hν

/-- The levels `V_δ^M` and `V_δ^{V[G]}` are different. In `V[G]` the ordinals below `δ` have at most
the size of some `μ < δ`, so that `δ ≤ 2^μ`. The sets of subsets of `μ` in `M` are represented by
functions in `V_δ`, so that in `V[G]` their number is at most `δ`. By Cantor's theorem some set of
subsets of `μ` in `V[G]` does not belong to `M`. -/
theorem IsCollOf.exists_not_mem_Vs : ∃ x, x ∈ Vs (G.chkEmb δ) ∧ ∀ u, x ≠ π u := by
  by_contra hcon
  push Not at hcon
  let i := G.chkEmb
  let e := hπ.emb
  obtain ⟨μ, hμ, hμδ⟩ := hπ.exists_leC_chk hδ hχ
  have hμV := ord_mem_Vs h.lim hμ
  let N : V := power (power (csucc χ))
  have hN : N ∈ Vs δ := power_mem_Vs h.lim (power_mem_Vs h.lim (ord_mem_Vs h.lim
    (hδ.1.isBethFixed.csucc_mem (ord_mem_Vs h.lim hχ))))
  -- in `V[G]`, `μ⁺` is at most `2^μ`
  have h1 : csucc (i μ) ≼ᶜ power (i μ) := csucc_leC_iff.2 (not_power_leC _)
  -- `δ` is at most `μ⁺`
  have h2 : i δ ⊆ csucc (i μ) := fun z hz =>
    mem_csucc.2 ⟨(i.isOrd_iff.2 h.lim.1).mem hz, hμδ z ⟨z, hz, .refl _⟩⟩
  -- the functions that represent the elements of `P(P(μ))^M`
  have h3 : i (fnS (tow (some χ) δ) N) ≼ᶜ i δ := by
    have h5 : fnS (tow (some χ) δ) N ⊆ Vs δ := fun f hf => by
      obtain ⟨h6, h7, h8⟩ := mem_fnS.1 hf
      exact isTrans_mem_Vs h.lim (h7.isFunc h8).1 (prod_mem_Vs h.lim (mem_tow.1 h6).1 hN)
    obtain ⟨g, hg⟩ := (leC_of_subset h5).trans hδ.1.Vs_leC
    exact ⟨i g, i.isInj_iff.2 hg⟩
  obtain ⟨g, hg⟩ := hπ.amenable (fnS (tow (some χ) δ) N)
  have h4 : power (power (i μ)) ≼ᶜ i (fnS (tow (some χ) δ) N) := by
    refine leC_of_surj (F := fun f => sUnion (sep (ran g) fun y => opair f y ∈ g)) fun x hx => ?_
    have hiL : IsLim (i δ) := i.isLim_iff.2 h.lim
    obtain ⟨u, rfl⟩ := hcon x (isTrans_mem_Vs hiL (mem_power.1 hx) (power_mem_Vs hiL
      (ord_mem_Vs hiL (i.mem_iff.2 hμ))))
    have hu : u ∈ (uf G).j N := by
      have h5 : (uf G).j N = power (power ((uf G).j (csucc χ))) :=
        (up_j_iff (P := fun _ c => c 0 = power (power (c 1))) (by prove_up) (uf G)
          ![N, csucc χ]).2 rfl
      rw [h5]
      refine mem_power.2 fun v hv => mem_power.2 fun w hw => (hπ.mem_iff _ _).1 ?_
      rw [hπ.map_j_csucc hδ hχ]
      refine (i.isOrd_iff.2 h.lim.1).1 _ (i.mem_iff.2 hμ) _ ?_
      exact mem_power.1 (mem_power.1 hx _ ((hπ.mem_iff _ _).2 hv)) _ ((hπ.mem_iff _ _).2 hw)
    obtain ⟨f, hf, hfa, rfl⟩ := exists_repr_of_mem_j hu
    refine ⟨i f, i.mem_iff.2 hf, ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
      exact (hg f hf hfa y).1 ((mem_sep).1 hy).2 ▸ hzy
    · have h5 := (hg f hf hfa _).2 rfl
      exact mem_sUnion.2 ⟨_, (mem_sep (by prove_def)).2 ⟨mem_ran.2 ⟨_, h5⟩, h5⟩, hz⟩
  exact not_power_leC _ (h4.trans (h3.trans ((leC_of_subset h2).trans h1)))

end Larson2012
