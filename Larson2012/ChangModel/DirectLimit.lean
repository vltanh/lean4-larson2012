module

public import Larson2012.Basic.SetTheory.CoveredCollapse
public import Larson2012.ChangModel.TowerExtension

/-!
# Submodels of a wellfounded generic ultrapower

Let `J` be a tower ultrafilter that is contained in the tower ultrafilter `J'`. The map
`[f]_J ↦ [f]_{J'}` is an elementary embedding of `Ult(V, J)` in `Ult(V, J')` that commutes with the
embeddings of `V` (`liftUlt`). For a union `J` of generic filters `G_0 ⊆ G_1 ⊆ …` the ultrapower
`Ult(V, J)` is the direct limit of the `Ult(V, G_i)`.

Let `G` be a generic filter on a tower whose generic ultrapower has a transitive collapse `π` in
`V[G]`, and let `J` consist of the elements of `G` in a set `P` of `V`. Then `Ult(V, J)` is
isomorphic to a transitive class of `V[G]` (`IsCollOf.exists_endEmb`): the values of `π` at the
classes `[f]_G` of the functions `f` with domains in `P` and values in `V_ρ` form a set of `V[G]`.
This class contains the ordinals (`exists_ord_of_graph`), and the isomorphism is the identity on `ω`
(`map_nat_of_graph`), because its composition with `j` has restrictions to sets of `V` that belong
to `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

section Lift

variable {J J' : TowerUF V} (hJ : ∀ a, a ∈ J.J → a ∈ J'.J)

/-- A function with domain in `J` as a function with domain in `J'`, for `J ⊆ J'`. -/
def liftF (f : J.Fnc) : J'.Fnc :=
  ⟨f.val, let ⟨a, ha, h⟩ := f.property; ⟨a, hJ a ha, h⟩⟩

theorem aE_liftF {n : ℕ} {P : (Fin n → V) → Prop} {f : Fin n → J.Fnc} (h : J.AE P f) :
    J'.AE P fun i => liftF hJ (f i) :=
  let ⟨c, hc, h1, h2⟩ := h; ⟨c, hJ c hc, h1, h2⟩

theorem realize_liftF {n : ℕ} (φ : L.BoundedFormula Empty n) (f : Fin n → J.Fnc) :
    φ.Realize Empty.elim (fun i => J'.cls (liftF hJ (f i))) ↔
      φ.Realize Empty.elim fun i => J.cls (f i) := by
  rw [J'.los, J.los]
  refine ⟨fun h1 => (TowerUF.aE_or_not (DP.of_formula φ) f).resolve_right fun h2 => ?_,
    aE_liftF hJ⟩
  exact TowerUF.not_aE_false ((h1.and (aE_liftF hJ h2)).mono fun _ h => h.2 h.1)

/-- **Remark 5.4** (`rem:5.4`), for tower ultrafilters `J ⊆ J'` in place of generic filters: the map
`[f]_J ↦ [f]_{J'}` is an elementary embedding of `Ult(V, J)` in `Ult(V, J')`. It commutes with the
embeddings of `V` (`liftUlt_j`). -/
noncomputable def liftUlt : J.Ult ↪ₑ[L] J'.Ult :=
  elemOf (fun u => J'.cls (liftF hJ (Function.surjInv J.cls_surjective u))) fun _ φ u => by
    rw [realize_liftF hJ φ fun i => Function.surjInv J.cls_surjective (u i)]
    simp only [Function.surjInv_eq]

theorem liftUlt_cls (f : J.Fnc) : liftUlt hJ (J.cls f) = J'.cls (liftF hJ f) := by
  obtain ⟨c, hc, h⟩ := TowerUF.cls_eq.1 (Function.surjInv_eq J.cls_surjective (J.cls f))
  exact TowerUF.cls_eq.2 ⟨c, hJ c hc, h⟩

theorem liftUlt_j (x : V) : liftUlt hJ (J.j x) = J'.j x := by
  rw [TowerUF.j, liftUlt_cls]
  obtain ⟨c, hc, h1, h2⟩ := J'.dir _ _ (hJ _ (J.cst x).dm_mem) (J'.cst x).dm_mem
  exact TowerUF.cls_eq.2 ⟨c, hc, h1, h2, fun z hz =>
    (J.cst_ev x h1 hz).trans (J'.cst_ev x h2 hz).symm⟩

/-- An element of the class of a function with values in the transitive set `N` is the class of a
function with values in `N` and with the domain of a given representative. -/
theorem exists_fnc_of_mem {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) {f f₁ : J.Fnc}
    (hf : ∀ x, x ∈ f.dm → app f.val x ∈ N) (hff : J.cls f₁ ∈ J.cls f) :
    ∃ f₂ : J.Fnc, f₂.dm = f₁.dm ∧ (∀ x, x ∈ f₂.dm → app f₂.val x ∈ N) ∧ J.cls f₂ = J.cls f₁ := by
  obtain ⟨c, hc, h1, h2, h3⟩ := TowerUF.cls_mem.1 hff
  have hF : DT fun d : Fin 1 → V => sUnion (upair (app f₁.val (d 0)) (app f₁.val (d 0)) ∩ N) := by
    prove_def
  let f₂ := J.fnOf f₁.dm f₁.dm_mem (fun y => sUnion (upair (app f₁.val y) (app f₁.val y) ∩ N)) hF
  have h4 : f₂.dm = f₁.dm := J.fnOf_dm _ hF
  refine ⟨f₂, h4, fun x hx => ?_, TowerUF.cls_eq.2 ⟨c, hc, h4.symm ▸ h1, h1, fun x hx => ?_⟩⟩
  · rw [h4] at hx
    rw [show app f₂.val x = _ from app_lam hx hF]
    by_cases h7 : app f₁.val x ∈ N
    · rwa [sUnion_upair_inter h7]
    · rw [sUnion_upair_inter_of_notMem h7]; exact hN.empty_mem h0
  · rw [J.fnOf_ev _ hF h1 hx]
    exact sUnion_upair_inter (hN _ (hf _ (h2.2 x hx)) _ (h3 x hx))

end Lift

section Collapse

variable {o : Option V} {α : V} {h : Suits o α} {G : Generic (towF o α h)}
  {π : (uf G).Ult → G.Ext} {J : TowerUF V} {P : V}

/-- The classes of the functions with domains in `P` and values in a set `V_l` give a cover of the
submodel `Ult(V, J)` of `Ult(V, G)`. -/
theorem IsCollOf.exists_isCov (hπ : IsCollOf G π) (hJ : ∀ a, a ∈ J.J ↔ a ∈ G ∧ a ∈ P)
    (hJ' : ∀ a, a ∈ J.J → a ∈ (uf G).J) (u : J.Ult) :
    ∃ T, IsCov (fun u => π (liftUlt hJ' u)) T ∧ π (liftUlt hJ' u) ∈ T := by
  obtain ⟨f, rfl⟩ := J.cls_surjective u
  obtain ⟨l, hl, -, hfl⟩ := exists_isLim_omega_mem_Vs f.val
  obtain ⟨g, hg⟩ := hπ.amenable (fnS P (Vs l))
  have hS : ∀ f' : J.Fnc, f'.val ∈ fnS P (Vs l) ↔ ∀ x, x ∈ f'.dm → app f'.val x ∈ Vs l := fun f' =>
    mem_fnS.trans ⟨fun h => h.2.2, fun h => ⟨((hJ _).1 f'.dm_mem).2, f'.isFn, h⟩⟩
  have hc : ∀ f' : J.Fnc, cl G f'.val = liftUlt hJ' (J.cls f') := fun f' => by
    rw [liftUlt_cls]; exact cl_eq_cls (hJ' _ f'.dm_mem) f'.isFn
  let T : G.Ext := sep (ran g) fun y =>
    ∃ f', f' ∈ G.chkEmb (fnS P (Vs l)) ∧ dom f' ∈ G.gen ∧ opair f' y ∈ g
  have hT : ∀ y, y ∈ T ↔ ∃ f' : J.Fnc, f'.val ∈ fnS P (Vs l) ∧ y = π (liftUlt hJ' (J.cls f')) :=
      fun y => by
    rw [mem_sep]
    constructor
    · rintro ⟨-, f', hf', h1, h2⟩
      obtain ⟨f', h5, rfl⟩ := G.chkEmb.mem_map.1 hf'
      have h1 := Generic.dom_mem_gen.1 h1
      obtain ⟨h3, h4, -⟩ := mem_fnS.1 h5
      let f₁ : J.Fnc := ⟨f', dom f', (hJ _).2 ⟨h1, h3⟩, h4⟩
      exact ⟨f₁, h5, ((hg f' h5 ⟨_, h1, h4⟩ y).1 h2).trans (congrArg π (hc f₁))⟩
    · rintro ⟨f', h1, rfl⟩
      have h2 := (hg _ h1 ⟨_, hJ' _ f'.dm_mem, f'.isFn⟩ _).2 (congrArg π (hc f').symm)
      exact ⟨mem_ran.2 ⟨_, h2⟩, _, G.chkEmb.mem_iff.2 h1,
        Generic.dom_mem_gen.2 (hJ' _ f'.dm_mem), h2⟩
  refine ⟨T, ⟨fun y hy => ?_, fun y z hy hz => ?_⟩, (hT _).2 ⟨f, (hS f).2 fun x _ =>
    app_mem_Vs hl hfl, rfl⟩⟩
  · obtain ⟨f', -, rfl⟩ := (hT y).1 hy; exact ⟨_, rfl⟩
  · obtain ⟨f', h1, h2⟩ := (hT _).1 hy
    obtain rfl := (liftUlt hJ').injective (hπ.injective h2)
    obtain ⟨f₁, rfl⟩ := J.cls_surjective z
    obtain ⟨f₂, -, h3, h4⟩ := exists_fnc_of_mem (isTrans_Vs hl.1)
      ⟨_, ord_mem_Vs hl (empty_mem_lim hl)⟩ ((hS f').1 h1) hz
    exact (hT _).2 ⟨f₂, (hS f₂).2 h3, by rw [h4]⟩

/-- **The transitive collapse of a submodel of the generic ultrapower.** Let `J` consist of the
elements of `G` in the set `P`. If `Ult(V, G)` has a transitive collapse in `V[G]`, then `Ult(V, J)`
is isomorphic to a transitive class of `V[G]`. The restriction to a set of `V` of the composition
with `j` belongs to `V[G]`. -/
theorem IsCollOf.exists_endEmb (hπ : IsCollOf G π) (hJ : ∀ a, a ∈ J.J ↔ a ∈ G ∧ a ∈ P) :
    ∃ E : EndEmb J.Ult G.Ext, ∀ x : V, ∃ F : G.Ext, ∀ y, y ∈ x →
      app F (G.chkEmb y) = E (J.j y) := by
  have hJ' : ∀ a, a ∈ J.J → a ∈ (uf G).J := fun a ha => ((hJ a).1 ha).1
  let i : J.Ult → G.Ext := fun u => π (liftUlt hJ' u)
  have hi : ∀ x y, i x ∈ i y ↔ x ∈ y := fun x y =>
    (hπ.mem_iff _ _).trans (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (liftUlt hJ')
      ![x, y])
  obtain ⟨E, hE⟩ := exists_covered_collapse hi
    (hπ.injective.comp (liftUlt hJ').injective) (hπ.exists_isCov hJ hJ')
  refine ⟨E, fun x => ?_⟩
  obtain ⟨T, hT, hx⟩ := hπ.exists_isCov hJ hJ' (J.j x)
  obtain ⟨f, hf⟩ := hπ.exists_graph x
  have h1 : ∀ y, y ∈ x → opair (G.chkEmb y) (π ((uf G).j y)) ∈ f := fun y hy =>
    (hf _).2 ⟨y, hy, rfl⟩
  have h2 : ∀ y, y ∈ x → sUnion (sep (ran f) fun z => opair (G.chkEmb y) z ∈ f) =
      π ((uf G).j y) := fun y hy => by
    refine SetModel.ext fun w => ?_
    rw [mem_sUnion]
    constructor
    · rintro ⟨z, hz, hw⟩
      obtain ⟨y', -, h3⟩ := (hf _).1 ((mem_sep).1 hz).2
      obtain ⟨h4, rfl⟩ := opair_inj.1 h3
      rwa [G.chkEmb.eq_iff.1 h4]
    · exact fun hw => ⟨_, (mem_sep).2 ⟨mem_ran.2 ⟨_, h1 y hy⟩, h1 y hy⟩, hw⟩
  refine ⟨lam (G.chkEmb x) fun t => col T (sUnion (sep (ran f) fun z => opair t z ∈ f)),
    fun y hy => ?_⟩
  have h3 : i (J.j y) = π ((uf G).j y) := congrArg π (liftUlt_j hJ' y)
  rw [app_lam (G.chkEmb.mem_iff.2 hy), h2 y hy, ← h3]
  exact (hE _ T hT (hT.down _ _ hx ((up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) J
    ![y, x]).2 hy))).symm

/-! ### The ordinals and the natural numbers of the submodel -/

variable {E : EndEmb J.Ult G.Ext}
  (hE : ∀ x : V, ∃ F : G.Ext, ∀ y, y ∈ x → app F (G.chkEmb y) = E (J.j y))

include hE

/-- For an ordinal `ξ` of `V`, the ordinal `E (j ξ)` is at least `ξ`, by induction in `V[G]`. -/
theorem subset_j_of_graph {ξ : V} (hξ : IsOrd ξ) : G.chkEmb ξ ⊆ E (J.j ξ) := by
  obtain ⟨F, hF⟩ := hE (succ ξ)
  have hO : ∀ η, η ∈ succ ξ → IsOrd (E (J.j η)) := fun η hη => E.isOrd_iff.2
    ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![η]).2 (hξ.succ.mem hη))
  have key : ∀ t, t ∈ G.chkEmb (succ ξ) → t ⊆ app F t := fun t => by
    refine mem_induction (P := fun t => t ∈ G.chkEmb (succ ξ) → t ⊆ app F t) (by prove_def)
      (fun t ih ht s hs => ?_) t
    obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 ht
    obtain ⟨ζ, hζ, rfl⟩ := G.chkEmb.mem_map.1 hs
    have hζ' := hξ.succ.trans hζ hη
    have h1 := ih _ hs (G.chkEmb.mem_iff.2 hζ')
    rw [hF ζ hζ'] at h1
    rw [hF η hη]
    exact (G.chkEmb.isOrd_iff.2 (hξ.succ.mem hζ')).mem_of_subset_of_mem (hO η hη) h1
      (E.mem_iff.2 ((up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) J ![ζ, η]).2 hζ))
  have h1 : ξ ∈ succ ξ := mem_succ.2 (.inr rfl)
  rw [← hF ξ h1]; exact key _ (G.chkEmb.mem_iff.2 h1)

/-- The transitive class that is isomorphic to `Ult(V, J)` contains the ordinals of `V[G]`. -/
theorem exists_ord_of_graph (β : G.Ext) (hβ : IsOrd β) : ∃ u, E u = β := by
  obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd hβ
  have hb := G.chkEmb.isOrd_iff.1 hβ
  have hO : IsOrd (E (J.j b)) := E.isOrd_iff.2
    ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![b]).2 hb)
  rcases (hβ.subset_iff hO).1 (subset_j_of_graph hE hb) with h2 | h2
  · obtain ⟨u, hu⟩ := E.exists_eq' _ _ h2; exact ⟨u, hu.symm⟩
  · exact ⟨_, h2.symm⟩

/-- The composition of `j` with the isomorphism is the identity on `ω`. -/
theorem map_nat_of_graph {n : V} (hn : n ∈ (omega : V)) : E (J.j n) = G.chkEmb n := by
  obtain ⟨F, hF⟩ := hE omega
  have key : ∀ t, t ∈ (omega : G.Ext) → app F t = t := fun t ht => by
    refine omega_induction (P := fun t => app F t = t) (by prove_def) ?_ (fun k hk ih => ?_) ht
    · have h1 : J.j ∅ = ∅ := (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) J ![∅]).2 rfl
      rw [← G.chkEmb.map_empty, hF ∅ empty_mem_omega, h1, E.map_empty, G.chkEmb.map_empty]
    · rw [← G.chkEmb.map_omega] at hk
      obtain ⟨m, hm, rfl⟩ := G.chkEmb.mem_map.1 hk
      have h1 : J.j (succ m) = succ (J.j m) :=
        (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) J ![succ m, m]).2 rfl
      rw [← G.chkEmb.map_succ, hF _ (succ_mem_omega hm), h1, E.map_succ, ← hF m hm, ih,
        G.chkEmb.map_succ]
  rw [← hF n hn]
  exact key _ (by rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hn)

end Collapse

end Larson2012
