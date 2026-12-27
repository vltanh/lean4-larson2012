module

public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.StationaryTower.Generics
public import Larson2012.Basic.StationaryTower.Ultrapower
public import SetModel.Determinacy.ContinuouslyIllfounded

/-!
# The wellfounded part of the generic ultrapower

The elements `wf G x` of `Ult(V, G)`, for `x ∈ V_α`.

* `wf_eq`: `wf G x` is the value at `j(x)` of the collapse of `j[T]`, for every transitive set
  `T ∈ V_α` with `x ∈ T`. `mem_wf`: its elements are the `wf G y` for `y ∈ x`. `wfEmb`: the map
  `wf G` is an isomorphism of `V_α` with a transitive part of the ultrapower.
* `col_im`, `ot_im`: the collapses of `j[X]` are those of `X`.
* `wf_ot_eq_cl`, `wf_ord_eq_cl`, `wf_eq_cl_col`: representing functions for `wf G x`.
* `j_eq_wf_of_subset`, `j_eq_wf`: sets on which the embedding is the identity. These include `ω`
  (`wf_omega`) and the subsets of `V_ω` (`j_eq_wf_of_subset_Vs_omega`).
* `exists_j_restrict`: the restriction of `j` to a set `X ∈ V_α` belongs to the ultrapower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}
  {G : Generic (towF o α h)} {n : ℕ}

/-! ### The identification of `V_α` with a part of the ultrapower -/

theorem tc_singleton_mem_Vs {l x : V} (hl : IsLim l) (hx : x ∈ Vs l) :
    tc (upair x x) ∈ Vs l := by
  have h1 := hl.2.2 _ ((mem_Vs hl.1).1 hx)
  refine isTrans_mem_Vs hl (tc_subset (isTrans_Vs (hl.1.mem h1)) fun z hz => ?_) (Vs_mem_Vs hl h1)
  rw [mem_upair, or_self] at hz
  exact hz ▸ mem_Vs_succ_rk x

theorem self_mem_tc_singleton (x : V) : x ∈ tc (upair x x) := subset_tc _ x (by simp)

/-- Finitely many elements of `V_α` belong to one transitive set in `V_α`. -/
theorem exists_isTrans_mem {l x y : V} (hl : IsLim l) (hx : x ∈ Vs l) (hy : y ∈ Vs l) :
    ∃ T, T ∈ Vs l ∧ IsTrans T ∧ x ∈ T ∧ y ∈ T := by
  refine ⟨_, tc_singleton_mem_Vs hl (upair_mem_Vs hl hx hy), isTrans_tc _, ?_, ?_⟩ <;>
    exact isTrans_tc _ _ (self_mem_tc_singleton _) _ (by simp)

/-- For a transitive set `T`, the set `j[T]` is extensional. -/
theorem isExt_im {T : V} (hT : T ∈ Vs α) (ht : IsTrans T) : IsExt (im G T) := by
  intro u v hu hv h1
  obtain ⟨x, hx, rfl⟩ := (mem_im hT).1 hu
  obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 hv
  refine congrArg _ (ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · exact j_mem_j_iff.1 ((h1 _ ((j_mem_im hT).2 (ht x hx z hz))).1 (j_mem_j_iff.2 hz))
  · exact j_mem_j_iff.1 ((h1 _ ((j_mem_im hT).2 (ht y hy z hz))).2 (j_mem_j_iff.2 hz))

/-- The element `wf G x` is the value at `j(x)` of the collapse of `j[T]`, for every transitive set
`T ∈ V_α` with `x ∈ T`. This is the collapse in the proof of Lemma 1.11(2) (`lem:1.11.2-collapse`),
as a map on the elements of `j[T]`. -/
theorem wf_eq {T x : V} (hT : T ∈ Vs α) (ht : IsTrans T) (hx : x ∈ T) :
    wf G x = col (im G T) ((uf G).j x) := by
  have h1 : tc (upair x x) ⊆ T := tc_subset ht fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hx
  have h2 := isTrans_mem_Vs h.lim h1 hT
  refine col_congr (T := im G (tc (upair x x))) (fun _ _ _ _ _ hz => hz)
    (fun z hz => iff_of_true hz ((im_subset_im h2 hT).2 h1 z hz)) (fun y hy _ z hzy hz => ?_)
    ((j_mem_im h2).2 (self_mem_tc_singleton x)) ((j_mem_im h2).2 (self_mem_tc_singleton x))
  obtain ⟨y, hy', rfl⟩ := (mem_im h2).1 hy
  obtain ⟨z, -, rfl⟩ := (mem_im hT).1 hz
  exact (j_mem_im h2).2 (isTrans_tc _ y hy' z (j_mem_j_iff.1 hzy))

/-- **The elements of `wf G x`** are the `wf G y` for `y ∈ x`. -/
theorem mem_wf {x : V} (hx : x ∈ Vs α) {z : (uf G).Ult} :
    z ∈ wf G x ↔ ∃ y, y ∈ x ∧ z = wf G y := by
  have hT := tc_singleton_mem_Vs h.lim hx
  have ht := isTrans_tc (upair x x)
  have hxT := self_mem_tc_singleton x
  rw [wf_eq hT ht hxT, mem_col]
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 h2
    exact ⟨y, j_mem_j_iff.1 h1, (wf_eq hT ht hy).symm⟩
  · rintro ⟨y, hy, rfl⟩
    have hyT := ht x hxT y hy
    exact ⟨_, j_mem_j_iff.2 hy, (j_mem_im hT).2 hyT, wf_eq hT ht hyT⟩

theorem wf_mem_wf_iff {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) : wf G x ∈ wf G y ↔ x ∈ y := by
  obtain ⟨T, hT, ht, hxT, hyT⟩ := exists_isTrans_mem h.lim hx hy
  rw [wf_eq hT ht hxT, wf_eq hT ht hyT, (isExt_im hT ht).col_mem_iff ((j_mem_im hT).2 hxT),
    j_mem_j_iff]

theorem wf_eq_wf_iff {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) : wf G x = wf G y ↔ x = y := by
  refine ⟨fun h1 => ?_, fun h1 => h1 ▸ rfl⟩
  obtain ⟨T, hT, ht, hxT, hyT⟩ := exists_isTrans_mem h.lim hx hy
  rw [wf_eq hT ht hxT, wf_eq hT ht hyT] at h1
  exact j_eq_j_iff.1 ((isExt_im hT ht).col_inj ((j_mem_im hT).2 hxT) ((j_mem_im hT).2 hyT) h1)

theorem Suits.mem_Vs_of_mem (h : Suits o α) {x y : V} (hy : y ∈ x) (hx : x ∈ Vs α) : y ∈ Vs α :=
  isTrans_Vs h.lim.1 x hx y hy

theorem wf_subset_wf_iff {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) :
    wf G x ⊆ wf G y ↔ x ⊆ y := by
  constructor
  · intro h1 z hz
    exact (wf_mem_wf_iff (h.mem_Vs_of_mem hz hx) hy).1
      (h1 _ ((mem_wf hx).2 ⟨z, hz, rfl⟩))
  · intro h1 z hz
    obtain ⟨w, hw, rfl⟩ := (mem_wf hx).1 hz
    exact (mem_wf hy).2 ⟨w, h1 w hw, rfl⟩

/-- The map `wf G`, as an isomorphism of `V_α` with a transitive part of the ultrapower
(Lemma 1.11(2), `lem:1.11.2`). -/
noncomputable def wfEmb (G : Generic (towF o α h)) : EndEmb (setSub (Vs α)) (uf G).Ult where
  toFun x := wf G x
  mem_iff' x y := (wf_mem_wf_iff x.property y.property).trans coe_mem_coe
  inj x y h1 := Subtype.ext ((wf_eq_wf_iff x.property y.property).1 h1)
  exists_eq' x u hu := by
    obtain ⟨y, hy, rfl⟩ := (mem_wf x.property).1 hu
    exact ⟨⟨y, h.mem_Vs_of_mem hy x.property⟩, rfl⟩

@[simp] theorem wfEmb_apply (x : setSub (Vs α)) : wfEmb G x = wf G x := rfl

/-! ### Operations on the wellfounded part -/

theorem wf_eq_of {x : V} (hx : x ∈ Vs α) {u : (uf G).Ult}
    (h1 : ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z = wf G y) : wf G x = u :=
  ext fun z => by rw [mem_wf hx, h1]

theorem wf_empty : wf G (∅ : V) = ∅ :=
  wf_eq_of (ord_mem_Vs h.lim (empty_mem_lim h.lim)) fun z => by simp

theorem wf_upair {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) :
    wf G (upair x y) = upair (wf G x) (wf G y) :=
  wf_eq_of (upair_mem_Vs h.lim hx hy) fun z => by
    simp only [mem_upair, or_and_right, exists_or, exists_eq_left]

theorem wf_opair {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) :
    wf G (opair x y) = opair (wf G x) (wf G y) := by
  rw [opair, wf_upair (upair_mem_Vs h.lim hx hx) (upair_mem_Vs h.lim hx hy), wf_upair hx hx,
    wf_upair hx hy]; rfl

theorem wf_union {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) : wf G (x ∪ y) = wf G x ∪ wf G y :=
  wf_eq_of (union_mem_Vs h.lim hx hy) fun z => by
    simp only [mem_union, mem_wf hx, mem_wf hy, or_and_right, exists_or]

theorem wf_succ {x : V} (hx : x ∈ Vs α) : wf G (succ x) = succ (wf G x) := by
  rw [succ, wf_union hx (upair_mem_Vs h.lim hx hx), wf_upair hx hx]; rfl

theorem wf_inter {x y : V} (hx : x ∈ Vs α) (hy : y ∈ Vs α) : wf G (x ∩ y) = wf G x ∩ wf G y := by
  refine wf_eq_of (isTrans_mem_Vs h.lim (fun z hz => (mem_inter.1 hz).1) hx) fun z => ?_
  rw [mem_inter, mem_wf hx, mem_wf hy]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, h1⟩
    rw [wf_eq_wf_iff (h.mem_Vs_of_mem ha hx) (h.mem_Vs_of_mem hb hy)] at h1
    exact ⟨a, mem_inter.2 ⟨ha, h1 ▸ hb⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 ha
    exact ⟨⟨a, h1, rfl⟩, a, h2, rfl⟩

theorem isTrans_wf {x : V} (hx : x ∈ Vs α) (ht : IsTrans x) : IsTrans (wf G x) := by
  intro u hu v hv
  obtain ⟨y, hy, rfl⟩ := (mem_wf hx).1 hu
  obtain ⟨z, hz, rfl⟩ := (mem_wf (h.mem_Vs_of_mem hy hx)).1 hv
  exact (mem_wf hx).2 ⟨z, ht y hy z hz, rfl⟩

/-- For an ordinal `β`, the element `wf G β` is an ordinal of the ultrapower, not above `j(β)`. -/
theorem isOrd_wf {β : V} (hβ : IsOrd β) : IsOrd (wf G β) ∧ wf G β ⊆ (uf G).j β :=
  IsOrd.col ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![β]).2 hβ)

theorem isOrdOf_wf {β : V} (hβ : β ∈ α) : IsOrdOf G (wf G β) β :=
  fun _ => mem_wf (ord_mem_Vs h.lim hβ)

/-- An ordinal of the ultrapower that is not of the form `wf G γ` with `γ < β` is at least
`wf G β`. -/
theorem wf_subset_of_forall_ne {β : V} (hβ : β ∈ α) {u : (uf G).Ult} (hu : IsOrd u)
    (h1 : ∀ γ, γ ∈ β → u ≠ wf G γ) : wf G β ⊆ u := by
  refine (hu.mem_or_subset (isOrd_wf (h.lim.1.mem hβ)).1).resolve_left fun h2 => ?_
  obtain ⟨γ, hγ, rfl⟩ := (isOrdOf_wf hβ _).1 h2
  exact h1 γ hγ rfl

/-! ### Collapses of `j[X]` -/

/-- The collapse of `j[X]` at `j(x)` is the collapse of `X` at `x`, for every `X ∈ V_α`. For
transitive sets `X` this is the collapse in the proof of Lemma 1.11(2) (`lem:1.11.2-collapse`). -/
theorem col_im {X x : V} (hX : X ∈ Vs α) (hx : x ∈ Vs α) :
    col (im G X) ((uf G).j x) = wf G (col X x) := by
  obtain ⟨T, hT, ht, hxT, -⟩ := exists_isTrans_mem h.lim hx hx
  -- the values of the collapse of `X` on `T` are elements of a transitive set `T'`
  let H : V := lam T (col X)
  have hH : ∀ {y}, y ∈ T → app H y = col X y := fun hy => app_lam hy
  have hr : ∀ y, y ∈ T → col X y ∈ Vs (rk T) := fun y hy => (mem_Vs (isOrd_rk T)).2
    ((isOrd_rk _).mem_of_subset_of_mem (isOrd_rk T) (rk_col_subset X y) (rk_mem hy))
  have hT' : Vs (rk T) ∈ Vs α := Vs_mem_Vs h.lim ((mem_Vs h.lim.1).1 hT)
  have ht' : IsTrans (Vs (rk T)) := isTrans_Vs (isOrd_rk T)
  have hj : ∀ {y}, y ∈ T → app ((uf G).j H) ((uf G).j y) = (uf G).j (col X y) := fun {y} hy => by
    rw [← hH hy]
    exact ((up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (uf G)
      ![app H y, H, y]).2 rfl).symm
  have key : ∀ u, u ∈ im G T →
      col (im G X) u = col (im G (Vs (rk T))) (app ((uf G).j H) u) := fun u hu => by
    refine mem_induction (P := fun u => u ∈ im G T →
      col (im G X) u = col (im G (Vs (rk T))) (app ((uf G).j H) u)) (by prove_def)
      (fun u ih hu => ?_) u hu
    obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 hu
    have hc : ∀ w, w ∈ y → col (im G X) ((uf G).j w) = wf G (col X w) := fun w hw => by
      have hw' := ht y hy w hw
      rw [ih _ (j_mem_j_iff.2 hw) ((j_mem_im hT).2 hw'), hj hw', wf_eq hT' ht' (hr w hw')]
    rw [hj hy, ← wf_eq hT' ht' (hr y hy)]
    refine (wf_eq_of (h.mem_Vs_of_mem (hr y hy) hT') fun z => ?_).symm
    rw [mem_col]
    constructor
    · rintro ⟨v, h1, h2, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (mem_im hX).1 h2
      have h1 := j_mem_j_iff.1 h1
      exact ⟨_, col_mem_col h1 hw, hc w h1⟩
    · rintro ⟨v, h1, rfl⟩
      obtain ⟨w, hw, hwX, rfl⟩ := mem_col.1 h1
      exact ⟨_, j_mem_j_iff.2 hw, (j_mem_im hX).2 hwX, (hc w hw).symm⟩
  rw [key _ ((j_mem_im hT).2 hxT), hj hxT, wf_eq hT' ht' (hr x hxT)]

theorem ot_mem_Vs {l X : V} (hl : IsLim l) (hX : X ∈ Vs l) : ot X ∈ Vs l :=
  (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_col_subset X X) ((mem_Vs hl.1).1 hX))

/-- The transitive collapse of `j[X]` is the transitive collapse of `X`. -/
theorem ot_im {X : V} (hX : X ∈ Vs α) : ot (im G X) = wf G (ot X) := by
  refine (wf_eq_of (ot_mem_Vs h.lim hX) fun z => ?_).symm
  rw [mem_ot]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_im hX).1 hu
    exact ⟨_, mem_ot.2 ⟨x, hx, rfl⟩, col_im hX (h.mem_Vs_of_mem hx hX)⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_ot.1 hu
    exact ⟨_, (j_mem_im hX).2 hx, (col_im hX (h.mem_Vs_of_mem hx hX)).symm⟩

theorem ot_eq_self {T : V} (ht : IsTrans T) : ot T = T :=
  col_eq_self ht (Subset.refl T) (Subset.refl T)

/-- For a transitive set `T`, the transitive collapse of `j[T]` is `T` (proof of Lemma 1.11(2),
`lem:1.11.2-collapse`). -/
theorem ot_im_of_isTrans {T : V} (hT : T ∈ Vs α) (ht : IsTrans T) : ot (im G T) = wf G T := by
  rw [ot_im hT, ot_eq_self ht]

/-! ### Representing functions -/

/-- The function `Y ↦ ot(X ∩ Y)` represents the transitive collapse of `X` (Remark 1.12,
`rem:1.12`). -/
theorem wf_ot_eq_cl {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) :
    wf G (ot X) = cl G (lam a fun Y => ot (X ∩ Y)) := by
  have hd : DT fun c : Fin 1 → V => X ∩ c 0 := by prove_def
  rw [← ot_im (gen_mem_Vs_of_subset ha hX), im_eq ha hX]
  exact ut_lam (n := 1) (t := fun _ c => ot (c 0)) (by prove_up) ha (F := fun _ Y => X ∩ Y)
    fun _ => hd

/-- An ordinal `β < α` is represented by `Y ↦ ot(Y ∩ β)`. -/
theorem wf_ord_eq_cl {β a : V} (ha : a ∈ G) (hβ : IsOrd β) (hβa : β ⊆ sUnion a) :
    wf G β = cl G (lam a fun Y => ot (Y ∩ β)) := by
  have h1 := wf_ot_eq_cl ha hβa
  rw [ot_eq_self hβ.1] at h1
  rw [h1]
  exact congrArg _ (lam_congr fun Y _ => by
    rw [show β ∩ Y = Y ∩ β from ext fun z => by simp only [mem_inter, and_comm] ])

/-- For `x ∈ T`, where `T` is transitive, `x` is represented by the function that maps `Y` to the
image of `x` under the collapse of `T ∩ Y` (Remark 1.12, `rem:1.12`). -/
theorem wf_eq_cl_col {T x a : V} (hT : IsTrans T) (hx : x ∈ T) (ha : a ∈ G)
    (hTa : T ⊆ sUnion a) : wf G x = cl G (lam a fun Y => col (T ∩ Y) x) := by
  have hd : DT fun c : Fin 1 → V => T ∩ c 0 := by prove_def
  rw [wf_eq (gen_mem_Vs_of_subset ha hTa) hT hx, im_eq ha hTa, ← cl_const ha]
  exact ut_lam (t := fun _ c => col (c 0) (c 1)) (by prove_up) ha
    (F := ![fun Y => T ∩ Y, fun _ => x]) fun i => by fin_cases i <;> [exact hd; exact .const x]

/-! ### Sets on which the embedding is the identity -/

/-- If `j[T] = j(T)` for a transitive set `T`, then `j` is the identity on the subsets of `T`. -/
theorem j_eq_wf_of_subset {T x : V} (hT : T ∈ Vs α) (ht : IsTrans T) (h1 : im G T = (uf G).j T)
    (hx : x ⊆ T) : (uf G).j x = wf G x := by
  have h2 : IsTrans (im G T) := by
    rw [h1]; exact (up_j_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) (uf G) ![T]).2 ht
  have h3 : ∀ y, y ∈ T → wf G y = (uf G).j y := fun y hy => by
    rw [wf_eq hT ht hy]
    exact col_eq_self h2 (Subset.refl _) (h2 _ ((j_mem_im hT).2 hy))
  refine (wf_eq_of (isTrans_mem_Vs h.lim hx hT) fun z => ⟨fun hz => ?_, ?_⟩).symm
  · have h4 := j_subset_j_iff.2 hx z hz
    rw [← h1] at h4
    obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 h4
    exact ⟨y, j_mem_j_iff.1 hz, (h3 y hy).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h3 y (hx y hy)]; exact j_mem_j_iff.2 hy

/-- If the elements of `j(y)` are the `j(w)` for `w ∈ y`, for all `y` in the transitive closure of
`{x}`, then `j(x) = x`. -/
theorem j_eq_wf {x : V} (hx : x ∈ Vs α)
    (h1 : ∀ y, y ∈ tc (upair x x) → ∀ z, z ∈ (uf G).j y → ∃ w, w ∈ y ∧ z = (uf G).j w) :
    (uf G).j x = wf G x := by
  have hT := tc_singleton_mem_Vs h.lim hx
  have ht := isTrans_tc (upair x x)
  have hxT := self_mem_tc_singleton x
  have h2 : IsTrans (im G (tc (upair x x))) := fun u hu z hz => by
    obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 hu
    obtain ⟨w, hw, rfl⟩ := h1 y hy z hz
    exact (j_mem_im hT).2 (ht y hy w hw)
  rw [wf_eq hT ht hxT, col_eq_self h2 (Subset.refl _) (h2 _ ((j_mem_im hT).2 hxT))]

/-- The embedding is the identity on the subsets of `V_ω`. -/
theorem j_eq_wf_of_subset_Vs_omega {x : V} (hx : x ⊆ Vs omega) : (uf G).j x = wf G x := by
  have h1 : Vs (omega : V) ∈ Vs α := Vs_mem_Vs h.lim h.omega_mem
  exact j_eq_wf_of_subset h1 (isTrans_Vs isOrd_omega)
    (im_eq_j_of_leC h1 (ord_mem_Vs h.lim h.omega_mem) im_omega Vs_omega_leC) hx

theorem j_eq_wf_of_mem_Vs_omega {x : V} (hx : x ∈ Vs (omega : V)) : (uf G).j x = wf G x :=
  j_eq_wf_of_subset_Vs_omega (isTrans_Vs isOrd_omega x hx)

/-- The embedding is the identity on `ω` and on its elements. -/
theorem j_eq_wf_of_subset_omega {x : V} (hx : x ⊆ omega) : (uf G).j x = wf G x :=
  j_eq_wf_of_subset_Vs_omega fun z hz => ord_mem_Vs isLim_omega (hx z hz)

theorem wf_omega : wf G omega = omega := by
  rw [← j_eq_wf_of_subset_omega (Subset.refl _)]
  exact (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf G) ![omega]).2 rfl

/-! ### The restrictions of the embedding -/

/-- For `X ∈ V_α`, the restriction of `j` to `X` belongs to the ultrapower. For `X = V_β` this is
the restriction in the proof of Lemma 1.11(4) (`lem:1.11.4-restrict`). It is the restriction to `X`
of the inverse of the collapse of `j[T]`, for a transitive set `T ∈ V_α` with `X ⊆ T`. -/
theorem exists_j_restrict {X : V} (hX : X ∈ Vs α) :
    ∃ g : (uf G).Ult, IsFn g (wf G X) ∧ ∀ x, x ∈ X → app g (wf G x) = (uf G).j x := by
  obtain ⟨T, hT, ht, hXT, -⟩ := exists_isTrans_mem h.lim hX hX
  have h1 : ∀ x, x ∈ X → x ∈ T := ht X hXT
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun w u => u ∈ im G T ∧ w = col (im G T) u) (wf G X)
    fun w hw => by
      obtain ⟨x, hx, rfl⟩ := (mem_wf hX).1 hw
      exact ⟨_, (j_mem_im hT).2 (h1 x hx), wf_eq hT ht (h1 x hx)⟩
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain ⟨h3, h4⟩ := h2 _ ((mem_wf hX).2 ⟨x, hx, rfl⟩)
  exact (isExt_im hT ht).col_inj h3 ((j_mem_im hT).2 (h1 x hx))
    (h4.symm.trans (wf_eq hT ht (h1 x hx)))

end Larson2012
