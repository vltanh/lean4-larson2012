module

public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.StationaryTower.GenericUltrapower
public import Larson2012.StationaryTower.Generics
public import SetModel.StationaryTower.ImageOfTrees

/-!
# The wellfounded part of the generic ultrapower

The elements `im G X` and `wf G x` of `Ult(V, G)`, for `X, x ∈ V_α`.

* `onLevel_sep_iff`, `OnLevel.mono`, `OnLevel.inter`, `OnLevel.split`, `onLevel_not_iff`: the
  sets of `G` at the level `X` are an ultrafilter. `onLevel_power`, `onLevel_subs`: they contain
  `P(X)`, or `[X]^κ`.
* `up_lam_iff`, `up_lam_iff_exists`, `up_lam_of`, `ut_lam`: Łoś's theorem for functions
  `Y ↦ F Y` on a condition.
* `exists_const_of_regressive`: the normality of `G`.
* `im_eq`: `im G X` is represented by `Y ↦ X ∩ Y` on every condition `a ∈ G` with `X ⊆ ⋃ a`.
  `mem_im`: its elements are the `j(x)` for `x ∈ X`.
* `wf_eq`: `wf G x` is the value at `j(x)` of the collapse of `j[T]`, for every transitive set
  `T ∈ V_α` with `x ∈ T`. `mem_wf`: its elements are the `wf G y` for `y ∈ x`. `wfEmb`: the map
  `wf G` is an isomorphism of `V_α` with a transitive part of the ultrapower.
* `col_im`, `ot_im`: the collapses of `j[X]` are those of `X`.
* `wf_ot_eq_cl`, `wf_ord_eq_cl`, `wf_eq_cl_col`: representing functions for `wf G x`.
* `im_eq_j_iff`, `im_eq_j_of_leC`, `j_eq_wf_of_subset`, `j_eq_wf`: sets on which the embedding is
  the identity. `im_omega`, `j_eq_wf_of_subset_Vs_omega`: these include `ω` and the subsets of
  `V_ω`.
* `exists_restrict`: the restriction of `j` to a set `X ∈ V_α` belongs to the ultrapower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}
  {G : Generic (towF o α h)} {n : ℕ}

/-! ### The level of a set in the generic filter -/

theorem onLevel_self {a : V} (ha : a ∈ G) : OnLevel G (sUnion a) a := ⟨ha, rfl⟩

/-- The subset of a condition `a ∈ G` defined by `D` belongs to `G` at the level `⋃ a` if and only
if the traces on `⋃ a` of the elements of some condition `c ∈ G` lie in `a` and have the property
`D`. -/
theorem onLevel_sep_iff {a : V} (ha : a ∈ G) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G (sUnion a) (sep a D) ↔ ∃ c, c ∈ G ∧ Pr c a ∧ ∀ Y, Y ∈ c → D (Y ∩ sUnion a) := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨_, h1, .of_subset (fun Y hY => ((mem_sep hD).1 hY).1) h2,
    fun Y hY => ?_⟩, fun ⟨c, hc, hca, h1⟩ => gen_sep ha hc hca h1 hD⟩
  obtain ⟨h3, h4⟩ := (mem_sep hD).1 hY
  rwa [inter_eq_left_of (subset_sUnion h3)]

/-- The sets of `G` at the level `X` are closed under supersets in `subs o X`. -/
theorem OnLevel.mono {X a b : V} (ha : OnLevel G X a) (hab : a ⊆ b) (hb : b ⊆ subs o X) :
    OnLevel G X b := by
  obtain ⟨ha, rfl⟩ := ha
  exact gen_mono ha hab hb

theorem OnLevel.inter {X a b : V} (ha : OnLevel G X a) (hb : OnLevel G X b) :
    OnLevel G X (a ∩ b) := by
  obtain ⟨ha, rfl⟩ := ha
  exact gen_inter ha hb.1 hb.2.symm

/-- Two sets of `G` at the same level intersect. -/
theorem OnLevel.exists_mem {X a b : V} (ha : OnLevel G X a) (hb : OnLevel G X b) :
    ∃ Y, Y ∈ a ∧ Y ∈ b := by
  obtain ⟨Y, hY⟩ := gen_ne_empty (ha.inter hb).1
  exact ⟨Y, mem_inter.1 hY⟩

/-- If a set of `G` is split in two parts, then one of them is in `G` at the same level. -/
theorem OnLevel.split {X a : V} (ha : OnLevel G X a) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G X (sep a D) ∨ OnLevel G X (sep a fun Y => ¬ D Y) := by
  obtain ⟨ha, rfl⟩ := ha
  exact gen_sep_or ha hD

/-- The part of a set of `G` where `D` fails is in `G` at the same level if and only if the part
where `D` holds is not. -/
theorem onLevel_not_iff {a : V} (ha : a ∈ G) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G (sUnion a) (sep a fun Y => ¬ D Y) ↔ ¬ OnLevel G (sUnion a) (sep a D) := by
  refine ⟨fun h1 h2 => ?_, ((onLevel_self ha).split hD).resolve_left⟩
  obtain ⟨Y, h3, h4⟩ := h1.exists_mem h2
  exact ((mem_sep hD.not).1 h3).2 ((mem_sep hD).1 h4).2

/-- In the full tower, `P(X)` belongs to every generic filter. -/
theorem onLevel_power {h : Suits none α} (G : Generic (towF none α h)) {X : V} (hX : X ∈ Vs α)
    (h0 : X ≠ ∅) : OnLevel G X (power X) := by
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨a, ha, -, h1⟩ := gen_exists_ge hp hX
  exact gen_of_inter ha h0 (by rw [h1]; exact fun z hz => mem_union.2 (.inr hz)) (Subset.refl _)
    fun Y _ => mem_power.2 fun z hz => (mem_inter.1 hz).2

/-- The set `P(X)` or `[X]^κ` belongs to every generic filter that satisfies `MeetsSize`. -/
theorem onLevel_subs (hG : MeetsSize G) {X : V} (hX : X ∈ Vs α) (hF : Fits o X) :
    OnLevel G X (subs o X) := by
  cases o with
  | none => exact onLevel_power G hX hF.1
  | some κ =>
    obtain ⟨x, hx⟩ := nonempty_iff.1 hF.1
    let f : V := lam (FinSeq X) fun _ => x
    have hf : IsFunc f (FinSeq X) X := (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hx
    have h1 := remark1_7_size G hG hX (hF.2 κ rfl) (isClubIn_clubOf (S := pkEq X κ) hf)
    have h2 : clubOf (pkEq X κ) f ⊆ pkEq X κ := fun A hA => (mem_clubOf.1 hA).1
    refine OnLevel.mono (a := clubOf (pkEq X κ) f) ⟨h1, ?_⟩ h2 (Subset.refl _)
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
      exact (mem_pkEq.1 (h2 A hA)).1 z hz
    · obtain ⟨B, h2, h3, h4⟩ := h.exists_closed hF hf hz
      exact mem_sUnion.2 ⟨B, mem_clubOf.2 ⟨h3, h4⟩, h2⟩

/-! ### Łoś's theorem for functions given by operations -/

/-- **Łoś's theorem** for uniformly definable predicates, for functions `Y ↦ F Y` on `a ∈ G`. -/
theorem up_lam_iff_exists {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) ↔
      ∃ c, c ∈ G ∧ Pr c a ∧ ∀ Y, Y ∈ c → P ⟨V⟩ fun i => F i (Y ∩ sUnion a) := by
  rw [up_cl_iff hP (f := fun i => lam a (F i)) (fun _ => ha) fun i => isFn_lam a (hF i)]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨d, hd, h3, h4⟩ := gen_dir hc ha
    refine ⟨d, hd, h4, fun Y hY => ?_⟩
    have h5 : (fun i => app (lam a (F i)) (Y ∩ sUnion c ∩ sUnion a)) =
        fun i => F i (Y ∩ sUnion a) := funext fun i => by
      rw [inter_inter_of (h1 i).1, app_lam (h4.2 Y hY) (hF i)]
    exact h5 ▸ h2 _ (h3.2 Y hY)
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨c, hc, fun _ => h1, fun Y hY => ?_⟩
    simpa only [app_lam (h1.2 Y hY) (hF _)] using h2 Y hY

/-- **Łoś's theorem** for functions `Y ↦ F Y` on a condition `a ∈ G`: a uniformly definable
predicate holds of their classes if and only if the set of the points of `a` where it holds of the
values belongs to `G` at the level `⋃ a`. -/
theorem up_lam_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) ↔
      OnLevel G (sUnion a) (sep a fun Y => P ⟨V⟩ fun i => F i Y) := by
  rw [up_lam_iff_exists hP ha hF, onLevel_sep_iff ha ((hP.dp ⟨V⟩).subst hF)]

/-- A uniformly definable predicate that holds of the values of functions on `a ∈ G` holds of their
classes. -/
theorem up_lam_of {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0))
    (h1 : ∀ Y, Y ∈ a → P ⟨V⟩ fun i => F i Y) : P ⟨(uf G).Ult⟩ fun i => cl G (lam a (F i)) :=
  (up_lam_iff_exists hP ha hF).2 ⟨a, ha, .refl a, fun Y hY => by
    rw [inter_eq_left_of (subset_sUnion hY)]; exact h1 Y hY⟩

/-- The value of a uniformly definable operation at classes of functions is the class of its
values. -/
theorem ut_lam {t : ∀ A : ZModel.{u}, (Fin n → A) → A} (ht : UT.{u} t) {a : V} (ha : a ∈ G)
    {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    t ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) = cl G (lam a fun Y => t ⟨V⟩ fun i => F i Y) := by
  have hd : DT fun c : Fin 1 → V => t ⟨V⟩ fun i => F i (c 0) := (ht.dt ⟨V⟩).subst hF
  have h1 := up_lam_of ht ha (F := Fin.snoc (α := fun _ => V → V) F fun Y => t ⟨V⟩ fun i => F i Y)
    (Fin.lastCases (by simpa using hd) fun i => by simpa using hF i) fun Y _ => by
      simp [Fin.init_def]
  simpa [Fin.init_def] using h1.symm

@[simp] theorem j_mem_j_iff {x y : V} : (uf G).j x ∈ (uf G).j y ↔ x ∈ y :=
  up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (uf G) ![x, y]

@[simp] theorem j_eq_j_iff {x y : V} : (uf G).j x = (uf G).j y ↔ x = y :=
  up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) (uf G) ![x, y]

@[simp] theorem j_subset_j_iff {x y : V} : (uf G).j x ⊆ (uf G).j y ↔ x ⊆ y :=
  up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) (uf G) ![x, y]

theorem j_app (f x : V) : (uf G).j (app f x) = app ((uf G).j f) ((uf G).j x) :=
  (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (uf G) ![app f x, f, x]).2 rfl

/-! ### Normality of the generic filter -/

/-- **Normality.** An operation whose value at each element `Y` of a condition in `G` is an element
of `Y` is constant on a condition in `G`. -/
theorem exists_const_of_regressive {c : V} (hc : c ∈ G) {g : V → V}
    (hg : DT fun c : Fin 1 → V => g (c 0)) (h1 : ∀ Y, Y ∈ c → g Y ∈ Y) :
    ∃ d, d ∈ G ∧ Pr d c ∧ ∃ z, ∀ Y, Y ∈ d → g (Y ∩ sUnion c) = z := by
  have hg' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => g (f c) := fun hf =>
    hg.subst (t := fun _ => _) fun _ => hf
  exact gen_dense hc (D := fun d => ∃ z, ∀ Y, Y ∈ d → g (Y ∩ sUnion c) = z) (fun q hq1 hqc => by
      let f : V := lam q fun Y => g (Y ∩ sUnion c)
      have hf : ∀ {Y}, Y ∈ q → app f Y = g (Y ∩ sUnion c) := fun hY => app_lam hY
      obtain ⟨z, -, hz⟩ := lemma1_4 (f := f) (mem_tow.1 hq1).2.1 (isFn_lam _) fun Y hY => by
        rw [hf hY]; exact (mem_inter.1 (h1 _ (hqc.2 Y hY))).1
      have h4 := stat_sUnion hz
      have h5 : ∀ Y, Y ∈ sep q (fun A => app f A = z) ↔ Y ∈ q ∧ app f Y = z := fun Y => mem_sep
      have h6 : sep q (fun A => app f A = z) ⊆ q := fun Y hY => ((h5 Y).1 hY).1
      refine ⟨_, mem_tow_of_subset h.lim hq1 h6 (by rw [Stat, h4]; exact hz) h4,
        .of_subset h6 h4, z, fun Y hY => ?_⟩
      obtain ⟨h7, h8⟩ := (h5 Y).1 hY
      rw [← hf h7, h8]) (by prove_def)

/-! ### The element `j[X]` -/

/-- Every element of `V_α` is a subset of `⋃ a` for some `a ∈ G`. -/
theorem gen_exists_subset (G : Generic (towF o α h)) {S : V} (hS : S ∈ Vs α) :
    ∃ a, a ∈ G ∧ S ⊆ sUnion a := by
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨a, ha, -, h1⟩ := gen_exists_ge hp hS
  exact ⟨a, ha, by rw [h1]; exact fun z hz => mem_union.2 (.inr hz)⟩

theorem gen_mem_Vs_of_subset {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) : X ∈ Vs α :=
  isTrans_mem_Vs h.lim hX (gen_sUnion_mem_Vs ha)

/-- The element `im G X` is represented by `Y ↦ X ∩ Y` on every condition `a ∈ G` with
`X ⊆ ⋃ a`. -/
theorem im_eq {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) :
    im G X = cl G (lam a fun Y => X ∩ Y) := by
  have h1 : ∃ a, a ∈ (uf G).J ∧ X ⊆ sUnion a := ⟨a, ha, hX⟩
  have hf : ∀ b : V, IsFn (lam b fun Y => X ∩ Y) b := fun b => isFn_lam b
  obtain ⟨hb, hXb⟩ := h1.choose_spec
  have h2 : im G X = cl G (lam h1.choose fun Y => X ∩ Y) := by
    rw [im, dite_eq_left h1]; exact (cl_eq_cls hb (hf _)).symm
  rw [h2]
  obtain ⟨c, hc, h3, h4⟩ := gen_dir hb ha
  refine (cl_eq_iff hb ha (hf _) (hf _)).2 ⟨c, hc, h3, h4, fun Y hY => ?_⟩
  have h5 : ∀ {b : V}, X ⊆ sUnion b → X ∩ (Y ∩ sUnion b) = X ∩ Y := fun hb => ext fun z => by
    simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hb z h.1⟩⟩
  rw [app_lam (h3.2 Y hY), app_lam (h4.2 Y hY), h5 hXb, h5 hX]

/-- For `a ∈ G` with `X ⊆ ⋃ a`, the function `Y ↦ X ∩ Y` on `a` represents `j[X]`: a function with
values in `X ∩ Y` is constant on a condition in `G` by normality, and every element of `X` is in
almost all `Y`. -/
theorem mem_cl_inter {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) {z : (uf G).Ult} :
    z ∈ cl G (lam a fun Y => X ∩ Y) ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  constructor
  · intro hz
    obtain ⟨b, g, hb, hg, rfl⟩ := exists_cl z
    obtain ⟨c, hc, h1, h2, h3⟩ := (cl_mem_iff hb ha hg (isFn_lam a)).1 hz
    have h4 : ∀ Y, Y ∈ c → app g (Y ∩ sUnion b) ∈ X ∧ app g (Y ∩ sUnion b) ∈ Y := fun Y hY => by
      have h5 := h3 Y hY
      rw [app_lam (h2.2 Y hY)] at h5
      exact ⟨(mem_inter.1 h5).1, (mem_inter.1 (mem_inter.1 h5).2).1⟩
    obtain ⟨d, hd, h5, x, h6⟩ := exists_const_of_regressive hc
      (g := fun Y => app g (Y ∩ sUnion b)) (by prove_def) fun Y hY => (h4 Y hY).2
    have h7 : ∀ Y, Y ∈ d → app g (Y ∩ sUnion b) = x := fun Y hY => by
      rw [← h6 Y hY, inter_inter_of h1.1]
    obtain ⟨Y, hY⟩ := gen_ne_empty hd
    refine ⟨x, h6 Y hY ▸ (h4 _ (h5.2 Y hY)).1, ?_⟩
    rw [← cl_const hb]
    refine (cl_eq_iff hb hb hg (isFn_lam b)).2 ⟨d, hd, h5.trans h1, h5.trans h1, fun Y hY => ?_⟩
    rw [h7 Y hY, app_lam ((h5.trans h1).2 Y hY)]
  · rintro ⟨x, hx, rfl⟩
    have hd : DT fun c : Fin 1 → V => X ∩ c 0 := by prove_def
    obtain ⟨c, hc, h1, h2⟩ := (onLevel_sep_iff ha).1 (gen_fine ha (hX x hx))
    rw [← cl_const ha]
    refine (up_lam_iff_exists (P := fun _ c => c 0 ∈ c 1) (by prove_up) ha
      (F := ![fun _ => x, fun Y => X ∩ Y]) fun i => ?_).2
        ⟨c, hc, h1, fun Y hY => mem_inter.2 ⟨hx, h2 Y hY⟩⟩
    fin_cases i <;> [exact .const x; exact hd]

/-- **The elements of `im G X`** are the `j(x)` for `x ∈ X`. -/
theorem mem_im {X : V} (hX : X ∈ Vs α) {z : (uf G).Ult} :
    z ∈ im G X ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  obtain ⟨a, ha, h1⟩ := gen_exists_subset G hX
  rw [im_eq ha h1, mem_cl_inter ha h1]

theorem j_mem_im {X x : V} (hX : X ∈ Vs α) : (uf G).j x ∈ im G X ↔ x ∈ X := by
  rw [mem_im hX]
  exact ⟨fun ⟨y, hy, h1⟩ => j_eq_j_iff.1 h1 ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem im_subset_im {X Y : V} (hX : X ∈ Vs α) (hY : Y ∈ Vs α) : im G X ⊆ im G Y ↔ X ⊆ Y := by
  refine ⟨fun h1 x hx => (j_mem_im hY).1 (h1 _ ((j_mem_im hX).2 hx)), fun h1 z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (mem_im hX).1 hz
  exact (j_mem_im hY).2 (h1 x hx)

theorem im_subset_j {X : V} (hX : X ∈ Vs α) : im G X ⊆ (uf G).j X := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := (mem_im hX).1 hz
  exact j_mem_j_iff.2 hx

theorem im_mem_j_power {X : V} (hX : X ∈ Vs α) : im G X ∈ (uf G).j (power X) := by
  have h1 : (uf G).j (power X) = power ((uf G).j X) :=
    (up_j_iff (P := fun _ c => c 0 = power (c 1)) (by prove_up) (uf G) ![power X, X]).2 rfl
  rw [h1]; exact mem_power.2 (im_subset_j hX)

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
`T ∈ V_α` with `x ∈ T`. -/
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

/-- The map `wf G`, as an isomorphism of `V_α` with a transitive part of the ultrapower. -/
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

/-- The collapse of `j[X]` at `j(x)` is the collapse of `X` at `x`. -/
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

theorem isTrans_ot (X : V) : IsTrans (ot X) := fun y hy z hz => by
  obtain ⟨x, -, rfl⟩ := mem_ot.1 hy
  obtain ⟨w, -, hw, rfl⟩ := mem_col.1 hz
  exact mem_ot.2 ⟨w, hw, rfl⟩

/-- For a transitive set `T`, the transitive collapse of `j[T]` is `T`. -/
theorem ot_im_of_isTrans {T : V} (hT : T ∈ Vs α) (ht : IsTrans T) : ot (im G T) = wf G T := by
  rw [ot_im hT, ot_eq_self ht]

/-! ### Representing functions -/

/-- The function `Y ↦ ot(X ∩ Y)` represents the transitive collapse of `X`. -/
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
image of `x` under the collapse of `T ∩ Y`. -/
theorem wf_eq_cl_col {T x a : V} (hT : IsTrans T) (hx : x ∈ T) (ha : a ∈ G)
    (hTa : T ⊆ sUnion a) : wf G x = cl G (lam a fun Y => col (T ∩ Y) x) := by
  have hd : DT fun c : Fin 1 → V => T ∩ c 0 := by prove_def
  rw [wf_eq (gen_mem_Vs_of_subset ha hTa) hT hx, im_eq ha hTa, ← cl_const ha]
  exact ut_lam (t := fun _ c => col (c 0) (c 1)) (by prove_up) ha
    (F := ![fun Y => T ∩ Y, fun _ => x]) fun i => by fin_cases i <;> [exact hd; exact .const x]

/-! ### Sets on which the embedding is the identity -/

theorem im_eq_j_iff {X : V} (hX : X ∈ Vs α) :
    im G X = (uf G).j X ↔ ∀ z, z ∈ (uf G).j X → ∃ x, x ∈ X ∧ z = (uf G).j x :=
  ⟨fun h1 _ hz => (mem_im hX).1 (h1 ▸ hz), fun h1 =>
    Subset.antisymm (im_subset_j hX) fun z hz => (mem_im hX).2 (h1 z hz)⟩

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

/-- The set `j[ω]` is inductive, so that it contains the natural numbers of the ultrapower. -/
theorem im_omega : im G omega = (uf G).j omega := by
  have hω : (omega : V) ∈ Vs α := ord_mem_Vs h.lim h.omega_mem
  have h1 : (uf G).j omega = omega :=
    (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf G) ![omega]).2 rfl
  have h2 : (uf G).j ∅ = ∅ :=
    (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) (uf G) ![∅]).2 rfl
  have h3 : ∀ k, (uf G).j (succ k) = succ ((uf G).j k) := fun k =>
    (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) (uf G) ![succ k, k]).2 rfl
  refine Subset.antisymm (im_subset_j hω) fun z hz => ?_
  rw [h1] at hz
  refine mem_omega.1 hz _ ⟨by rw [← h2, j_mem_im hω]; exact empty_mem_omega, fun u hu => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (mem_im hω).1 hu
  rw [← h3, j_mem_im hω]; exact succ_mem_omega hk

/-- If `j[κ] = j(κ)`, then `j[X] = j(X)` for the sets `X ∈ V_α` of size at most `κ`. -/
theorem im_eq_j_of_leC {X κ : V} (hX : X ∈ Vs α) (hκ : κ ∈ Vs α) (h1 : im G κ = (uf G).j κ)
    (h2 : X ≼ᶜ κ) : im G X = (uf G).j X := by
  refine (im_eq_j_iff hX).2 fun z hz => ?_
  obtain ⟨i, hi⟩ := h2
  have h3 : IsInj ((uf G).j i) ((uf G).j X) ((uf G).j κ) :=
    (up_j_iff (P := fun _ c => IsInj (c 0) (c 1) (c 2)) (by prove_up) (uf G) ![i, X, κ]).2 hi
  have h4 := h3.1.app_mem hz
  rw [← h1] at h4
  obtain ⟨ξ, hξ, h5⟩ := (mem_im hκ).1 h4
  -- the statement that `ξ` is a value of `i` is transferred to `V`
  obtain ⟨x, hx, h6⟩ := (up_j_iff (P := fun _ c => ∃ x, x ∈ c 0 ∧ app (c 1) x = c 2) (by prove_up)
    (uf G) ![X, i, ξ]).1 ⟨z, hz, h5⟩
  have h6 : app i x = ξ := h6
  refine ⟨x, hx, h3.2 _ _ hz (j_mem_j_iff.2 hx) ?_⟩
  rw [h5, ← j_app, h6]

theorem Vs_omega_leC : Vs (omega : V) ≼ᶜ omega := by
  rw [Vs_eq_bigU]
  refine bigU_leC_ord isOrd_omega (Subset.refl _) (.refl _) (by prove_def) fun k hk => ?_
  refine countable_of_mem_Vs_omega (power_mem_Vs isLim_omega (Vs_mem_Vs isLim_omega hk))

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

/-- For `X ∈ V_α`, the restriction of `j` to `X` belongs to the ultrapower. -/
theorem exists_restrict {X : V} (hX : X ∈ Vs α) :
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
