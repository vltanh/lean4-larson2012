module

public import Larson2012.StationaryTower.GenericUltrapower
public import SetModel.StationaryTower.ImageOfTrees

/-!
# The wellfounded part of the generic ultrapower
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}
  {G : Generic (towF o α h)} {n : ℕ}

/-! ### Classes of functions -/

theorem mem_tow_of_mem {a : V} (ha : a ∈ G) : a ∈ tow o α := G.mem_P ha

theorem cl_eq_cls {f a : V} (ha : a ∈ G) (hf : IsFn f a) :
    cl G f = (uf G).cls ⟨f, a, ha, hf⟩ :=
  dite_eq_left (c := ∃ a, a ∈ (uf G).J ∧ IsFn f a) ⟨a, ha, hf⟩

theorem cl_lam {a : V} (ha : a ∈ G) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    cl G (lam a F) = (uf G).cls ((uf G).fnOf a ha F hF) := cl_eq_cls ha (isFn_lam a hF)

/-- Every element of the ultrapower is represented by a function with domain in `G`. -/
theorem exists_eq_cl (u : (uf G).Ult) : ∃ a f, a ∈ G ∧ IsFn f a ∧ u = cl G f := by
  obtain ⟨⟨f, a, ha, hf⟩, rfl⟩ := (uf G).cls_surjective u
  exact ⟨a, f, ha, hf, (cl_eq_cls ha hf).symm⟩

/-! ### The level of a set in the generic filter -/

/-- A condition that a condition in `G` projects to is in `G`. -/
theorem mem_of_pr {a c : V} (hc : c ∈ G) (ha : a ∈ tow o α) (hca : Pr c a) : a ∈ G :=
  G.up hc (le_towF.2 ⟨mem_tow_of_mem hc, ha, hca⟩)

theorem onLevel_self {a : V} (ha : a ∈ G) : OnLevel G (sUnion a) a := ⟨ha, rfl⟩

/-- The subset of a condition `a` defined by `D` belongs to `G` at the level `⋃ a` if and only if the
traces on `⋃ a` of the elements of some condition `c ∈ G` lie in `a` and have the property `D`. -/
theorem onLevel_sep_iff {a : V} (ha : a ∈ tow o α) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G (sUnion a) (sep a D) ↔ ∃ c, c ∈ G ∧ Pr c a ∧ ∀ Y, Y ∈ c → D (Y ∩ sUnion a) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, .of_subset (fun Y hY => ((mem_sep hD).1 hY).1) h2, fun Y hY => ?_⟩
    obtain ⟨h3, h4⟩ := (mem_sep hD).1 hY
    rwa [inter_eq_left_of (subset_sUnion h3)]
  rintro ⟨c, hc, hca, h1⟩
  have h2 : ∀ Y, Y ∈ c → Y ∩ sUnion a ∈ sep a D := fun Y hY =>
    (mem_sep hD).2 ⟨hca.2 Y hY, h1 Y hY⟩
  have h3 := lemma1_3_1 (mem_tow.1 ha).2.1.1 hca.1 (mem_tow.1 (mem_tow_of_mem hc)).2.1
  have h4 : IsStatIn (power (sUnion a)) (sUnion a) (sep a D) := by
    refine ⟨h3.1, fun A hA => mem_power.2 (subset_sUnion ((mem_sep hD).1 hA).1), fun d hd => ?_⟩
    obtain ⟨A, hA, hAd⟩ := h3.2.2 d hd
    obtain ⟨Y, hY, rfl⟩ := (mem_repl (by prove_def)).1 hA
    exact ⟨_, h2 Y hY, hAd⟩
  have h5 := stat_sUnion h4
  refine ⟨mem_of_pr hc (mem_tow_of_subset h.lim ha (fun A hA => ((mem_sep hD).1 hA).1)
    (by rw [Stat, h5]; exact h4) h5) ⟨by rw [h5]; exact hca.1, ?_⟩, h5⟩
  rw [h5]; exact h2

/-- The sets of `G` at the level `X` are closed under supersets in `subs o X`. -/
theorem OnLevel.mono {X a b : V} (ha : OnLevel G X a) (hab : a ⊆ b) (hb : b ⊆ subs o X) :
    OnLevel G X b := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨h1, h2, h3⟩ := mem_tow.1 (mem_tow_of_mem ha)
  have h4 : IsStatIn (power (sUnion a)) (sUnion a) b := by
    refine ⟨h2.1, fun A hA => subs_subset o _ A (hb A hA), fun d hd => ?_⟩
    obtain ⟨A, hA, hAd⟩ := h2.2.2 d hd
    exact ⟨A, hab A hA, hAd⟩
  have h5 := stat_sUnion h4
  refine ⟨mem_of_pr ha (mem_tow.2 ⟨isTrans_mem_Vs h.lim (fun A hA => subs_subset o _ A (hb A hA))
    (power_mem_Vs h.lim (sUnion_mem_Vs h.lim h1)), by rw [Stat, h5]; exact h4, by rwa [h5]⟩)
    ⟨by rw [h5]; exact Subset.refl _, fun A hA => ?_⟩, h5⟩
  rw [h5, inter_eq_left_of (subset_sUnion hA)]; exact hab A hA

theorem OnLevel.inter {X a b : V} (ha : OnLevel G X a) (hb : OnLevel G X b) :
    OnLevel G X (a ∩ b) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, h1⟩ := hb
  obtain ⟨c, hc, h2, h3⟩ := (uf G).dir _ _ ha hb
  rw [show a ∩ b = sep a fun Y => Y ∈ b from ext fun z => by rw [mem_inter, mem_sep] ]
  exact (onLevel_sep_iff (mem_tow_of_mem ha)).2 ⟨c, hc, h2, fun Y hY => h1 ▸ h3.2 Y hY⟩

/-- Two sets of `G` at the same level intersect. -/
theorem OnLevel.exists_mem {X a b : V} (ha : OnLevel G X a) (hb : OnLevel G X b) :
    ∃ Y, Y ∈ a ∧ Y ∈ b := by
  obtain ⟨Y, hY⟩ := nonempty_iff.1 fun h1 => (uf G).empty_notMem (h1 ▸ (ha.inter hb).1)
  exact ⟨Y, mem_inter.1 hY⟩

/-- A set of `G` that is split in two parts has a part in `G` at the same level. -/
theorem OnLevel.split {X a : V} (ha : OnLevel G X a) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G X (sep a D) ∨ OnLevel G X (sep a fun Y => ¬ D Y) := by
  obtain ⟨ha, rfl⟩ := ha
  have ha' := mem_tow_of_mem ha
  obtain ⟨c, hc, h1, h2⟩ := (uf G).ultra a ha (sep a D)
  refine h2.imp (fun h2 => (onLevel_sep_iff ha' hD).2 ⟨c, hc, h1, fun Y hY =>
    ((mem_sep hD).1 (h2 Y hY)).2⟩) fun h2 => (onLevel_sep_iff ha' hD.not).2 ⟨c, hc, h1,
      fun Y hY h3 => h2 Y hY ((mem_sep hD).2 ⟨h1.2 Y hY, h3⟩)⟩

/-- The part of a set of `G` where `D` fails is in `G` at the same level if and only if the part
where `D` holds is not. -/
theorem onLevel_not_iff {a : V} (ha : a ∈ G) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G (sUnion a) (sep a fun Y => ¬ D Y) ↔ ¬ OnLevel G (sUnion a) (sep a D) := by
  refine ⟨fun h1 h2 => ?_, ((onLevel_self ha).split hD).resolve_left⟩
  obtain ⟨Y, h3, h4⟩ := h1.exists_mem h2
  exact ((mem_sep hD.not).1 h3).2 ((mem_sep hD).1 h4).2

/-! ### Łoś's theorem -/

/-- **Łoś's theorem** for uniformly definable predicates and functions on a condition `a ∈ G`. -/
theorem up_cl_iff_exists {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) ↔
      ∃ c, c ∈ G ∧ Pr c a ∧ ∀ Y, Y ∈ c → P ⟨V⟩ fun i => F i (Y ∩ sUnion a) := by
  have h1 : (fun i => cl G (lam a (F i))) = fun i => (uf G).cls ((uf G).fnOf a ha (F i) (hF i)) :=
    funext fun i => cl_lam ha (hF i)
  rw [h1, up_cls_iff hP]
  constructor
  · rintro ⟨c, hc, h2, h3⟩
    obtain ⟨d, hd, h4, h5⟩ := (uf G).dir c a hc ha
    refine ⟨d, hd, h5, fun Y hY => ?_⟩
    have h6 := TowerUF.AE.below h2 h3 h4 Y hY
    simpa only [(uf G).fnOf_ev ha (hF _) h5 hY] using h6
  · rintro ⟨c, hc, h2, h3⟩
    refine ⟨c, hc, fun i => ((uf G).fnOf_dm ha (hF i)).symm ▸ h2, fun Y hY => ?_⟩
    simpa only [(uf G).fnOf_ev ha (hF _) h2 hY] using h3 Y hY

/-- **Łoś's theorem** on a condition `a ∈ G`: a uniformly definable predicate holds of the classes of
functions on `a` if and only if the set of the points of `a` where it holds of the values belongs to
`G` at the level `⋃ a`. -/
theorem up_cl_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) ↔
      OnLevel G (sUnion a) (sep a fun Y => P ⟨V⟩ fun i => F i Y) := by
  rw [up_cl_iff_exists hP ha hF, onLevel_sep_iff (mem_tow_of_mem ha) ((hP.dp ⟨V⟩).subst hF)]

/-- A uniformly definable predicate that holds of the values of functions on `a ∈ G` holds of their
classes. -/
theorem up_cl_of {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0))
    (h1 : ∀ Y, Y ∈ a → P ⟨V⟩ fun i => F i Y) : P ⟨(uf G).Ult⟩ fun i => cl G (lam a (F i)) :=
  (up_cl_iff_exists hP ha hF).2 ⟨a, ha, .refl a, fun Y hY => by
    rw [inter_eq_left_of (subset_sUnion hY)]; exact h1 Y hY⟩

/-- The value of a uniformly definable operation at classes of functions is the class of its
values. -/
theorem ut_cl {t : ∀ A : ZModel.{u}, (Fin n → A) → A} (ht : UT.{u} t) {a : V} (ha : a ∈ G)
    {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    t ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) = cl G (lam a fun Y => t ⟨V⟩ fun i => F i Y) := by
  have hd : DT fun c : Fin 1 → V => t ⟨V⟩ fun i => F i (c 0) := (ht.dt ⟨V⟩).subst hF
  have h1 := up_cl_of ht ha (F := Fin.snoc (α := fun _ => V → V) F fun Y => t ⟨V⟩ fun i => F i Y)
    (Fin.lastCases (by simpa using hd) fun i => by simpa using hF i) fun Y _ => by
      simp [Fin.init_def]
  simpa [Fin.init_def] using h1.symm

/-- The constant functions on the elements of `G` represent the values of the embedding. -/
theorem cl_const {a : V} (ha : a ∈ G) (x : V) : cl G (lam a fun _ => x) = (uf G).j x := by
  rw [cl_lam ha, TowerUF.j, TowerUF.cls_eq]
  obtain ⟨c, hc, h1, h2⟩ := (uf G).dir _ _ ha ((uf G).cst x).dm_mem
  have hd : DT fun _ : Fin 1 → V => x := .const x
  refine ⟨c, hc, ((uf G).fnOf_dm ha (F := fun _ => x) hd).symm ▸ h1, h2, fun Y hY => ?_⟩
  rw [(uf G).fnOf_ev ha (F := fun _ => x) hd h1 hY, (uf G).cst_ev x h2 hY]

@[simp] theorem j_mem_j_iff {x y : V} : (uf G).j x ∈ (uf G).j y ↔ x ∈ y :=
  up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (uf G) ![x, y]

@[simp] theorem j_eq_j_iff {x y : V} : (uf G).j x = (uf G).j y ↔ x = y :=
  up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) (uf G) ![x, y]

@[simp] theorem j_subset_j_iff {x y : V} : (uf G).j x ⊆ (uf G).j y ↔ x ⊆ y :=
  up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) (uf G) ![x, y]

/-! ### Fineness and normality of the generic filter -/

/-- The generic filter is fine: each element of `⋃ a` is in almost all sets. -/
theorem exists_mem_fine {a x : V} (ha : a ∈ G) (hx : x ∈ sUnion a) :
    ∃ c, c ∈ G ∧ Pr c a ∧ ∀ Y, Y ∈ c → x ∈ Y := by
  have hD : ∀ Y, Y ∈ sep a (fun Y => x ∈ Y) ↔ Y ∈ a ∧ x ∈ Y := fun Y => mem_sep
  obtain ⟨c, hc, h1, h2 | h2⟩ := (uf G).ultra a ha (sep a fun Y => x ∈ Y)
  · exact ⟨c, hc, h1, fun Y hY => (mem_inter.1 ((hD _).1 (h2 Y hY)).2).1⟩
  · obtain ⟨Y, hY, hxY⟩ := mem_sUnion.1 (h1.1 x hx)
    exact (h2 Y hY ((hD _).2 ⟨h1.2 Y hY, mem_inter.2 ⟨hxY, hx⟩⟩)).elim

/-- **Normality.** An operation whose value at each element `Y` of a condition in `G` is an element
of `Y` is constant on a condition in `G`. -/
theorem exists_const_of_regressive {c : V} (hc : c ∈ G) {g : V → V}
    (hg : DT fun c : Fin 1 → V => g (c 0)) (h1 : ∀ Y, Y ∈ c → g Y ∈ Y) :
    ∃ d, d ∈ G ∧ Pr d c ∧ ∃ z, ∀ Y, Y ∈ d → g (Y ∩ sUnion c) = z := by
  have hg' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => g (f c) := fun hf =>
    hg.subst (t := fun _ => _) fun _ => hf
  obtain ⟨d, hd, h2, h3⟩ := G.meets_below (D := fun d => ∃ z, ∀ Y, Y ∈ d → g (Y ∩ sUnion c) = z)
    (by prove_def) hc fun q hq => by
      obtain ⟨hq1, hc1, hqc⟩ := le_towF.1 hq
      let f : V := lam q fun Y => g (Y ∩ sUnion c)
      have hf : ∀ {Y}, Y ∈ q → app f Y = g (Y ∩ sUnion c) := fun hY => app_lam hY
      obtain ⟨z, -, hz⟩ := lemma1_4 (f := f) (mem_tow.1 hq1).2.1 (isFn_lam _) fun Y hY => by
        rw [hf hY]; exact (mem_inter.1 (h1 _ (hqc.2 Y hY))).1
      have h4 := stat_sUnion hz
      have h5 : ∀ Y, Y ∈ sep q (fun A => app f A = z) ↔ Y ∈ q ∧ app f Y = z := fun Y => mem_sep
      have h6 : sep q (fun A => app f A = z) ⊆ q := fun Y hY => ((h5 Y).1 hY).1
      refine ⟨_, le_towF.2 ⟨mem_tow_of_subset h.lim hq1 h6 (by rw [Stat, h4]; exact hz) h4, hq1,
        .of_subset h6 h4⟩, z, fun Y hY => ?_⟩
      obtain ⟨h7, h8⟩ := (h5 Y).1 hY
      rw [← hf h7, h8]
  exact ⟨d, hd, (le_towF.1 h2).2.2, h3⟩

/-- A stationary set of subsets of `X` in `S` is stationary in `P(X)`. -/
theorem IsStatIn.power {S X a : V} (h1 : IsStatIn S X a) : IsStatIn (power X) X a := by
  rw [isStatIn_iff] at h1 ⊢
  refine ⟨h1.1, h1.2.1, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hf⟩ := h1.2.2 f hf
  exact ⟨A, hA, h1.2.1 A hA, hf⟩

/-- For `Y ⊇ ⋃ a`, the elements of `subs o Y` with trace in `a` form a condition below `a`. -/
theorem lift_mem_tow {a Y : V} (h : Suits o α) (ha : a ∈ tow o α) (haY : sUnion a ⊆ Y)
    (hY : Y ∈ Vs α) : sep (subs o Y) (fun B => B ∩ sUnion a ∈ a) ∈ tow o α ∧
      sUnion (sep (subs o Y) fun B => B ∩ sUnion a ∈ a) = Y := by
  obtain ⟨h1, h2, h3⟩ := mem_tow.1 ha
  have hm : ∀ B, B ∈ sep (subs o Y) (fun B => B ∩ sUnion a ∈ a) ↔
      B ∈ subs o Y ∧ B ∩ sUnion a ∈ a := fun B => mem_sep
  have h4 : IsStatIn (power Y) Y (sep (subs o Y) fun B => B ∩ sUnion a ∈ a) := by
    cases o with
    | none => exact lemma1_3_2 haY h2
    | some κ =>
      obtain ⟨hκ, hω, -⟩ := h.size κ rfl
      obtain ⟨x, hx⟩ := nonempty_iff.1 h2.1
      obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
      refine (lemma1_3_3 hκ hω ((mem_pkEq.1 (h3 A hA)).2.2.trans
        (leC_of_subset (subset_sUnion hA))) haY (isStatIn_iff.2 ⟨h2.1, h2.2.1, fun f hf => ?_⟩)).power
      obtain ⟨A, hA, hf⟩ := (stat_iff.1 h2).2 f hf
      exact ⟨A, hA, h3 A hA, hf⟩
  have h5 := stat_sUnion h4
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs h.lim (fun B hB => subs_subset o Y B ((hm B).1 hB).1)
    (power_mem_Vs h.lim hY), by rw [Stat, h5]; exact h4, ?_⟩, h5⟩
  rw [h5]; exact fun B hB => ((hm B).1 hB).1

/-- The unions of the conditions in `G` cover `V_α`: every `S ∈ V_α` is a subset of `⋃ a` for some
`a ∈ G`, and `a` can be taken below a given condition in `G`. -/
theorem exists_mem_subset_sUnion {S p : V} (hS : S ∈ Vs α) (hp : p ∈ G) :
    ∃ a, a ∈ G ∧ Pr a p ∧ S ⊆ sUnion a := by
  obtain ⟨a, ha, h1, h2⟩ := G.meets_below (D := fun a => S ⊆ sUnion a) (by prove_def) hp
    fun q hq => by
      have hq := (le_towF.1 hq).1
      obtain ⟨h1, h2⟩ := lift_mem_tow h hq (Y := sUnion q ∪ S)
        (fun z hz => mem_union.2 (.inl hz))
        (union_mem_Vs h.lim (sUnion_mem_Vs h.lim (mem_tow.1 hq).1) hS)
      refine ⟨_, le_towF.2 ⟨h1, hq, by rw [h2]; exact fun z hz => mem_union.2 (.inl hz),
        fun B hB => ((mem_sep).1 hB).2⟩, by rw [h2]; exact fun z hz => mem_union.2 (.inr hz)⟩
  exact ⟨a, ha, (le_towF.1 h1).2.2, h2⟩

/-- In the full tower, `P(X)` belongs to every generic filter. -/
theorem onLevel_power {h : Suits none α} (G : Generic (towF none α h)) {X : V} (hX : X ∈ Vs α)
    (h0 : X ≠ ∅) : OnLevel G X (power X) := by
  have h1 : Fits none X := ⟨h0, fun κ hκ => by cases hκ⟩
  have h2 : sUnion (power X) = X := h.sUnion_subs h1
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨a, ha, -, h3⟩ := exists_mem_subset_sUnion hX hp
  refine ⟨mem_of_pr ha (h.subs_mem h1 hX) ⟨by rwa [h2], fun Y _ => ?_⟩, h2⟩
  rw [h2]; exact mem_power.2 fun z hz => (mem_inter.1 hz).2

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
    refine OnLevel.mono (a := clubOf (pkEq X κ) f) ⟨h1, ?_⟩ (fun A hA => (mem_clubOf.1 hA).1)
      (Subset.refl _)
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
      exact (mem_pkEq.1 (mem_clubOf.1 hA).1).1 z hz
    · obtain ⟨B, h2, h3, h4⟩ := h.exists_closed hF hf hz
      exact mem_sUnion.2 ⟨B, mem_clubOf.2 ⟨h3, h4⟩, h2⟩

theorem mem_Vs_of_subset_sUnion {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) : X ∈ Vs α :=
  isTrans_mem_Vs h.lim hX (sUnion_mem_Vs h.lim (mem_tow.1 (mem_tow_of_mem ha)).1)

/-! ### The element `j[X]` -/

/-- The element `im G X` is represented by `Y ↦ X ∩ Y` on every condition `a ∈ G` with
`X ⊆ ⋃ a`. -/
theorem im_eq {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) :
    im G X = cl G (lam a fun Y => X ∩ Y) := by
  have h1 : ∃ a, a ∈ (uf G).J ∧ X ⊆ sUnion a := ⟨a, ha, hX⟩
  have hd : DT fun c : Fin 1 → V => X ∩ c 0 := by prove_def
  rw [im, dite_eq_left h1, cl_lam ha, TowerUF.cls_eq]
  obtain ⟨c, hc, h2, h3⟩ := (uf G).dir _ _ h1.choose_spec.1 ha
  refine ⟨c, hc, ((uf G).fnOf_dm h1.choose_spec.1 hd).symm ▸ h2, ((uf G).fnOf_dm ha hd).symm ▸ h3,
    fun Y hY => ?_⟩
  rw [(uf G).fnOf_ev h1.choose_spec.1 hd h2 hY, (uf G).fnOf_ev ha hd h3 hY]
  have h4 : ∀ {b : V}, X ⊆ sUnion b → X ∩ (Y ∩ sUnion b) = X ∩ Y := fun hb => ext fun z => by
    simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hb z h.1⟩⟩
  rw [h4 h1.choose_spec.2, h4 hX]

/-- For `a ∈ G` with `X ⊆ ⋃ a`, the function `Y ↦ X ∩ Y` on `a` represents `j[X]`: a function with
values in `X ∩ Y` is constant on a condition in `G` by normality, and every element of `X` is in
almost all `Y`. -/
theorem mem_cl_inter {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a) {z : (uf G).Ult} :
    z ∈ cl G (lam a fun Y => X ∩ Y) ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  have hd : DT fun c : Fin 1 → V => X ∩ c 0 := by prove_def
  constructor
  · intro hz
    obtain ⟨g, rfl⟩ := (uf G).cls_surjective z
    rw [cl_lam ha, TowerUF.cls_mem] at hz
    obtain ⟨c, hc, h1, h2, h3⟩ := hz
    rw [(uf G).fnOf_dm ha hd] at h2
    have h4 : ∀ Y, Y ∈ c → g.ev Y ∈ X ∧ g.ev Y ∈ Y := fun Y hY => by
      have h5 := h3 Y hY
      rw [(uf G).fnOf_ev ha hd h2 hY] at h5
      obtain ⟨h5, h6⟩ := mem_inter.1 h5
      exact ⟨h5, (mem_inter.1 h6).1⟩
    obtain ⟨d, hd, h5, x, h6⟩ :=
      exists_const_of_regressive hc (g.ev_def (.var 0)) fun Y hY => (h4 Y hY).2
    have h7 : ∀ Y, Y ∈ d → g.ev Y = x := fun Y hY => by
      rw [← g.ev_inter h1, h6 Y hY]
    obtain ⟨Y, hY⟩ := nonempty_iff.1 fun h => (uf G).empty_notMem (h ▸ hd)
    refine ⟨x, ?_, TowerUF.cls_eq.2 ?_⟩
    · rw [← h6 Y hY]; exact (h4 _ (h5.2 Y hY)).1
    · obtain ⟨e, he, h8, h9⟩ := (uf G).dir _ _ hd ((uf G).cst x).dm_mem
      refine ⟨e, he, h8.trans (h5.trans h1), h9, fun Y hY => ?_⟩
      rw [(uf G).cst_ev x h9 hY, ← h7 _ (h8.2 Y hY), g.ev_inter (h5.trans h1)]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, h1, h2⟩ := exists_mem_fine ha (hX x hx)
    rw [← cl_const ha]
    refine (up_cl_iff_exists (P := fun _ c => c 0 ∈ c 1) (by prove_up) ha
      (F := ![fun _ => x, fun Y => X ∩ Y]) (fun i => ?_)).2 ⟨c, hc, h1, fun Y hY => ?_⟩
    · fin_cases i <;> [exact .const x; exact hd]
    · exact mem_inter.2 ⟨hx, mem_inter.2 ⟨h2 Y hY, hX x hx⟩⟩

/-- **The elements of `im G X`** are the `j(x)` for `x ∈ X`. -/
theorem mem_im {X : V} (hX : X ∈ Vs α) {z : (uf G).Ult} :
    z ∈ im G X ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨a, ha, -, h1⟩ := exists_mem_subset_sUnion hX hp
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

theorem isTrans_wf {x : V} (hx : x ∈ Vs α) (ht : IsTrans x) : IsTrans (wf G x) := fun u hu v hv => by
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

theorem mem_ot {X z : V} : z ∈ ot X ↔ ∃ x, x ∈ X ∧ z = col X x := by
  rw [ot, mem_col]
  exact ⟨fun ⟨x, h1, _, h2⟩ => ⟨x, h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, h1, h1, h2⟩⟩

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
  rw [← ot_im (mem_Vs_of_subset_sUnion ha hX), im_eq ha hX]
  exact ut_cl (n := 1) (t := fun _ c => ot (c 0)) (by prove_up) ha (F := fun _ Y => X ∩ Y) fun _ => hd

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
  rw [wf_eq (mem_Vs_of_subset_sUnion ha hTa) hT hx, im_eq ha hTa, ← cl_const ha]
  exact ut_cl (t := fun _ c => col (c 0) (c 1)) (by prove_up) ha (F := ![fun Y => T ∩ Y, fun _ => x])
    fun i => by fin_cases i <;> [exact (by prove_def : DT fun c : Fin 1 → V => T ∩ c 0); exact .const x]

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

theorem j_empty : (uf G).j ∅ = ∅ :=
  (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) (uf G) ![∅]).2 rfl

theorem j_succ (x : V) : (uf G).j (succ x) = succ ((uf G).j x) :=
  (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) (uf G) ![succ x, x]).2 rfl

theorem j_app (f x : V) : (uf G).j (app f x) = app ((uf G).j f) ((uf G).j x) :=
  (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (uf G) ![app f x, f, x]).2 rfl

/-- The set `j[ω]` is inductive, so that it contains the natural numbers of the ultrapower. -/
theorem im_omega : im G omega = (uf G).j omega := by
  have hω : (omega : V) ∈ Vs α := ord_mem_Vs h.lim h.omega_mem
  have h1 : (uf G).j omega = omega :=
    (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf G) ![omega]).2 rfl
  refine Subset.antisymm (im_subset_j hω) fun z hz => ?_
  rw [h1] at hz
  refine mem_omega.1 hz _ ⟨by rw [← j_empty, j_mem_im hω]; exact empty_mem_omega, fun u hu => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (mem_im hω).1 hu
  rw [← j_succ, j_mem_im hω]; exact succ_mem_omega hk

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
