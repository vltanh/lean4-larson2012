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
    cl G f = (uf G).cls ⟨f, a, ha, hf⟩ := dite_eq_left (c := ∃ a, a ∈ (uf G).J ∧ IsFn f a) ⟨a, ha, hf⟩

theorem cl_lam {a : V} (ha : a ∈ G) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    cl G (lam a F) = (uf G).cls ((uf G).fnOf a ha F hF) := cl_eq_cls ha (isFn_lam a hF)

/-- Every element of the ultrapower is represented by a function with domain in `G`. -/
theorem exists_eq_cl (u : (uf G).Ult) : ∃ a f, a ∈ G ∧ IsFn f a ∧ u = cl G f := by
  obtain ⟨⟨f, a, ha, hf⟩, rfl⟩ := (uf G).cls_surjective u
  exact ⟨a, f, ha, hf, (cl_eq_cls ha hf).symm⟩

/-- If the traces on `⋃ a` of the elements of a condition `c ∈ G` lie in `a` and have the property
`D`, then the subset of `a` defined by `D` belongs to `G`, and its union is `⋃ a`. -/
theorem sep_mem_of_ae {a c : V} (ha : a ∈ tow o α) (hc : c ∈ G) (hca : Pr c a) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0)) (h1 : ∀ Y, Y ∈ c → D (Y ∩ sUnion a)) :
    sep a D ∈ G ∧ sUnion (sep a D) = sUnion a := by
  have h2 : ∀ Y, Y ∈ c → Y ∩ sUnion a ∈ sep a D := fun Y hY =>
    (mem_sep hD).2 ⟨hca.2 Y hY, h1 Y hY⟩
  have h3 := lemma1_3_1 (mem_tow.1 ha).2.1.1 hca.1 (mem_tow.1 (mem_tow_of_mem hc)).2.1
  have h4 : IsStatIn (power (sUnion a)) (sUnion a) (sep a D) := by
    refine ⟨h3.1, fun A hA => mem_power.2 (subset_sUnion ((mem_sep hD).1 hA).1), fun d hd => ?_⟩
    obtain ⟨A, hA, hAd⟩ := h3.2.2 d hd
    obtain ⟨Y, hY, rfl⟩ := (mem_repl (by prove_def)).1 hA
    exact ⟨_, h2 Y hY, hAd⟩
  have h5 := stat_sUnion h4
  refine ⟨G.up hc (le_towF.2 ⟨mem_tow_of_mem hc, mem_tow_of_subset h.lim ha
    (fun A hA => ((mem_sep hD).1 hA).1) (by rw [Stat, h5]; exact h4) h5,
    by rw [h5]; exact hca.1, ?_⟩), h5⟩
  rw [h5]; exact h2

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
`G` and has the union `⋃ a`. Without the condition on the union this is false: the set of the
`Y ⊆ {0, 1}` with `Y ⊆ {0}` belongs to every generic filter on the full tower. -/
theorem up_cl_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P) {a : V}
    (ha : a ∈ G) {F : Fin n → V → V} (hF : ∀ i, DT fun c : Fin 1 → V => F i (c 0)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (lam a (F i))) ↔ sep a (fun Y => P ⟨V⟩ fun i => F i Y) ∈ G ∧
      sUnion (sep a fun Y => P ⟨V⟩ fun i => F i Y) = sUnion a := by
  have hD : DP fun c : Fin 1 → V => P ⟨V⟩ fun i => F i (c 0) := (hP.dp ⟨V⟩).subst hF
  rw [up_cl_iff_exists hP ha hF]
  refine ⟨fun ⟨c, hc, h1, h2⟩ => sep_mem_of_ae (mem_tow_of_mem ha) hc h1 hD h2,
    fun ⟨h1, h2⟩ => ⟨_, h1, .of_subset (fun Y hY => ((mem_sep hD).1 hY).1) h2, fun Y hY => ?_⟩⟩
  obtain ⟨h3, h4⟩ := (mem_sep hD).1 hY
  rwa [inter_eq_left_of (subset_sUnion h3)]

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

/-! ### The conditions in the generic filter -/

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

end Larson2012
