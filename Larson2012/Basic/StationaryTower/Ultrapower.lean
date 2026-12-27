module

public import Larson2012.Basic.StationaryTower.Generics

/-!
# The generic ultrapower of a stationary tower

* `onLevel_sep_iff`, `OnLevel.mono`, `OnLevel.inter`, `OnLevel.split`, `onLevel_not_iff`: the
  sets of `G` at the level `X` are an ultrafilter. `onLevel_power`, `onLevel_subs`: they contain
  `P(X)`, or `[X]^κ`.
* `up_lam_iff`, `up_lam_iff_exists`, `up_lam_of`, `ut_lam`: Łoś's theorem for functions
  `Y ↦ F Y` on a condition.
* `exists_const_of_regressive`: the normality of `G`.
* `im_eq`: `im G X` is represented by `Y ↦ X ∩ Y` on every condition `a ∈ G` with `X ⊆ ⋃ a`.
  `mem_im`: its elements are the `j(x)` for `x ∈ X`, so that it is `j[X]`.
* `mem_gen_iff_im_mem_j`: a condition `a` belongs to `G` if and only if `j[⋃ a] ∈ j(a)`.
* `im_eq_j_iff`, `im_omega`, `im_eq_j_of_leC`: sets `X` with `j[X] = j(X)`.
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
    OnLevel G X (subs o X) :=
  have h1 := gen_subs_of_fits hG hX hF
  ⟨h1, gen_sUnion_subs h1⟩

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
      obtain ⟨z, -, hz⟩ := Stat.fodor (f := f) (mem_tow.1 hq1).2.1 fun Y hY => by
        rw [hf hY]; exact (mem_inter.1 (h1 _ (hqc.2 Y hY))).1
      have h4 := hz.sUnion_eq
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

/-- The element `im G X`, which is `j[X]`, is represented by `Y ↦ X ∩ Y` on every condition `a ∈ G`
with `X ⊆ ⋃ a`. -/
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

/-- For `a ∈ G` with `X ⊆ ⋃ a`, the function `Y ↦ X ∩ Y` on `a`
represents `j[X]`: a function with values in `X ∩ Y` is constant on a condition in `G` by normality,
and every element of `X` is in almost all `Y`. -/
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

/-- A condition `a` belongs to `G` if and only if `j[⋃ a] ∈ j(a)`. The function `Y ↦ ⋃ a ∩ Y` on
some `b ∈ G` with `⋃ a ⊆ ⋃ b` represents `j[⋃ a]`. -/
theorem mem_gen_iff_im_mem_j (G : Generic (towF o α h)) {a : V} (ha : a ∈ tow o α) :
    a ∈ G ↔ im G (sUnion a) ∈ (uf G).j a := by
  have hU := sUnion_mem_Vs h.lim (mem_tow.1 ha).1
  -- `j[⋃ a] ∈ j(a)` says that the traces on `⋃ a` are almost everywhere in `a`
  have key : ∀ b, b ∈ G → sUnion a ⊆ sUnion b → (im G (sUnion a) ∈ (uf G).j a ↔
      ∃ c, c ∈ G ∧ Pr c b ∧ ∀ Y, Y ∈ c → sUnion a ∩ (Y ∩ sUnion b) ∈ a) := fun b hb hab => by
    have hd : DT fun c : Fin 1 → V => sUnion a ∩ c 0 := by prove_def
    rw [im_eq hb hab, ← cl_const hb a]
    exact up_lam_iff_exists (P := fun _ c => c 0 ∈ c 1) (by prove_up) hb
      (F := ![fun Y => sUnion a ∩ Y, fun _ => a]) fun i => by
        fin_cases i <;> [exact hd; exact .const a]
  constructor
  · intro haG
    refine (key a haG (Subset.refl _)).2 ⟨a, haG, .refl a, fun Y hY => ?_⟩
    have h1 := subset_sUnion hY
    rwa [inter_eq_left_of h1, show sUnion a ∩ Y = Y from ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun hz => ⟨h1 z hz, hz⟩⟩]
  · intro h1
    obtain ⟨b, hb, hab⟩ := gen_exists_subset G hU
    obtain ⟨c, hc, hcb, h2⟩ := (key b hb hab).1 h1
    refine gen_up hc ha ⟨Subset.trans hab hcb.1, fun Y hY => ?_⟩
    have h3 := h2 Y hY
    rwa [show sUnion a ∩ (Y ∩ sUnion b) = Y ∩ sUnion a from ext fun z => by
      simp only [mem_inter]; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hab z h.2⟩⟩] at h3

/-! ### Sets with `j[X] = j(X)` -/

theorem im_eq_j_iff {X : V} (hX : X ∈ Vs α) :
    im G X = (uf G).j X ↔ ∀ z, z ∈ (uf G).j X → ∃ x, x ∈ X ∧ z = (uf G).j x :=
  ⟨fun h1 _ hz => (mem_im hX).1 (h1 ▸ hz), fun h1 =>
    Subset.antisymm (im_subset_j hX) fun z hz => (mem_im hX).2 (h1 z hz)⟩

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

end Larson2012
