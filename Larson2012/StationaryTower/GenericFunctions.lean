module

public import Larson2012.Basic.StationaryTower.Generics
public import Larson2012.StationaryTower.StationarySets

/-!
# Functions of the generic extension that are read off from the generic filter

* `exists_ext_func`: if the conditions in a generic filter `G` decide, for each `x ∈ A`, one value
  `y ∈ B`, then these values are a function of `V[G]` from `A` to `B`. This is for any forcing
  notion.
* `exists_onto_of_leC_inter`: if a condition `b ∈ G` of a stationary tower consists of sets `X` with
  `κ ⊆ X` and `|X ∩ Y| ≤ κ`, for a nonempty subset `Y` of `⋃ b`, then `V[G]` has a surjection from
  `κ` onto `Y`. The surjection maps `ξ` to the value `g_X(ξ)` that is constant on an element of `G`,
  where `g_X : κ → X ∩ Y` is a surjection in `V` for each `X ∈ b`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

/-- Conditions `p` in the generic filter with `R p x y` define a function `x ↦ y` in the generic
extension, if for each `x ∈ A` there is exactly one such `y ∈ B`. -/
theorem exists_ext_func [IsZF V] {ℙ : ForcingNotion V} (G : Generic ℙ) {A B : V}
    {R : V → V → V → Prop} (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2))
    (h1 : ∀ x, x ∈ A → ∃ p y, p ∈ G ∧ y ∈ B ∧ R p x y)
    (h2 : ∀ x p q y z, x ∈ A → p ∈ G → q ∈ G → R p x y → R q x z → y = z) :
    ∃ f : G.Ext, IsFunc f (G.chkEmb A) (G.chkEmb B) ∧
      ∀ x p y, x ∈ A → p ∈ G → y ∈ B → R p x y → app f (G.chkEmb x) = G.chkEmb y := by
  have hR' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k →
      DP fun c => R (f c) (g c) (k c) := fun {n f g k} hf hg hk =>
    DP.congr (P := fun c => R ((![f, g, k] : Fin 3 → (Fin n → V) → V) 0 c)
      ((![f, g, k] : Fin 3 → (Fin n → V) → V) 1 c) ((![f, g, k] : Fin 3 → (Fin n → V) → V) 2 c))
      (hR.subst (t := ![f, g, k]) fun i => by fin_cases i; exacts [hf, hg, hk]) fun _ => .rfl
  let τ : V := sep (prod (prod A B) ℙ.P) fun z =>
    ∃ x y p, z = opair (opair x y) p ∧ R p x y
  have hd : DP fun c : Fin 1 → V => ∃ x y p, c 0 = opair (opair x y) p ∧ R p x y := by
    refine DP.ex (DP.ex (DP.ex ?_))
    exact DP.and (by prove_def) (hR' (.var _) (.var _) (.var _))
  have hτ : ∀ x y p, opair (opair x y) p ∈ τ ↔ x ∈ A ∧ y ∈ B ∧ p ∈ ℙ.P ∧ R p x y := by
    intro x y p
    rw [mem_sep hd, opair_mem_prod, opair_mem_prod]
    constructor
    · rintro ⟨⟨⟨h3, h4⟩, h5⟩, x', y', p', h6, h7⟩
      obtain ⟨h8, rfl⟩ := opair_inj.1 h6
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h8
      exact ⟨h3, h4, h5, h7⟩
    · rintro ⟨h3, h4, h5, h6⟩
      exact ⟨⟨⟨h3, h4⟩, h5⟩, x, y, p, rfl, h6⟩
  have hf : ∀ z, z ∈ G.sel τ ↔ ∃ x y p, x ∈ A ∧ y ∈ B ∧ p ∈ G ∧ R p x y ∧
      z = opair (G.chkEmb x) (G.chkEmb y) := fun z => by
    rw [G.mem_sel]
    constructor
    · rintro ⟨w, p, h3, hp, rfl⟩
      obtain ⟨x, y, p', h4, -⟩ := ((mem_sep hd).1 h3).2
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
      obtain ⟨hx, hy, -, h5⟩ := (hτ x y p).1 h3
      exact ⟨x, y, p, hx, hy, hp, h5, G.chkEmb.map_opair x y⟩
    · rintro ⟨x, y, p, hx, hy, hp, h3, rfl⟩
      exact ⟨opair x y, p, (hτ x y p).2 ⟨hx, hy, G.mem_P hp, h3⟩, hp, (G.chkEmb.map_opair x y).symm⟩
  have hfun : IsFunc (G.sel τ) (G.chkEmb A) (G.chkEmb B) := by
    refine ⟨fun z hz => ?_, fun u hu => ?_⟩
    · obtain ⟨x, y, p, hx, hy, -, -, rfl⟩ := (hf z).1 hz
      exact opair_mem_prod.2 ⟨G.chkEmb.mem_iff.2 hx, G.chkEmb.mem_iff.2 hy⟩
    · obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 hu
      obtain ⟨p, y, hp, hy, h3⟩ := h1 x hx
      refine ⟨G.chkEmb y, (hf _).2 ⟨x, y, p, hx, hy, hp, h3, rfl⟩, fun v hv => ?_⟩
      obtain ⟨x', y', q, -, -, hq, h4, h5⟩ := (hf _).1 hv
      obtain ⟨h6, rfl⟩ := opair_inj.1 h5
      obtain rfl := G.chkEmb.inj h6
      rw [h2 x p q y y' hx hp hq h3 h4]
  refine ⟨G.sel τ, hfun, fun x p y hx hp hy h3 => ?_⟩
  have h4 := (hf _).2 ⟨x, y, p, hx, hy, hp, h3, rfl⟩
  exact ((hfun.opair_mem_iff (G.chkEmb.mem_iff.2 hx)).1 h4).symm

variable [IsZFC V] {o : Option V} {α : V} {h : Suits o α} {G : Generic (towF o α h)}

/-- **Normality and genericity.** If `f(X) ∈ X` for all elements `X` of a condition `a ∈ G`, then
`f` is constant on an element of `G` that is a subset of `a` with the same union. -/
theorem gen_regressive {a f : V} (ha : a ∈ G) (hf : ∀ X, X ∈ a → app f X ∈ X) :
    ∃ z, z ∈ sUnion a ∧ OnLevel G (sUnion a) (sep a fun X => app f X = z) := by
  obtain ⟨p, hp, hpa, z, hz, h2⟩ := gen_dense ha
    (D := fun p => ∃ z, z ∈ sUnion a ∧ ∀ X, X ∈ p → app f (X ∩ sUnion a) = z) fun q hq hqa => by
      have hg : ∀ X, X ∈ q → app (lam q fun X => app f (X ∩ sUnion a)) X = app f (X ∩ sUnion a) :=
        fun X hX => app_lam hX
      have h2 := fun X hX => mem_inter.1 (hf _ (hqa.2 X hX))
      obtain ⟨z, -, h3⟩ := lemma1_4 (f := lam q fun X => app f (X ∩ sUnion a)) (mem_tow.1 hq).2.1
        fun X hX => by rw [hg X hX]; exact (h2 X hX).1
      have hm := fun X => mem_sep (V := V) (x := X) (a := q)
        (P := fun X => app (lam q fun X => app f (X ∩ sUnion a)) X = z) (by prove_def)
      have h4 := stat_sUnion h3
      have h5 : Stat (sep q fun X => app (lam q fun X => app f (X ∩ sUnion a)) X = z) := by
        rw [Stat, h4]; exact h3
      obtain ⟨X, hX⟩ := h5.ne_empty
      obtain ⟨hXq, h6⟩ := (hm X).1 hX
      refine ⟨_, mem_tow_of_subset h.lim hq (fun X hX => ((hm X).1 hX).1) h5 h4,
        .of_subset (fun X hX => ((hm X).1 hX).1) h4, z, ?_, fun Y hY => ?_⟩
      · rw [← h6, hg X hXq]; exact (h2 X hXq).2
      · obtain ⟨h7, h8⟩ := (hm Y).1 hY
        rw [← h8, hg Y h7]
  exact ⟨z, hz, gen_sep ha hp hpa h2⟩

/-- A condition `b ∈ G` whose elements `X` satisfy `κ ⊆ X` and `|X ∩ Y| ≤ κ`, for a nonempty subset
`Y` of `⋃ b`, adds a surjection from `κ` onto `Y`. For a surjection `g_X : κ → X ∩ Y` in `V`, the
value of the generic surjection at `ξ` is the `y` with `g_X(ξ) = y` for all elements `X` of some
condition in `G`. It exists by normality (Lemma 1.4) and genericity. -/
theorem exists_onto_of_leC_inter {b Y κ : V} (hb : b ∈ G) (hY : Y ⊆ sUnion b) (h0 : Y ≠ ∅)
    (h1 : ∀ X, X ∈ b → κ ⊆ X ∧ X ∩ Y ≼ᶜ κ) :
    ∃ f : G.Ext, IsFunc f (G.chkEmb κ) (G.chkEmb Y) ∧
      ∀ y, y ∈ Y → ∃ ξ, ξ ∈ κ ∧ app f (G.chkEmb ξ) = G.chkEmb y := by
  -- almost all elements of `b` meet `Y`
  obtain ⟨y₀, hy₀⟩ := nonempty_iff.1 h0
  obtain ⟨hc, hcU⟩ := gen_fine hb (hY y₀ hy₀)
  have hcm : ∀ X, X ∈ sep b (fun X => y₀ ∈ X) ↔ X ∈ b ∧ y₀ ∈ X := fun X => mem_sep (by prove_def)
  generalize sep b (fun X => y₀ ∈ X) = c at hc hcU hcm
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun X g => (∀ t, t ∈ κ → app g t ∈ X ∩ Y) ∧
    ∀ s, s ∈ X ∩ Y → ∃ t, t ∈ κ ∧ app g t = s) c fun X hX =>
      exists_onto_of_leC (nonempty_iff.2 ⟨y₀, mem_inter.2 ⟨((hcm X).1 hX).2, hy₀⟩⟩)
        (Subset.refl _) (h1 X ((hcm X).1 hX).1).2
  have hm : ∀ ξ y X, X ∈ sep c (fun X => app (app F X) ξ = y) ↔ X ∈ c ∧ app (app F X) ξ = y :=
    fun ξ y X => mem_sep (by prove_def)
  have hκ : ∀ X, X ∈ c → κ ⊆ X := fun X hX => (h1 X ((hcm X).1 hX).1).1
  have h3 : ∀ ξ, ξ ∈ κ → ∃ p y, p ∈ G ∧ y ∈ Y ∧
      p = sep c (fun X => app (app F X) ξ = y) ∧ sUnion p = sUnion c := fun ξ hξ => by
    have hg : ∀ X, X ∈ c → app (lam c fun X => app (app F X) ξ) X = app (app F X) ξ :=
      fun X hX => app_lam hX
    obtain ⟨y, -, h4, h6⟩ := gen_regressive (f := lam c fun X => app (app F X) ξ) hc
      fun X hX => by rw [hg X hX]; exact (mem_inter.1 ((hF X hX).1 ξ hξ)).1
    have h5 : sep c (fun X => app (lam c fun X => app (app F X) ξ) X = y) =
        sep c fun X => app (app F X) ξ = y := ext fun X => by
      rw [hm, mem_sep (by prove_def)]
      exact and_congr_right fun hX => by rw [hg X hX]
    rw [h5] at h4 h6
    obtain ⟨X, hX⟩ := gen_ne_empty h4
    obtain ⟨hXc, rfl⟩ := (hm ξ y X).1 hX
    exact ⟨_, _, h4, (mem_inter.1 ((hF X hXc).1 ξ hξ)).2, rfl, h6⟩
  have h4 : ∀ ξ p q y z, ξ ∈ κ → p ∈ G → q ∈ G →
      (p = sep c (fun X => app (app F X) ξ = y) ∧ sUnion p = sUnion c) →
      (q = sep c (fun X => app (app F X) ξ = z) ∧ sUnion q = sUnion c) → y = z :=
    fun ξ p q y z _ hp hq hy hz => by
      obtain ⟨r, hr, hrp, hrq⟩ := gen_dir hp hq
      obtain ⟨X, hX⟩ := gen_ne_empty hr
      have h5 := hrp.2 X hX
      have h6 := hrq.2 X hX
      rw [hy.2, hy.1, hm] at h5
      rw [hz.2, hz.1, hm] at h6
      exact h5.2.symm.trans h6.2
  obtain ⟨f, hf, h5⟩ := exists_ext_func G (A := κ) (B := Y)
    (R := fun p ξ y => p = sep c (fun X => app (app F X) ξ = y) ∧ sUnion p = sUnion c)
    (by prove_def) h3 h4
  refine ⟨f, hf, fun y hy => ?_⟩
  -- the function `X ↦ ξ` with `g_X(ξ) = y` has its values in `κ ⊆ X`
  obtain ⟨hd, hdU⟩ := gen_fine hc (hcU ▸ hY y hy)
  have hdm : ∀ X, X ∈ sep c (fun X => y ∈ X) ↔ X ∈ c ∧ y ∈ X := fun X => mem_sep (by prove_def)
  generalize sep c (fun X => y ∈ X) = d at hd hdU hdm
  obtain ⟨e, -, he⟩ := exists_fn (R := fun X ξ => ξ ∈ κ ∧ app (app F X) ξ = y) d fun X hX =>
    (hF X ((hdm X).1 hX).1).2 y (mem_inter.2 ⟨((hdm X).1 hX).2, hy⟩)
  obtain ⟨ξ, -, h6, h7⟩ := gen_regressive hd fun X hX => hκ X ((hdm X).1 hX).1 _ (he X hX).1
  have hem := fun X => mem_sep (V := V) (x := X) (a := d) (P := fun X => app e X = ξ) (by prove_def)
  obtain ⟨X, hX⟩ := gen_ne_empty h6
  have hξ : ξ ∈ κ := ((hem X).1 hX).2 ▸ (he X ((hem X).1 hX).1).1
  have hcs := gen_subset hc
  obtain ⟨h8, h9⟩ := gen_mono h6 (b := sep c fun X => app (app F X) ξ = y) (fun X hX => by
    obtain ⟨hX1, hX2⟩ := (hem X).1 hX
    exact (hm ξ y X).2 ⟨((hdm X).1 hX1).1, hX2 ▸ (he X hX1).2⟩) fun X hX => by
      rw [h7, hdU]; exact hcs X ((hm ξ y X).1 hX).1
  exact ⟨ξ, hξ, h5 ξ _ y hξ h8 hy ⟨rfl, by rw [h9, h7, hdU]⟩⟩

end Larson2012
