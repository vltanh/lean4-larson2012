module

public import Larson2012.External.Presat.Measurable
public import Larson2012.StationaryTower.WellfoundedPart
public import Larson2012.Wellfoundedness.CapturingChains
public import SetModel.StationaryTower.OmegaClosed

/-!
# Sequences in the generic ultrapower from conditions that capture

This module contains the part of the proof of Lemma 3.8 after the stationary set `c`.

* `CapturesAll o κ γ D a`: some condition `q ≤ a` has only elements `Z` that capture an element of
  `D_ξ` for each `ξ ∈ Z ∩ γ`.
* `closedUnderSeq_of_capturesAll`: if this holds for densely many `a` and all families of dense open
  sets `D_ξ` (`ξ < γ`), then the generic ultrapower is closed under sequences of length `γ`.
* `closedUnderSeq_of_semiProper`: Lemma 3.8 for both kinds of towers.
* `capturesAll_of_isWoodin`, `closedUnderSeq_of_isWoodin`: the same for the towers of a Woodin
  cardinal, by Theorem 3.10.
* `exists_sizeLt_compatSet`: Exercise 3.12 for both kinds of towers. A condition `q` as above bounds
  the elements of an antichain with which it is compatible (`compatible_mem_of_capturesAll`).
* `exists_small_range`: by Exercise 3.12, the values of a sequence in `V[G]` of elements of `V`
  belong to a small set in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {κ γ : V}

/-- Some condition `q ≤ a` with `⋃ q = V_l`, where `γ < l < κ`, has elements `Z` that capture an
element of `D_ξ` for each `ξ ∈ Z ∩ γ`. -/
def CapturesAll (o : Option V) (κ γ D a : V) : Prop :=
  ∃ l q, l ∈ κ ∧ IsLim l ∧ γ ∈ l ∧ q ∈ tow o κ ∧ Pr q a ∧ sUnion q = Vs l ∧
    ∀ Z, Z ∈ q → ∀ ξ, ξ ∈ Z → ξ ∈ γ → ∃ b, b ∈ app D ξ ∧ b ∈ Z ∧ Z ∩ sUnion b ∈ b

variable {h : Suits o κ} {G : Generic (towF o κ h)}

/-- A condition in `G` whose elements `Z` choose elements `b_ξ(Z)` of the sets `D_ξ` that they
capture (`ξ ∈ Z ∩ γ`): by normality, `b_ξ` is constant on a condition in `G`, and its value belongs
to `G`. -/
theorem exists_constant_choice {l q D B ξ : V} (hq : q ∈ G) (hl : IsLim l)
    (hγl : γ ∈ l) (hql : sUnion q = Vs l) (hD : ∀ ξ, ξ ∈ γ → app D ξ ⊆ tow o κ) (hξ : ξ ∈ γ)
    (hB : ∀ Z, Z ∈ q → ∀ ξ, ξ ∈ Z → ξ ∈ γ → app B (opair ξ Z) ∈ app D ξ ∧
      app B (opair ξ Z) ∈ Z ∧ Z ∩ sUnion (app B (opair ξ Z)) ∈ app B (opair ξ Z)) :
    ∃ r b, r ∈ G ∧ b ∈ G ∧ Pr r q ∧ Pr r b ∧ b ∈ app D ξ ∧ sUnion b ⊆ sUnion q ∧
      ∀ Z, Z ∈ r → ξ ∈ Z ∧ app B (opair ξ (Z ∩ sUnion q)) = b := by
  have hξq : ξ ∈ sUnion q := by
    rw [hql]; exact isTrans_Vs hl.1 _ (ord_mem_Vs hl hγl) _ hξ
  obtain ⟨h1, h2⟩ := gen_fine hq hξq
  obtain ⟨r, hr, hrc, b, hb⟩ := exists_const_of_regressive h1 (g := fun Z => app B (opair ξ Z))
    (by prove_def) fun Z hZ => (hB Z ((mem_sep).1 hZ).1 ξ ((mem_sep).1 hZ).2 hξ).2.1
  rw [h2] at hb
  have hrq : Pr r q := hrc.trans (.of_subset (fun Z hZ => ((mem_sep).1 hZ).1) h2)
  have hrξ : ∀ Z, Z ∈ r → ξ ∈ Z ∧ app B (opair ξ (Z ∩ sUnion q)) = b := fun Z hZ => by
    have h3 := ((mem_sep).1 (hrc.2 Z hZ)).2
    exact ⟨(mem_inter.1 h3).1, hb Z hZ⟩
  have hcap : ∀ Z, Z ∈ r → b ∈ app D ξ ∧ b ∈ Z ∩ sUnion q ∧ (Z ∩ sUnion q) ∩ sUnion b ∈ b :=
    fun Z hZ => by
      have h3 := hB _ (hrq.2 Z hZ) ξ (mem_inter.2 ⟨(hrξ Z hZ).1, hξq⟩) hξ
      rwa [(hrξ Z hZ).2] at h3
  obtain ⟨Z₀, hZ₀⟩ := gen_ne_empty hr
  obtain ⟨hbD, hbq, -⟩ := hcap Z₀ hZ₀
  have hbq' : sUnion b ⊆ sUnion q := by
    rw [hql]
    exact isTrans_Vs hl.1 _ (sUnion_mem_Vs hl (hql ▸ (mem_inter.1 hbq).2))
  have hrb : Pr r b := ⟨Subset.trans hbq' hrq.1, fun Z hZ => by
    have h3 := (hcap Z hZ).2.2
    rwa [inter_inter_of hbq'] at h3⟩
  exact ⟨r, b, hr, gen_up hr (hD ξ hξ b hbD) hrb, hrq, hrb, hbD, hbq', hrξ⟩

/-- The element of a set `S` of ordinals whose predecessors in `S` have the order type `ζ`. -/
noncomputable def otInv (S ζ : V) : V := sUnion (sep S fun ξ => ot (S ∩ ξ) = ζ)

@[defn] protected theorem DT.otInv {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => otInv (f c) (g c) := by unfold Larson2012.otInv; prove_def

theorem otInv_ot {S ξ : V} (hS : ∀ a, a ∈ S → IsOrd a) (hξ : ξ ∈ S) : otInv S (ot (S ∩ ξ)) = ξ := by
  have h1 : (sep S fun η => ot (S ∩ η) = ot (S ∩ ξ)) = upair ξ ξ := ext fun η => by
    rw [mem_sep (by prove_def), mem_upair, or_self]
    refine ⟨fun ⟨h2, h3⟩ => ?_, ?_⟩
    swap
    · rintro rfl; exact ⟨hξ, rfl⟩
    rw [← col_eq_ot (hS _ h2), ← col_eq_ot (hS _ hξ)] at h3
    exact col_inj_ot hS h2 hξ h3
  rw [otInv, h1]
  exact ext fun z => by simp [mem_sUnion]

/-- Densely many conditions below `a₀` capture elements of `D_ξ` (`ξ < γ`), for all families of
dense open sets `D_ξ`. -/
def CapturesOpen (o : Option V) (κ γ a₀ : V) : Prop := ∀ D, (∀ ξ, ξ ∈ γ → app D ξ ⊆ tow o κ ∧
  (∀ a, a ∈ tow o κ → ∃ b, b ∈ app D ξ ∧ Pr b a) ∧
    ∀ b, b ∈ app D ξ → ∀ c, c ∈ tow o κ → Pr c b → c ∈ app D ξ) →
      ∀ a, a ∈ tow o κ → Pr a a₀ → CapturesAll o κ γ D a

/-- **The decided values of a sequence.** Let `s ∈ V[G]` be a sequence of length `γ` of elements
`r(ξ)` of `V`, and let `R` be a relation such that `R(b, r(ξ))` for some `b ∈ G`. If densely many
conditions capture elements of dense open sets, then some `q ∈ G` captures conditions `b_ξ ∈ G` that
decide the value `E(ξ, b_ξ) = r(ξ)`: the set `D_ξ` consists of the conditions `b` that decide a
value `f` with `R(b, f)`, and of those without such extensions. -/
theorem exists_decided_values {a₀ : V} (ha₀ : a₀ ∈ G) (hcap : CapturesOpen o κ γ a₀)
    {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hRm : ∀ b c f, R b f → Pr c b → R c f) {s : G.Ext} {r : V → V}
    (hr : ∀ ξ, ξ ∈ γ → app s (G.chkEmb ξ) = G.chkEmb (r ξ))
    (hRr : ∀ ξ, ξ ∈ γ → ∃ b, b ∈ G ∧ R b (r ξ)) :
    ∃ q B E, q ∈ G ∧ γ ⊆ sUnion q ∧ ∀ ξ, ξ ∈ γ → ∃ p b, p ∈ G ∧ b ∈ G ∧ Pr p q ∧ Pr p b ∧
      sUnion b ⊆ sUnion q ∧ (∀ Z, Z ∈ p → ξ ∈ Z ∧ app B (opair ξ (Z ∩ sUnion q)) = b) ∧
        app E (opair ξ b) = r ξ ∧ R b (r ξ) := by
  obtain ⟨Q, hQ', hG, hQm⟩ := G.exists_decides s
  have hQ : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hQ' hf hg hh
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  let W : V → V → Prop := fun ξ b => ∃ f, Q b ξ f ∧ R b f
  have hW : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => W (f c) (g c) :=
    fun hf hg => by prove_def
  have hWm : ∀ {ξ b c}, W ξ b → b ∈ tow o κ → c ∈ tow o κ → Pr c b → W ξ c := by
    rintro ξ b c ⟨f, h1, h2⟩ hb hc hcb
    exact ⟨f, hQm _ _ _ _ h1 (le_towF.2 ⟨hc, hb, hcb⟩), hRm _ _ _ h2 hcb⟩
  let D : V := lam γ fun ξ => sep (tow o κ) fun b => W ξ b ∨ ¬ ∃ d, d ∈ tow o κ ∧ Pr d b ∧ W ξ d
  have hD : ∀ {ξ}, ξ ∈ γ → ∀ b, b ∈ app D ξ ↔
      b ∈ tow o κ ∧ (W ξ b ∨ ¬ ∃ d, d ∈ tow o κ ∧ Pr d b ∧ W ξ d) := fun {ξ} hξ b => by
    rw [show app D ξ = _ from app_lam hξ, mem_sep]
  have hD1 : ∀ ξ, ξ ∈ γ → app D ξ ⊆ tow o κ ∧ (∀ a, a ∈ tow o κ → ∃ b, b ∈ app D ξ ∧ Pr b a) ∧
      ∀ b, b ∈ app D ξ → ∀ c, c ∈ tow o κ → Pr c b → c ∈ app D ξ := fun ξ hξ => by
    refine ⟨fun b hb => ((hD hξ b).1 hb).1, fun a ha => ?_, fun b hb c hc hcb => ?_⟩
    · by_cases h : ∃ d, d ∈ tow o κ ∧ Pr d a ∧ W ξ d
      · obtain ⟨d, h1, h2, h3⟩ := h
        exact ⟨d, (hD hξ d).2 ⟨h1, .inl h3⟩, h2⟩
      · exact ⟨a, (hD hξ a).2 ⟨ha, .inr h⟩, .refl a⟩
    · obtain ⟨h1, h2⟩ := (hD hξ b).1 hb
      exact (hD hξ c).2 ⟨hc, h2.imp (fun h2 => hWm h2 h1 hc hcb) fun h2 ⟨d, h3, h4, h5⟩ =>
        h2 ⟨d, h3, h4.trans hcb, h5⟩⟩
  obtain ⟨q, hq, hqa, l, hl, hγl, hql, hqc⟩ := gen_dense ha₀ (D := fun q => ∃ l,
      IsLim l ∧ γ ∈ l ∧ sUnion q = Vs l ∧ ∀ Z, Z ∈ q → ∀ ξ, ξ ∈ Z → ξ ∈ γ →
        ∃ b, b ∈ app D ξ ∧ b ∈ Z ∧ Z ∩ sUnion b ∈ b) (fun a ha haa => by
    obtain ⟨l, q, -, h1, h2, h3, h4, h5, h6⟩ := hcap D hD1 a ha haa
    exact ⟨q, h3, h4, l, h1, h2, h5, h6⟩) (by prove_def)
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun z b => pfst z ∈ psnd z → b ∈ app D (pfst z) ∧
      b ∈ psnd z ∧ psnd z ∩ sUnion b ∈ b) (prod γ q) fun z hz => by
    obtain ⟨ξ, Z, hξ, hZ, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases h : ξ ∈ Z
    · obtain ⟨b, h1⟩ := hqc Z hZ ξ h hξ; exact ⟨b, fun _ => h1⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  have hB' : ∀ Z, Z ∈ q → ∀ ξ, ξ ∈ Z → ξ ∈ γ → app B (opair ξ Z) ∈ app D ξ ∧
      app B (opair ξ Z) ∈ Z ∧ Z ∩ sUnion (app B (opair ξ Z)) ∈ app B (opair ξ Z) :=
    fun Z hZ ξ hξZ hξ => by simpa [hξZ] using hB _ (opair_mem_prod.2 ⟨hξ, hZ⟩)
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun z f => W (pfst z) (psnd z) →
      Q (psnd z) (pfst z) f ∧ R (psnd z) f) (prod γ (tow o κ)) fun z hz => by
    by_cases h : W (pfst z) (psnd z)
    · obtain ⟨f, hf⟩ := h; exact ⟨f, fun _ => hf⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  refine ⟨q, B, E, hq, hql ▸ isTrans_Vs hl.1 _ (ord_mem_Vs hl hγl), fun ξ hξ => ?_⟩
  obtain ⟨p, b, hp, hbG, hpq, hpb, hbD, hbq, hpc⟩ :=
    exists_constant_choice hq hl hγl hql (fun ξ hξ b hb => ((hD hξ b).1 hb).1) hξ hB'
  have hWb : W ξ b := by
    refine ((hD hξ b).1 hbD).2.resolve_right fun h1 => ?_
    obtain ⟨p', hp', h2⟩ := (hG ξ (r ξ)).2 (hr ξ hξ)
    obtain ⟨a, ha, h3⟩ := hRr ξ hξ
    obtain ⟨d, hd, h4, h5⟩ := gen_dir hbG hp'
    obtain ⟨d', hd', h6, h7⟩ := gen_dir hd ha
    exact h1 ⟨d', gen_mem_tow hd', h6.trans h4, r ξ, hQm _ _ _ _ h2
      (le_towF.2 ⟨gen_mem_tow hd', gen_mem_tow hp', h6.trans h5⟩), hRm _ _ _ h3 h7⟩
  obtain ⟨h1, h2⟩ : Q b ξ (app E (opair ξ b)) ∧ R b (app E (opair ξ b)) := by
    simpa using hE _ (opair_mem_prod.2 ⟨hξ, gen_mem_tow hbG⟩) (by simpa using hWb)
  have h4 : app E (opair ξ b) = r ξ :=
    G.chkEmb.inj (((hG ξ _).1 ⟨b, hbG, h1⟩).symm.trans (hr ξ hξ))
  exact ⟨p, b, hp, hbG, hpq, hpb, hbq, hpc, h4, h4 ▸ h2⟩

/-- **Lemma 3.8, from the stationary sets.** The generic ultrapower is closed under sequences of
length `γ`, if below some `a₀ ∈ G` densely many conditions capture elements of dense open sets `D_ξ`
(`ξ < γ`). If `Z ∈ q` captures a condition `b_ξ(Z)` that decides the function `f_ξ ∈ V`, for
`ξ ∈ Z ∩ γ`, then the sequence of the `[f_ξ]_G` is represented by the function that maps `Z ∈ q` to
the sequence of the `f_ξ(Z ∩ ⋃ dom f_ξ)`, for the functions `f_ξ` decided by `b_ξ(Z)`, indexed by
the order type of `Z ∩ γ`. -/
theorem closedUnderSeq_of_capturesAll (hγ : IsOrd γ) {a₀ : V} (ha₀ : a₀ ∈ G)
    (hcap : CapturesOpen o κ γ a₀) : ClosedUnderSeq G γ := by
  intro s r hs hr hrG
  obtain ⟨q, B, E, hq, hγq, hv⟩ := exists_decided_values ha₀ hcap
    (R := fun b f => ∃ a, IsFn f a ∧ Pr b a) (by prove_def)
    (fun _ _ _ ⟨a, h1, h2⟩ h3 => ⟨a, h1, h3.trans h2⟩) hr fun ξ hξ =>
      let ⟨a, ha, h1⟩ := hrG ξ hξ
      ⟨a, ha, a, h1, .refl a⟩
  let φ : V → V → V := fun ξ Z => app E (opair ξ (app B (opair ξ Z)))
  let F : V → V := fun Z => lam (ot (Z ∩ γ)) fun ζ =>
    app (φ (otInv (Z ∩ γ) ζ) Z) (Z ∩ sUnion (dom (φ (otInv (Z ∩ γ) ζ) Z)))
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  refine ⟨cl G (lam q F), ?_, fun ξ hξ => ?_⟩
  · rw [wf_ord_eq_cl hq hγ hγq]
    exact up_lam_of (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) hq
      (F := ![F, fun Y => ot (Y ∩ γ)]) (Fin.forall_fin_two.2 ⟨hF,
        show DT fun c : Fin 1 → V => ot (c 0 ∩ γ) by prove_def⟩)
      fun Z hZ => isFn_lam _
  -- the value at `ξ`
  obtain ⟨p, b, hp, hbG, hpq, hpb, hbq, hpc, h4, a, h2, h3⟩ := hv ξ hξ
  have ha : a ∈ G := by
    obtain ⟨a', ha', h5⟩ := hrG ξ hξ
    rwa [h2.dom_eq.symm.trans h5.dom_eq]
  have hξO := hγ.mem hξ
  have hpγ : γ ⊆ sUnion p := Subset.trans hγq hpq.1
  rw [wf_ord_eq_cl hp hξO (Subset.trans (hγ.1 ξ hξ) hpγ), ← cl_lift hq (isFn_lam q hF) hp hpq,
    ← cl_lift ha h2 hp (hpb.trans h3)]
  have hF' : DT fun c : Fin 1 → V => app (lam q F) (c 0 ∩ sUnion q) := by prove_def
  have h5 := ut_lam (t := fun _ c => app (c 0) (c 1)) (by prove_up) hp
    (F := ![fun Z => app (lam q F) (Z ∩ sUnion q), fun Z => ot (Z ∩ ξ)])
    (Fin.forall_fin_two.2 ⟨hF', show DT fun c : Fin 1 → V => ot (c 0 ∩ ξ) by prove_def⟩)
  refine h5.trans (congrArg _ (lam_congr (fun Z hZ => ?_)
    (show DT fun c : Fin 1 → V => app (app (lam q F) (c 0 ∩ sUnion q)) (ot (c 0 ∩ ξ)) by
      prove_def)))
  obtain ⟨h6, h7⟩ := hpc Z hZ
  let Y := Z ∩ sUnion q
  have h8 : Y ∩ γ = Z ∩ γ := inter_inter_of hγq
  have h9 : ξ ∈ Y ∩ γ := h8 ▸ mem_inter.2 ⟨h6, hξ⟩
  have h10 : ∀ x, x ∈ Y ∩ γ → IsOrd x := fun x hx => hγ.mem (mem_inter.1 hx).2
  have h11 : Z ∩ ξ = (Y ∩ γ) ∩ ξ := by rw [h8]; exact (inter_inter_of (hγ.1 ξ hξ)).symm
  have h12 : φ ξ Y = r ξ := by rw [← h4, ← h7]
  change app (app (lam q F) Y) (ot (Z ∩ ξ)) = app (r ξ) (Z ∩ sUnion a)
  rw [app_lam (hpq.2 Z hZ) hF, h11]
  refine (app_lam (ot_inter_mem h10 h9) (by prove_def)).trans ?_
  rw [otInv_ot h10 h9, h12, h2.dom_eq, inter_inter_of (Subset.trans h3.1 hbq)]

theorem rk_sUnion_subset (x : V) : rk (sUnion x) ⊆ rk x := rk_subset (isOrd_rk x) fun _ hy => by
  obtain ⟨z, hz, hy⟩ := mem_sUnion.1 hy
  exact (isOrd_rk x).trans (rk_mem hy) (rk_mem hz)

theorem closedUnderSeq_empty (G : Generic (towF o κ h)) : ClosedUnderSeq G ∅ := by
  intro _ _ _ _ _
  refine ⟨∅, ?_, fun ξ hξ => (notMem_empty ξ hξ).elim⟩
  rw [wf_empty]
  have h1 := isFn_lam (V := (uf G).Ult) ∅ (F := fun x => x)
  rwa [show lam (∅ : (uf G).Ult) (fun x => x) = ∅ from eq_empty_iff.2 fun z hz => by
    obtain ⟨x, hx, -⟩ := (mem_lam (by prove_def)).1 hz
    exact notMem_empty x hx] at h1

/-- The conditions on the parameters of a tower at a `ℶ`-fixed point. -/
theorem IsBethFixed.suits {l : V} (hl : IsBethFixed l)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l) : Suits o l :=
  ⟨hl.isLim, hl.2.1, fun χ h => ⟨(ho χ h).1, (ho χ h).2.1, fun h1 => hl.1.2 χ (ho χ h).2.2
    ((leC_of_subset fun _ hz => ord_mem_Vs hl.isLim hz).trans h1)⟩⟩

/-- Semi-proper sets are not empty, by Exercise 3.3. -/
theorem IsSemiProperFor.exists_mem {l E : V} (hs : IsSemiProperFor o l E) (hl : IsBethFixed l)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l) (hE : E ⊆ tow o l) : ∃ b, b ∈ E := by
  have h1 := hl.suits ho
  cases o with
  | none =>
    obtain ⟨X, hX, -, hF⟩ := h1.exists_fits (ord_mem_Vs hl.isLim (empty_mem_lim hl.isLim))
    obtain ⟨b, hb, -⟩ := (exercise3_3 hl hE hs).2 _ (h1.subs_mem hF hX)
    exact ⟨b, hb⟩
  | some χ =>
    obtain ⟨h2, h3, h4⟩ := ho χ rfl
    obtain ⟨b, hb, -⟩ := (exercise3_3_size h1 hE hs).2 (pkEq χ χ)
      (h1.subs_mem (X := χ) ⟨nonempty_iff.2 ⟨_, h3 _ empty_mem_omega⟩, fun χ' h =>
        Option.some.inj h ▸ .refl _⟩ (ord_mem_Vs hl.isLim h4)) fun χ' h =>
          Option.some.inj h ▸ .refl _
    exact ⟨b, hb⟩

/-- The condition `c` in the proof of Lemma 3.8, for semi-proper sets `D_ζ ∩ V_l` (`ζ < γ`). -/
theorem capturesAll_of_isSemiProperFor (h : Suits o κ) {l a D : V} (hlκ : l ∈ κ)
    (hl : IsBethFixed l) (hγ : γ ∈ l)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l ∧ γ ≼ᶜ χ ∧ Pr a (pkEq χ χ))
    (ha : a ∈ tow o κ) (hal : a ∈ Vs l) (hD : ∀ ζ, ζ ∈ γ → app D ζ ⊆ tow o κ)
    (hs : ∀ ζ, ζ ∈ γ → IsSemiProperFor o l (app D ζ ∩ Vs l)) : CapturesAll o κ γ D a := by
  let D' : V := lam γ fun ζ => app D ζ ∩ Vs l
  have hD' : ∀ {ζ}, ζ ∈ γ → app D' ζ = app D ζ ∩ Vs l := fun hζ => app_lam hζ
  obtain ⟨h1, h2⟩ := stat_captureSet (D := D') hl hγ ho (mem_tow.2 ⟨hal, (mem_tow.1 ha).2⟩)
    (fun ζ hζ d hd => by
      rw [hD' hζ] at hd
      obtain ⟨h3, h4⟩ := mem_inter.1 hd
      exact mem_tow.2 ⟨h4, (mem_tow.1 (hD ζ hζ d h3)).2⟩) fun ζ hζ => by rw [hD' hζ]; exact hs ζ hζ
  have h3 : captureSet o l γ a D' ⊆ subs o (Vs l) := fun Z hZ => (mem_captureSet.1 hZ).1
  refine ⟨l, _, hlκ, hl.isLim, hγ, mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans h3
    (subs_subset o _)) (power_mem_Vs h.lim (Vs_mem_Vs h.lim hlκ)), h1, by rwa [h2]⟩, ⟨?_,
      fun Z hZ => (mem_captureSet.1 hZ).2.1⟩, h2, fun Z hZ ζ hζZ hζ => ?_⟩
  · rw [h2]; exact isTrans_Vs hl.isLim.1 _ (sUnion_mem_Vs hl.isLim hal)
  · obtain ⟨b, hb, h4⟩ := (mem_captureSet.1 hZ).2.2 ζ hζZ hζ
    rw [hD' hζ] at hb
    exact ⟨b, (mem_inter.1 hb).1, h4⟩

/-- If `χ < κ`, then a generic filter with `MeetsSize G` contains a condition below `[χ]^χ`. -/
theorem exists_mem_pr_pkEq (hG : MeetsSize G) (ho : ∀ χ, o = some χ → χ ∈ κ) :
    ∃ a, a ∈ G ∧ ∀ χ, o = some χ → Pr a (pkEq χ χ) := by
  cases o with
  | none => obtain ⟨a, ha⟩ := G.exists_mem; exact ⟨a, ha, fun _ h => by cases h⟩
  | some χ =>
    exact ⟨pkEq χ χ, gen_subs_of_fits hG (X := χ) (ord_mem_Vs h.lim (ho χ rfl))
      ⟨nonempty_iff.2 ⟨_, (h.size χ rfl).2.1 _ empty_mem_omega⟩, fun χ' h =>
        Option.some.inj h ▸ .refl _⟩, fun χ' h => Option.some.inj h ▸ .refl _⟩

/-- **Lemma 3.8** (`lem:3.8`) for both kinds of towers and an ordinal `γ < κ`: if for every family
`D_ξ` (`ξ < γ`) of predense sets there is a `ℶ`-fixed point `l < κ` such that the sets `D_ξ ∩ V_l`
are semi-proper, then the generic ultrapower is closed under sequences of length `γ`.

Let `a` be a condition. The hypothesis is applied to the sets of the `b ∈ D_ξ` whose rank is at
least `γ` and larger than the rank of `a`. The parts of these sets in `V_l` are not empty, by
Exercise 3.3, so that `γ < l` and `a ∈ V_l`. In the paper `a ∈ V_l` comes from Exercise 3.7, which
is false as printed (`exercise3_7_false`). -/
theorem closedUnderSeq_of_semiProper (hγ : IsOrd γ) (hγκ : γ ∈ κ) (hG : MeetsSize G)
    (ho : ∀ χ, o = some χ → χ ∈ κ ∧ γ ≼ᶜ χ)
    (hD : ∀ D, (∀ ξ, ξ ∈ γ → Predense (tow o κ) (app D ξ)) → ∃ l, l ∈ κ ∧
      (∀ χ, o = some χ → χ ∈ l) ∧ IsBethFixed l ∧
        ∀ ξ, ξ ∈ γ → IsSemiProperFor o l (app D ξ ∩ Vs l)) : ClosedUnderSeq G γ := by
  by_cases h0 : γ = ∅
  · exact h0 ▸ closedUnderSeq_empty G
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_iff.1 h0
  obtain ⟨a₀, ha₀, ha₀χ⟩ := exists_mem_pr_pkEq hG fun χ h => (ho χ h).1
  refine closedUnderSeq_of_capturesAll hγ ha₀ fun D hD0 a ha haa => ?_
  let ρ := succ (rk a) ∪ γ
  have hrO := (isOrd_rk a).succ
  have hρO : IsOrd ρ := hrO.union hγ
  have hρκ : ρ ∈ κ := h.lim.1.union_mem (h.lim.2.2 _ ((mem_Vs h.lim.1).1 (mem_tow.1 ha).1)) hγκ
  let D' : V := lam γ fun ζ => sep (app D ζ) fun b => ρ ⊆ rk b
  have hD' : ∀ {ζ}, ζ ∈ γ → ∀ b, b ∈ app D' ζ ↔ b ∈ app D ζ ∧ ρ ⊆ rk b := fun {ζ} hζ b => by
    rw [show app D' ζ = _ from app_lam hζ, mem_sep]
  have hrk : ∀ {b}, ρ ⊆ sUnion b → ρ ⊆ rk b := fun {b} hb => by
    rw [← rk_ord hρO]; exact Subset.trans (rk_mono hb) (rk_sUnion_subset b)
  obtain ⟨l, hlκ, hχl, hl, hs⟩ := hD D' fun ζ hζ => by
    refine ⟨fun b hb => (hD0 ζ hζ).1 b ((hD' hζ b).1 hb).1, fun c hc => ?_⟩
    obtain ⟨d, hd, hdU, hdc⟩ := h.exists_lift hc (ord_mem_Vs h.lim hρκ)
    obtain ⟨e, he, hed⟩ := (hD0 ζ hζ).2.1 d hd
    refine ⟨e, (hD' hζ e).2 ⟨he, hrk (Subset.trans ?_ hed.1)⟩, e, (hD0 ζ hζ).1 e he,
      hed.trans hdc, .refl e⟩
    rw [hdU]; exact fun z hz => mem_union.2 (.inr hz)
  have ho' : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l := fun χ h' =>
    ⟨(h.size χ h').1, (h.size χ h').2.1, hχl χ h'⟩
  obtain ⟨b, hb⟩ := (hs ξ₀ hξ₀).exists_mem hl ho' fun b hb => mem_tow.2 ⟨(mem_inter.1 hb).2,
    (mem_tow.1 ((hD0 ξ₀ hξ₀).1 b ((hD' hξ₀ b).1 (mem_inter.1 hb).1).1)).2⟩
  have hlO := hl.isLim.1
  have hρl : ρ ∈ l := hρO.mem_of_subset_of_mem hlO ((hD' hξ₀ b).1 (mem_inter.1 hb).1).2
    ((mem_Vs hlO).1 (mem_inter.1 hb).2)
  obtain ⟨l', q, h1, h2, h3, h4, h5, h6, h7⟩ := capturesAll_of_isSemiProperFor h hlκ hl
    (hγ.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr hz)) hρl)
    (fun χ h' => ⟨(ho' χ h').1, (ho' χ h').2.1, (ho' χ h').2.2, (ho χ h').2,
      haa.trans (ha₀χ χ h')⟩) ha
    ((mem_Vs hlO).2 (hlO.trans (mem_union.2 (.inl (mem_succ.2 (.inr rfl)))) hρl))
    (fun ζ hζ b hb => (hD0 ζ hζ).1 b ((hD' hζ b).1 hb).1) hs
  refine ⟨l', q, h1, h2, h3, h4, h5, h6, fun Z hZ ζ hζZ hζ => ?_⟩
  obtain ⟨b, hb, h8⟩ := h7 Z hZ ζ hζZ hζ
  exact ⟨b, ((hD' hζ b).1 hb).1, h8⟩

/-- **The antichains of Exercise 3.12.** Let `q` capture elements of `D_ξ` (`ξ < γ`), where `D_ξ`
consists of the elements of the antichain `A_ξ` and of the conditions incompatible with all of them.
Then the elements of `A_ξ` that are compatible with `q` belong to `V_l`, for `⋃ q = V_l`. -/
theorem compatible_mem_of_capturesAll (h : Suits o κ) {D A l q ξ e : V} (hl : IsLim l)
    (hγ : γ ∈ l) (hql : sUnion q = Vs l)
    (hqc : ∀ Z, Z ∈ q → ∀ ξ, ξ ∈ Z → ξ ∈ γ → ∃ b, b ∈ app D ξ ∧ b ∈ Z ∧ Z ∩ sUnion b ∈ b)
    (hD : ∀ ξ, ξ ∈ γ → ∀ b, b ∈ app D ξ → b ∈ tow o κ ∧
      (b ∈ app A ξ ∨ ∀ e, e ∈ app A ξ → ¬ ∃ d, d ∈ tow o κ ∧ Pr d b ∧ Pr d e))
    (hξ : ξ ∈ γ) (hA : IsAnti (tow o κ) (app A ξ)) (he : e ∈ app A ξ)
    (hc : ∃ c, c ∈ tow o κ ∧ Pr c e ∧ Pr c q) : e ∈ Vs l := by
  obtain ⟨c, hc, hce, hcq⟩ := hc
  have hlc : Vs l ⊆ sUnion c := hql ▸ hcq.1
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_mem (hlc _ (isTrans_Vs hl.1 _ (ord_mem_Vs hl hγ) _ hξ))
  obtain ⟨b, -, h2, h3⟩ := (mem_tow.1 hc).2.1.exists_const hg
    (R := fun b Z => b ∈ app D ξ ∧ b ∈ Vs l ∧ Z ∩ sUnion b ∈ b) (by prove_def) fun Z hZ hgZ => by
      have h2 := hcq.2 Z hZ
      rw [hql] at h2
      obtain ⟨b, hb, hbZ, h3⟩ := hqc _ h2 ξ (mem_inter.2 ⟨h1 Z hgZ,
        isTrans_Vs hl.1 _ (ord_mem_Vs hl hγ) _ hξ⟩) hξ
      obtain ⟨h4, h5⟩ := mem_inter.1 hbZ
      rw [inter_inter_of (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl h5))] at h3
      exact ⟨b, h4, hb, h5, h3⟩
  let c' := sep c fun Z => b ∈ app D ξ ∧ b ∈ Vs l ∧ Z ∩ sUnion b ∈ b
  have h4 : ∀ {Z}, Z ∈ c' ↔ Z ∈ c ∧ b ∈ app D ξ ∧ b ∈ Vs l ∧ Z ∩ sUnion b ∈ b := mem_sep
  obtain ⟨Z, hZ⟩ := h2.ne_empty
  obtain ⟨-, hbD, hbl, -⟩ := h4.1 hZ
  have h5 : c' ⊆ c := fun Z hZ => (h4.1 hZ).1
  have h6 : c' ∈ tow o κ := mem_tow_of_subset h.lim hc h5 h2 h3
  have h7 : Pr c' b := ⟨h3 ▸ Subset.trans (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl hbl)) hlc,
    fun Z hZ => (h4.1 hZ).2.2.2⟩
  have h8 : Pr c' e := (Pr.of_subset h5 h3).trans hce
  have h9 : b ∈ app A ξ := (hD ξ hξ b hbD).2.resolve_right fun h' => h' e he ⟨c', h6, h7, h8⟩
  by_cases h10 : b = e
  · exact h10 ▸ hbl
  · exact (hA.2 b h9 e he h10 ⟨c', h6, h7, h8⟩).elim

theorem _root_.SetModel.IsInacc.isBethFixed {l : V} (hl : IsInacc l) : IsBethFixed l :=
  ⟨hl.1.isCard, hl.2.1, hl.Vs_leC⟩

theorem _root_.SetModel.IsInacc.suits {δ : V} (hδ : IsInacc δ)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ δ) : Suits o δ := hδ.isBethFixed.suits ho

/-- Every condition of the countable tower has an extension below `[ω]^ω`. -/
theorem exists_pr_pkEq_omega (h : Suits (some omega) κ) {a : V} (ha : a ∈ tow (some omega) κ) :
    ∃ b, b ∈ tow (some omega) κ ∧ Pr b a ∧ Pr b (pkEq omega omega) := by
  obtain ⟨b, hb, hbU, hba⟩ := h.exists_lift ha (ord_mem_Vs h.lim h.omega_mem)
  have hω : omega ⊆ sUnion b := by rw [hbU]; exact fun z hz => mem_union.2 (.inr hz)
  obtain ⟨f, hf, h1⟩ := exists_closedSeq_omega hω
  obtain ⟨h2, h3⟩ := (mem_tow.1 hb).2.1.club hf
  have h4 : ∀ {Z}, Z ∈ sep b (ClosedSeq f) ↔ Z ∈ b ∧ ClosedSeq f Z := mem_sep
  have h5 : sep b (ClosedSeq f) ⊆ b := fun Z hZ => (h4.1 hZ).1
  refine ⟨_, mem_tow_of_subset h.lim hb h5 h2 h3, (Pr.of_subset h5 h3).trans hba, ?_,
    fun Z hZ => ?_⟩
  · rw [sUnion_pkEq_self, h3]; exact hω
  · obtain ⟨h6, h7⟩ := h4.1 hZ
    rw [sUnion_pkEq_self, show Z ∩ omega = omega from ext fun z => ⟨fun hz => (mem_inter.1 hz).2,
      fun hz => mem_inter.2 ⟨h1 Z (subset_sUnion h6) h7 z hz, hz⟩⟩]
    exact mem_pkEq.2 ⟨Subset.refl _, .refl _, .refl _⟩

/-- The tower for a Woodin cardinal `δ` satisfies `CapturesAll` below `[χ]^χ`, by Theorem 3.10. -/
theorem capturesAll_of_isWoodin (hκ : IsWoodin κ) (hγκ : γ ∈ κ)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ κ ∧ γ ≼ᶜ χ) {D a : V}
    (hD : ∀ ξ, ξ ∈ γ → PredenseIn o κ (app D ξ)) (ha : a ∈ tow o κ)
    (haχ : ∀ χ, o = some χ → Pr a (pkEq χ χ)) : CapturesAll o κ γ D a := by
  have hκL : IsLim κ := hκ.1.1.1
  have hγO := hκL.1.mem hγκ
  have h1 := (mem_Vs hκL.1).1 (mem_tow.1 ha).1
  obtain ⟨β, hβ, hχβ⟩ : ∃ β, β ∈ κ ∧ ∀ χ, o = some χ → χ ⊆ β := by
    cases o with
    | none => exact ⟨γ, hγκ, fun _ h => by cases h⟩
    | some χ => exact ⟨χ, (ho χ rfl).2.2.1, fun χ' h => Option.some.inj h ▸ Subset.refl _⟩
  obtain ⟨l, hlκ, hαl, hlm, hs⟩ := exists_isMeasurable_semiProper (α := β ∪ (γ ∪ rk a)) (D := D) hκ
    (fun χ h => ⟨(ho χ h).1, (ho χ h).2.1, (ho χ h).2.2.1⟩)
    (hκL.1.union_mem hβ (hκL.1.union_mem hγκ h1))
  have hl := hlm.isInacc.isBethFixed
  have hlO := hl.isLim.1
  have h2 : ∀ x, IsOrd x → x ⊆ β ∪ (γ ∪ rk a) → x ∈ l := fun x hx h =>
    hx.mem_of_subset_of_mem hlO h hαl
  have hγl := h2 γ hγO fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
  refine capturesAll_of_isSemiProperFor (hκ.1.suits fun χ h =>
    ⟨(ho χ h).1, (ho χ h).2.1, (ho χ h).2.2.1⟩) hlκ hl hγl
    (fun χ h => ⟨(ho χ h).1, (ho χ h).2.1, h2 χ (ho χ h).1.1 fun z hz =>
      mem_union.2 (.inl (hχβ χ h z hz)), (ho χ h).2.2.2, haχ χ h⟩) ha
    ((mem_Vs hlO).2 (h2 _ (isOrd_rk a) fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))))
    (fun ζ hζ => (hD ζ hζ).1) fun ζ hζ => hs ζ (hlO.trans hζ hγl) (hD ζ hζ)

/-- The set of the elements of `A` that are compatible with `b` in the tower `tow o δ`. -/
noncomputable def compatSet (o : Option V) (δ A b : V) : V :=
  sep A fun a => ∃ c, c ∈ tow o δ ∧ Pr c a ∧ Pr c b

@[defn] protected theorem DT.compatSet (o : Option V) {n : ℕ} {f g h : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => compatSet o (f c) (g c) (h c) := by
  unfold Larson2012.compatSet; prove_def

theorem mem_compatSet {δ A a b : V} : a ∈ compatSet o δ A b ↔
    a ∈ A ∧ ∃ c, c ∈ tow o δ ∧ Pr c a ∧ Pr c b := mem_sep

/-- **Exercise 3.13** (`ex:3.13-antichains`) and Exercise 3.12 in a common form. For fewer than `δ`
many antichains `A_ξ`, densely many conditions of the tower for the Woodin cardinal `δ` are
compatible with fewer than `δ` many elements of each `A_ξ`. For the size-`χ` tower there are at most
`χ` many antichains, and the density is below `[χ]^χ`.

Let `D_ξ` be the set of the elements of `A_ξ` and of the conditions incompatible with all of them.
It is predense. By the proofs of Theorem 3.10 and Lemma 3.8 there is a condition `q`, with
`⋃ q = V_l` and `l < δ`, whose elements capture elements of the sets `D_ξ`
(`capturesAll_of_isWoodin`). An element of `A_ξ` that is compatible with `q` belongs to `V_l`
(`compatible_mem_of_capturesAll`), which has size less than `δ`. -/
theorem exists_sizeLt_compatSet {δ A : V} (hδ : IsWoodin δ) (hγ : γ ∈ δ)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ δ ∧ γ ≼ᶜ χ)
    (hA : ∀ ξ, ξ ∈ γ → IsAnti (tow o δ) (app A ξ)) {b₀ : V} (hb₀ : b₀ ∈ tow o δ)
    (hbχ : ∀ χ, o = some χ → Pr b₀ (pkEq χ χ)) : ∃ b, b ∈ tow o δ ∧ Pr b b₀ ∧
      ∀ ξ, ξ ∈ γ → SizeLt (compatSet o δ (app A ξ) b) δ := by
  let D : V := lam γ fun ξ => sep (tow o δ) fun b => b ∈ app A ξ ∨
    ∀ e, e ∈ app A ξ → ¬ ∃ d, d ∈ tow o δ ∧ Pr d b ∧ Pr d e
  have hD : ∀ ξ, ξ ∈ γ → ∀ b, b ∈ app D ξ ↔ b ∈ tow o δ ∧ (b ∈ app A ξ ∨
      ∀ e, e ∈ app A ξ → ¬ ∃ d, d ∈ tow o δ ∧ Pr d b ∧ Pr d e) := fun ξ hξ b => by
    rw [show app D ξ = _ from app_lam hξ, mem_sep]
  obtain ⟨l, q, hl, hlL, hγl, hq, hqb, hql, hqc⟩ := capturesAll_of_isWoodin hδ hγ ho (D := D)
    (fun ξ hξ => ⟨fun b hb => ((hD ξ hξ b).1 hb).1, fun a ha _ => by
      by_cases h : ∃ e, e ∈ app A ξ ∧ ∃ d, d ∈ tow o δ ∧ Pr d a ∧ Pr d e
      · obtain ⟨e, he, h1⟩ := h
        exact ⟨e, (hD ξ hξ e).2 ⟨(hA ξ hξ).1 e he, .inl he⟩, h1⟩
      · exact ⟨a, (hD ξ hξ a).2 ⟨ha, .inr fun e he h1 => h ⟨e, he, h1⟩⟩, a, ha, .refl a,
          .refl a⟩⟩) hb₀ hbχ
  refine ⟨q, hq, hqb, fun ξ hξ => .mono (leC_of_subset fun e he => ?_) (hδ.1.sizeLt_Vs hl)⟩
  obtain ⟨he, h1⟩ := mem_compatSet.1 he
  exact compatible_mem_of_capturesAll (hδ.1.suits fun χ h => ⟨(ho χ h).1, (ho χ h).2.1,
    (ho χ h).2.2.1⟩) hlL hγl hql hqc (fun ξ hξ b hb => (hD ξ hξ b).1 hb) hξ (hA ξ hξ) he h1

/-- Theorem 3.10 for the generic filters on the towers for a Woodin cardinal `κ`. -/
theorem exists_capturesOpen_of_isWoodin (hκ : IsWoodin κ) (hG : MeetsSize G) (hγκ : γ ∈ κ)
    (ho : ∀ χ, o = some χ → χ ∈ κ ∧ γ ≼ᶜ χ) : ∃ a₀, a₀ ∈ G ∧ CapturesOpen o κ γ a₀ := by
  obtain ⟨a₀, ha₀, ha₀χ⟩ := exists_mem_pr_pkEq hG fun χ h => (ho χ h).1
  refine ⟨a₀, ha₀, fun D hD a ha haa => capturesAll_of_isWoodin hκ hγκ
    (fun χ h' => ⟨(h.size χ h').1, (h.size χ h').2.1, ho χ h'⟩)
      (fun ξ hξ => ⟨(hD ξ hξ).1, fun b hb _ => ?_⟩) ha fun χ h => haa.trans (ha₀χ χ h)⟩
  obtain ⟨d, hd, hdb⟩ := (hD ξ hξ).2.1 b hb
  exact ⟨d, hd, d, (hD ξ hξ).1 d hd, hdb, .refl d⟩

/-- **Corollary 3.11 and Exercise 3.13**, the closure of the generic ultrapower: for a Woodin
cardinal `κ` the ultrapower by the full tower `ℙ_{<κ}` is closed under sequences of length less than
`κ`, and the ultrapower by the size-`χ` tower under sequences of length `χ`. -/
theorem closedUnderSeq_of_isWoodin (hκ : IsWoodin κ) (hG : MeetsSize G) (hγκ : γ ∈ κ)
    (ho : ∀ χ, o = some χ → χ ∈ κ ∧ γ ≼ᶜ χ) : ClosedUnderSeq G γ :=
  let ⟨_, ha₀, h1⟩ := exists_capturesOpen_of_isWoodin hκ hG hγκ ho
  closedUnderSeq_of_capturesAll (h.lim.1.mem hγκ) ha₀ h1

/-- A set `D` of conditions contains an antichain `A` that is maximal among the antichains contained
in `D`: every element of `D` is compatible with an element of `A`. -/
theorem exists_isAnti_subset {D : V} (hD : D ⊆ tow o κ) : ∃ A, A ⊆ D ∧ IsAnti (tow o κ) A ∧
    ∀ d, d ∈ D → ∃ a, a ∈ A ∧ ∃ c, c ∈ tow o κ ∧ Pr c d ∧ Pr c a := by
  let U : V → V := fun b => sep (tow o κ) fun c => Pr c b
  have hU : ∀ b c, c ∈ U b ↔ c ∈ tow o κ ∧ Pr c b := fun b c => mem_sep
  have hUd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => U (f c) := fun hf => by
    simp only [U]; prove_def
  have hself : ∀ b, b ∈ D → b ∈ U b := fun b hb => (hU b b).2 ⟨hD b hb, .refl b⟩
  obtain ⟨W, hW, h1, h2⟩ := exists_max_disjoint (repl D U) fun w hw => by
    obtain ⟨b, hb, rfl⟩ := (mem_repl).1 hw
    exact ⟨b, hself b hb⟩
  have hA : ∀ d, d ∈ (sep D fun b => U b ∈ W) ↔ d ∈ D ∧ U d ∈ W := fun d => mem_sep
  refine ⟨sep D fun b => U b ∈ W, fun d hd => ((hA d).1 hd).1,
    ⟨fun d hd => hD d ((hA d).1 hd).1, fun a ha b hb hne ⟨d, hd, hda, hdb⟩ => hne ?_⟩,
    fun d hd => ?_⟩
  · obtain ⟨ha, haW⟩ := (hA a).1 ha
    obtain ⟨hb, hbW⟩ := (hA b).1 hb
    have h3 := h1 (U a) (U b) d haW hbW ((hU _ _).2 ⟨hd, hda⟩) ((hU _ _).2 ⟨hd, hdb⟩)
    have h4 := ((hU _ _).1 (h3 ▸ hself a ha)).2
    have h5 := ((hU _ _).1 (h3.symm ▸ hself b hb)).2
    have h6 : sUnion a = sUnion b := Subset.antisymm h5.1 h4.1
    refine Subset.antisymm (fun X hX => ?_) fun X hX => ?_
    · have h7 := h4.2 X hX
      rwa [inter_eq_left_of (h6 ▸ subset_sUnion hX)] at h7
    · have h7 := h5.2 X hX
      rwa [inter_eq_left_of (h6 ▸ subset_sUnion hX)] at h7
  · obtain ⟨w, hw, c, hc, hcw⟩ := h2 (U d) (mem_repl_of_mem hd)
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 (hW w hw)
    obtain ⟨h3, h4⟩ := (hU _ _).1 hc
    exact ⟨a, (hA a).2 ⟨ha, hw⟩, c, h3, h4, ((hU _ _).1 hcw).2⟩

/-- **Exercise 3.13**, the bound for the values of a function. Let `κ` be a Woodin cardinal, and let
`s ∈ V[G]` be a sequence of elements of `V`, of length `γ < κ` for the full tower and of length `γ`
of size at most `χ` for the size-`χ` tower. The values of `s` belong to a set in `V` of size less
than `κ`.

For each `ξ < γ` let `A_ξ` be a maximal antichain of conditions that decide the value of `s(ξ)`. By
Exercise 3.12 for these antichains, some `b ∈ G` is compatible with fewer than `κ` many elements of
each `A_ξ`. The generic filter contains an element of `A_ξ`, which is compatible with `b`. So `s(ξ)`
is one of the fewer than `κ` many values that these elements decide. -/
theorem exists_small_range (hκ : IsWoodin κ) (hG : MeetsSize G) (hγκ : γ ∈ κ)
    (ho : ∀ χ, o = some χ → χ ∈ κ ∧ γ ≼ᶜ χ) {s : G.Ext} {r : V → V}
    (hr : ∀ ξ, ξ ∈ γ → app s (G.chkEmb ξ) = G.chkEmb (r ξ)) :
    ∃ T, SizeLt T κ ∧ ∀ ξ, ξ ∈ γ → r ξ ∈ T := by
  obtain ⟨Q, hQ', hQG, hQm⟩ := G.exists_decides s
  have hQ : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hQ' hf hg hh
  -- the maximal antichains of conditions that decide the values
  obtain ⟨A, -, hA⟩ := exists_fn (R := fun ξ a => (∀ b, b ∈ a → ∃ f, Q b ξ f) ∧
      IsAnti (tow o κ) a ∧ ∀ d, d ∈ tow o κ → (∃ f, Q d ξ f) →
        ∃ b, b ∈ a ∧ ∃ c, c ∈ tow o κ ∧ Pr c d ∧ Pr c b) γ fun ξ _ => by
    have hD : ∀ b, b ∈ (sep (tow o κ) fun b => ∃ f, Q b ξ f) ↔ b ∈ tow o κ ∧ ∃ f, Q b ξ f :=
      fun b => mem_sep
    obtain ⟨a, h1, h2, h3⟩ := exists_isAnti_subset (o := o) (κ := κ)
      (D := sep (tow o κ) fun b => ∃ f, Q b ξ f) fun b hb => ((hD b).1 hb).1
    exact ⟨a, fun b hb => ((hD b).1 (h1 b hb)).2, h2, fun d hd h4 => h3 d ((hD d).2 ⟨hd, h4⟩)⟩
  -- a condition in `G` that is compatible with few elements of each antichain
  obtain ⟨a₀, ha₀, ha₀χ⟩ := exists_mem_pr_pkEq hG fun χ h => (ho χ h).1
  obtain ⟨b, hb, -, hbA⟩ := gen_dense ha₀ (D := fun b => ∀ ξ, ξ ∈ γ →
      SizeLt (compatSet o κ (app A ξ) b) κ) fun q hq hqa =>
    exists_sizeLt_compatSet hκ hγκ (fun χ h' => ⟨(h.size χ h').1, (h.size χ h').2.1, ho χ h'⟩)
      (fun ξ hξ => (hA ξ hξ).2.1) hq fun χ h' => hqa.trans (ha₀χ χ h')
  -- the values that they decide
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun z f => (∃ f, Q (psnd z) (pfst z) f) →
      Q (psnd z) (pfst z) f) (prod γ (tow o κ)) fun z _ => by
    by_cases h : ∃ f, Q (psnd z) (pfst z) f
    · obtain ⟨f, hf⟩ := h; exact ⟨f, fun _ => hf⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  refine ⟨bigU γ fun ξ => repl (compatSet o κ (app A ξ) b) fun a => app E (opair ξ a),
    hκ.1.smallCard.bigU ⟨γ, hγκ, .refl _⟩ (by prove_def) fun ξ hξ =>
      (hbA ξ hξ).repl hκ.1.1.1.1, fun ξ hξ => (mem_bigU (by prove_def)).2 ⟨ξ, hξ, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hA ξ hξ
  -- the filter `G` contains an element of the antichain
  obtain ⟨p, hp, hpr⟩ := (hQG ξ (r ξ)).2 (hr ξ hξ)
  obtain ⟨q, hq, -, a, ha, hqa⟩ := gen_dense hp (D := fun q => ∃ a, a ∈ app A ξ ∧ Pr q a)
    fun q hq hqp => by
      obtain ⟨a, ha, c, hc, hcq, hca⟩ := h3 q hq ⟨_, hQm _ _ _ _ hpr
        (le_towF.2 ⟨hq, gen_mem_tow hp, hqp⟩)⟩
      exact ⟨c, hc, hcq, a, ha, hca⟩
  have haG := gen_up hq (h2.1 a ha) hqa
  obtain ⟨c, hc, hca, hcb⟩ := gen_dir haG hb
  have h4 : Q a ξ (app E (opair ξ a)) := by
    simpa using hE _ (opair_mem_prod.2 ⟨hξ, h2.1 a ha⟩) (by simpa using h1 a ha)
  have h5 : app E (opair ξ a) = r ξ :=
    G.chkEmb.inj (((hQG ξ _).1 ⟨a, haG, h4⟩).symm.trans (hr ξ hξ))
  exact h5 ▸ mem_repl_of_mem (mem_compatSet.2 ⟨ha, c, gen_mem_tow hc, hca, hcb⟩)

end Larson2012
