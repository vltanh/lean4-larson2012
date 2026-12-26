module

public import Larson2012.StationaryTower.WellfoundedPart

/-!
# The generic elementary embedding (Section 1, 1.11 to 1.13)

`im G X` is the element of `Ult(V, G)` represented by `Y ↦ X ∩ Y`, and `wf G x` is the element of
`Ult(V, G)` that is identified with `x ∈ V_α`. Lemma 1.11 says that `im G X = j[X]` and that `wf G`
is an isomorphism of `V_α` with a transitive part of `Ult(V, G)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}

/-- **Lemma 1.11(1)** (`lem:1.11.1`). For `a ∈ G` with `X ⊆ ⋃ a`, the function `Y ↦ X ∩ Y` on `a`
represents `j[X]` in `Ult(V, G)`. -/
theorem lemma1_11_1 (G : Generic (towF o α h)) {X a : V} (ha : a ∈ G) (hX : X ⊆ sUnion a)
    (z : (uf G).Ult) : z ∈ cl G (lam a fun Y => X ∩ Y) ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  exact mem_cl_inter ha hX

/-- **Lemma 1.11(1)** (`lem:1.11.1`) for `im G X`: it is `j[X]`, for every `X ∈ V_α`. -/
theorem lemma1_11_1_im (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (z : (uf G).Ult) :
    z ∈ im G X ↔ ∃ x, x ∈ X ∧ z = (uf G).j x := by
  exact mem_im hX

/-- **Lemma 1.11(2)** (`lem:1.11.2`). The wellfounded part of `Ult(V, G)` contains `V_α`: the map
`wf G` is an isomorphism of `V_α` with a transitive part of `Ult(V, G)`. -/
theorem lemma1_11_2 (G : Generic (towF o α h)) :
    ∃ e : EndEmb (setSub (Vs α)) (uf G).Ult, ∀ x, e x = wf G x := by
  exact ⟨wfEmb G, wfEmb_apply⟩

/-- **Proof of Lemma 1.11(2)** (`lem:1.11.2-collapse`). For a transitive set `X ∈ V_α`, the
transitive collapse of `j[X]` is `X`. -/
theorem lemma1_11_2_collapse (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (ht : IsTrans X) :
    ot (im G X) = wf G X ∧ ∀ x, x ∈ X → col (im G X) ((uf G).j x) = wf G x := by
  refine ⟨ot_im_of_isTrans hX ht, fun x hx => ?_⟩
  rw [col_im hX (h.mem_Vs_of_mem hx hX), col_eq_self ht (Subset.refl X) (ht x hx)]

/-- **Lemma 1.11(3)** (`lem:1.11.3`). A condition `a` belongs to `G` if and only if
`j[⋃ a] ∈ j(a)`. -/
theorem lemma1_11_3 (G : Generic (towF o α h)) {a : V} (ha : a ∈ tow o α) :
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

/-- **Lemma 1.11(4)** (`lem:1.11.4`). For each `β < α`, the set `G ∩ V_β` belongs to
`Ult(V, G)`. -/
theorem lemma1_11_4 (G : Generic (towF o α h)) {β : V} (hβ : β ∈ α) :
    ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ b, b ∈ G ∧ b ∈ Vs β ∧ z = wf G b := by
  have hT : Vs β ∈ Vs α := Vs_mem_Vs h.lim hβ
  have ht : IsTrans (Vs β) := isTrans_Vs (h.lim.1.mem hβ)
  -- the set of the conditions in `V_β`
  let S : V := sep (Vs β) fun b => b ∈ tow o α
  have hm : ∀ b, b ∈ S ↔ b ∈ Vs β ∧ b ∈ tow o α := fun b => mem_sep
  have hS : S ∈ Vs α := isTrans_mem_Vs h.lim (fun b hb => ((hm b).1 hb).1) hT
  -- `j[⋃ b]` is computed from `j[V_β]` and `j(b)`
  have him : ∀ b, b ∈ S → im G (Vs β) ∩ sUnion ((uf G).j b) = im G (sUnion b) := fun b hb => by
    have hb' := ((hm b).1 hb).1
    have hU := sUnion_mem_Vs h.lim (h.mem_Vs_of_mem hb' hT)
    have h1 : sUnion ((uf G).j b) = (uf G).j (sUnion b) :=
      ((up_j_iff (P := fun _ c => c 0 = sUnion (c 1)) (by prove_up) (uf G) ![sUnion b, b]).2
        rfl).symm
    refine ext fun z => ?_
    rw [h1, mem_inter, mem_im hT, mem_im hU]
    constructor
    · rintro ⟨⟨x, -, rfl⟩, hx⟩; exact ⟨x, j_mem_j_iff.1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.1 hx
      exact ⟨⟨x, ht y (ht b hb' y hy) x hxy, rfl⟩, j_mem_j_iff.2 hx⟩
  refine ⟨repl (sep (im G S) fun v => im G (Vs β) ∩ sUnion v ∈ v) (col (im G (Vs β))),
    fun z => ?_⟩
  rw [mem_repl (by prove_def)]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv, h1⟩ := (mem_sep (by prove_def)).1 hv
    obtain ⟨b, hb, rfl⟩ := (mem_im hS).1 hv
    obtain ⟨h2, h3⟩ := (hm b).1 hb
    rw [him b hb] at h1
    exact ⟨b, (lemma1_11_3 G h3).2 h1, h2, (wf_eq hT ht h2).symm⟩
  · rintro ⟨b, hb, h2, rfl⟩
    have h3 := gen_mem_tow hb
    have h4 := (hm b).2 ⟨h2, h3⟩
    refine ⟨_, (mem_sep (by prove_def)).2 ⟨(j_mem_im hS).2 h4, ?_⟩, wf_eq hT ht h2⟩
    rw [him b h4]; exact (lemma1_11_3 G h3).1 hb

/-- **Remark 1.12** (`rem:1.12`). Each `x ∈ V_α` is represented by the function that maps `Y` to the
image of `x` under the transitive collapse of `T ∩ Y`, on any `a ∈ G` with `T ⊆ ⋃ a`, where `T` is a
transitive set with `x ∈ T`.

The paper prints "the transitive collapse of `X ∩ Y`". This represents `X` only if `X` is
transitive: for `X = {1}` the collapse of `X ∩ Y` is `{0}` for almost all `Y`
(`remark1_12_transitive`). -/
theorem remark1_12_wf (G : Generic (towF o α h)) {T x a : V} (hT : IsTrans T) (hx : x ∈ T)
    (ha : a ∈ G) (hTa : T ⊆ sUnion a) : wf G x = cl G (lam a fun Y => col (T ∩ Y) x) := by
  exact wf_eq_cl_col hT hx ha hTa

/-- **Remark 1.12** (`rem:1.12`) as printed, for transitive sets: `X` is represented by the function
that maps `Y` to the transitive collapse of `X ∩ Y`. This holds for `X ∈ V_α` if and only if `X` is
transitive. -/
theorem remark1_12_transitive (G : Generic (towF o α h)) {X a : V} (ha : a ∈ G)
    (hX : X ⊆ sUnion a) : wf G X = cl G (lam a fun Y => ot (X ∩ Y)) ↔ IsTrans X := by
  have hX' := gen_mem_Vs_of_subset ha hX
  rw [← wf_ot_eq_cl ha hX, wf_eq_wf_iff hX' (ot_mem_Vs h.lim hX')]
  exact ⟨fun h1 => h1 ▸ isTrans_ot X, fun h1 => (ot_eq_self h1).symm⟩

/-- **Remark 1.12** (`rem:1.12-form`). Each element `[f]_G` of `Ult(V, G)`, for a function `f` with
domain `a ∈ G`, has the form `j(f)(j[⋃ a])`. -/
theorem remark1_12_form (G : Generic (towF o α h)) {f a : V} (ha : a ∈ G) (hf : IsFn f a) :
    cl G f = app ((uf G).j f) (im G (sUnion a)) := by
  have hd : DT fun c : Fin 1 → V => sUnion a ∩ c 0 := by prove_def
  have h1 : f = lam a fun Y => app f (sUnion a ∩ Y) := hf.ext (isFn_lam a) fun Y hY => by
    have h2 := subset_sUnion hY
    rw [app_lam hY, show sUnion a ∩ Y = Y from ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun hz => ⟨h2 z hz, hz⟩⟩]
  rw [im_eq ha (Subset.refl _), ← cl_const ha]
  refine (congrArg _ h1).trans (ut_lam (t := fun _ c => app (c 0) (c 1)) (by prove_up) ha
    (F := ![fun _ => f, fun Y => sUnion a ∩ Y]) fun i => ?_).symm
  fin_cases i <;> [exact .const f; exact hd]

/-- **Exercise 1.13** (`ex:1.13`) for the full tower: for ordinals `β ≤ δ < α`, where `δ` is not
`0`, and each relation `R` among `≤`, `=`, `≥`, the relation `j(β) R δ` holds if and only if the
set of the `X ⊆ δ` with `β R ot(X)` belongs to `G`, as a stationary subset of `P(δ)`. For `δ = 0`
there is no stationary subset of `P(δ)`. -/
theorem exercise1_13_full {h : Suits none α} (G : Generic (towF none α h)) {β δ : V} (hδ : δ ∈ α)
    (h0 : δ ≠ ∅) (hβ : β ⊆ δ) (hβo : IsOrd β) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G δ (sep (power δ) fun X => ot (X ∩ δ) ⊆ β)) := by
  sorry

/-- **Exercise 1.13** (`ex:1.13`) for the size-`κ` tower, with `[δ ∪ κ]^κ` in place of the full
power set. The paper prints `[β ∪ κ]^κ`. This is wrong: for `κ = β = ω` and `δ = ω₁`, the set of the
`X ∈ [ω]^ω` with `ω ≥ ot(X ∩ ω₁)` is `[ω]^ω`, which belongs to every generic filter, and `j(ω) = ω`.
The hypothesis `MeetsSize G` is that of Remark 1.7. -/
theorem exercise1_13_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : MeetsSize G) (hκ : κ ∈ α) {β δ : V} (hδ : δ ∈ α) (hβ : β ⊆ δ) (hβo : IsOrd β) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => ot (X ∩ δ) ⊆ β)) := by
  sorry

/-- **Exercise 1.13** (`ex:1.13-succ`). For a generic embedding `j` induced by `ℚ^κ_{<α}`, the
ordinal `j(κ⁺)` is at least `α`: it contains all ordinals below `α`. -/
theorem exercise1_13_succ {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) {δ : V}
    (hδ : δ ∈ α) : wf G δ ∈ (uf G).j (csucc κ) := by
  sorry

end Larson2012
