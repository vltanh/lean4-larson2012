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
    (z : (uf G).Ult) : z ∈ cl G (lam a fun Y => X ∩ Y) ↔ ∃ x, x ∈ X ∧ z = (uf G).j x :=
  mem_cl_inter ha hX

/-- **Lemma 1.11(1)** (`lem:1.11.1`) for `im G X`: it is `j[X]`, for every `X ∈ V_α`. -/
theorem lemma1_11_1_im (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (z : (uf G).Ult) :
    z ∈ im G X ↔ ∃ x, x ∈ X ∧ z = (uf G).j x :=
  mem_im hX

/-- **Lemma 1.11(2)** (`lem:1.11.2`). The wellfounded part of `Ult(V, G)` contains `V_α`: the map
`wf G` is an isomorphism of `V_α` with a transitive part of `Ult(V, G)`. The argument is that the
transitive collapse of `j[T]` is `T` for each transitive set `T ∈ V_α` (`lem:1.11.2-collapse`): the
collapse of `j[T]` maps `j(x)` to `wf G x` for `x ∈ T` (`wf_eq`), and any two elements of `V_α`
belong to such a set `T`. -/
theorem lemma1_11_2 (G : Generic (towF o α h)) :
    ∃ e : EndEmb (setSub (Vs α)) (uf G).Ult, ∀ x, e x = wf G x :=
  ⟨wfEmb G, wfEmb_apply⟩

/-- **Proof of Lemma 1.11(2)** (`lem:1.11.2-collapse`). For a transitive set `X ∈ V_α`, the
transitive collapse of `j[X]` is `X`. -/
theorem lemma1_11_2_collapse (G : Generic (towF o α h)) {X : V} (hX : X ∈ Vs α) (ht : IsTrans X) :
    ot (im G X) = wf G X ∧ ∀ x, x ∈ X → col (im G X) ((uf G).j x) = wf G x := by
  refine ⟨ot_im_of_isTrans hX ht, fun x hx => ?_⟩
  rw [col_im hX (h.mem_Vs_of_mem hx hX), col_eq_self ht (Subset.refl X) (ht x hx)]

/-- **Lemma 1.11(3)** (`lem:1.11.3`). A condition `a` belongs to `G` if and only if
`j[⋃ a] ∈ j(a)`.

Departure from the paper: the function `Y ↦ ⋃ a ∩ Y` on some `b ∈ G` with `⋃ a ⊆ ⋃ b` represents
`j[⋃ a]`, in place of the identity function on `P(⋃ a)` or `[⋃ a]^κ`. For an uncountable cardinal
`κ`, the set `[⋃ a]^κ` need not belong to `G` (`remark1_7_false_of_chang`). -/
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

/-- **Proof of Lemma 1.11(4)** (`lem:1.11.4-restrict`). For each `β < α`, the restriction of `j` to
`V_β` belongs to `Ult(V, G)`. -/
theorem lemma1_11_4_restrict (G : Generic (towF o α h)) {β : V} (hβ : β ∈ α) :
    ∃ e : (uf G).Ult, IsFn e (wf G (Vs β)) ∧
      ∀ x, x ∈ Vs β → app e (wf G x) = (uf G).j x :=
  exists_j_restrict (Vs_mem_Vs h.lim hβ)

/-- **Lemma 1.11(4)** (`lem:1.11.4`). For each `β < α`, the set `G ∩ V_β` belongs to
`Ult(V, G)`. The restriction `e` of `j` to `V_β` belongs to `Ult(V, G)` (`lem:1.11.4-restrict`), and
`G ∩ V_β` is the set of the conditions `b ∈ V_β` with `e[⋃ b] ∈ e(b)`, that is, with
`j[⋃ b] ∈ j(b)`, by Lemma 1.11(3). The paper prints `j[b] ∈ j(b)`, which fails for `b = P(Z)`. -/
theorem lemma1_11_4 (G : Generic (towF o α h)) {β : V} (hβ : β ∈ α) :
    ∃ u : (uf G).Ult, ∀ z, z ∈ u ↔ ∃ b, b ∈ G ∧ b ∈ Vs β ∧ z = wf G b := by
  have hT : Vs β ∈ Vs α := Vs_mem_Vs h.lim hβ
  have ht : IsTrans (Vs β) := isTrans_Vs (h.lim.1.mem hβ)
  obtain ⟨e, -, he⟩ := lemma1_11_4_restrict G hβ
  -- the set of the conditions in `V_β`
  let S : V := sep (Vs β) fun b => b ∈ tow o α
  have hm : ∀ b, b ∈ S ↔ b ∈ Vs β ∧ b ∈ tow o α := fun b => mem_sep
  have hS : S ∈ Vs α := isTrans_mem_Vs h.lim (fun b hb => ((hm b).1 hb).1) hT
  -- `e[⋃ b] = j[⋃ b]`
  have him : ∀ b, b ∈ Vs β → repl (sUnion (wf G b)) (app e) = im G (sUnion b) := fun b hb => by
    have hb' := h.mem_Vs_of_mem hb hT
    refine ext fun z => ?_
    rw [mem_repl (by prove_def), mem_im (sUnion_mem_Vs h.lim hb')]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hwv⟩ := mem_sUnion.1 hw
      obtain ⟨y, hy, rfl⟩ := (mem_wf hb').1 hv
      obtain ⟨x, hx, rfl⟩ := (mem_wf (h.mem_Vs_of_mem hy hb')).1 hwv
      exact ⟨x, mem_sUnion.2 ⟨y, hy, hx⟩, he x (ht y (ht b hb y hy) x hx)⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.1 hx
      have hyT := ht b hb y hy
      exact ⟨wf G x, mem_sUnion.2 ⟨wf G y, (mem_wf hb').2 ⟨y, hy, rfl⟩,
        (mem_wf (h.mem_Vs_of_mem hyT hT)).2 ⟨x, hxy, rfl⟩⟩, (he x (ht y hyT x hxy)).symm⟩
  refine ⟨sep (wf G S) fun z => repl (sUnion z) (app e) ∈ app e z, fun z => ?_⟩
  rw [mem_sep (by prove_def), mem_wf hS]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h1⟩
    obtain ⟨h2, h3⟩ := (hm b).1 hb
    rw [him b h2, he b h2] at h1
    exact ⟨b, (lemma1_11_3 G h3).2 h1, h2, rfl⟩
  · rintro ⟨b, hb, h2, rfl⟩
    have h3 := gen_mem_tow hb
    refine ⟨⟨b, (hm b).2 ⟨h2, h3⟩, rfl⟩, ?_⟩
    rw [him b h2, he b h2]; exact (lemma1_11_3 G h3).1 hb

/-- **Remark 1.12** (`rem:1.12`). Each `x ∈ V_α` is represented by the function that maps `Y` to the
image of `x` under the transitive collapse of `T ∩ Y`, on any `a ∈ G` with `T ⊆ ⋃ a`, where `T` is a
transitive set with `x ∈ T`.

The paper prints "the transitive collapse of `X ∩ Y`". This represents `X` only if `X` is
transitive: for `X = {1}` the collapse of `X ∩ Y` is `{0}` for almost all `Y`
(`remark1_12_transitive`). -/
theorem remark1_12_wf (G : Generic (towF o α h)) {T x a : V} (hT : IsTrans T) (hx : x ∈ T)
    (ha : a ∈ G) (hTa : T ⊆ sUnion a) : wf G x = cl G (lam a fun Y => col (T ∩ Y) x) :=
  wf_eq_cl_col hT hx ha hTa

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

/-- Łoś's theorem for `j(β)`, which is represented by a constant function, and `δ`, which is
represented by `X ↦ ot(X ∩ δ)`. -/
theorem up_j_wf_iff {G : Generic (towF o α h)} {P : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop}
    (hP : UP.{u} P) {a β δ : V} (ha : a ∈ G) (hδ : IsOrd δ) (hδa : δ ⊆ sUnion a) :
    P ⟨(uf G).Ult⟩ ![(uf G).j β, wf G δ] ↔
      OnLevel G (sUnion a) (sep a fun X => P ⟨V⟩ ![β, ot (X ∩ δ)]) := by
  have hd : DT fun c : Fin 1 → V => ot (c 0 ∩ δ) := by prove_def
  have h1 := up_lam_iff hP ha (F := ![fun _ => β, fun X => ot (X ∩ δ)]) fun i => by
    fin_cases i <;> [exact .const β; exact hd]
  have e1 : (fun i => cl G (lam a (![fun _ => β, fun X => ot (X ∩ δ)] i))) =
      ![(uf G).j β, wf G δ] := funext fun i => by
    fin_cases i <;> [exact cl_const ha β; exact (wf_ord_eq_cl ha hδ hδa).symm]
  have e2 : ∀ X : V, (fun i => (![fun _ => β, fun X => ot (X ∩ δ)] : Fin 2 → V → V) i X) =
      ![β, ot (X ∩ δ)] := fun X => funext fun i => by fin_cases i <;> rfl
  simpa only [e1, e2] using h1

/-- The three equivalences of Exercise 1.13 (`ex:1.13`) for a condition `a ∈ G` with `δ ⊆ ⋃ a`, by
Łoś's theorem (`up_j_wf_iff`). -/
theorem j_wf_iff_onLevel {G : Generic (towF o α h)} {a β δ : V} (ha : a ∈ G) (hδ : IsOrd δ)
    (hδa : δ ⊆ sUnion a) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G (sUnion a) (sep a fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G (sUnion a) (sep a fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G (sUnion a) (sep a fun X => ot (X ∩ δ) ⊆ β)) :=
  ⟨up_j_wf_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) ha hδ hδa,
    up_j_wf_iff (P := fun _ c => c 0 = c 1) (by prove_up) ha hδ hδa,
    up_j_wf_iff (P := fun _ c => c 1 ⊆ c 0) (by prove_up) ha hδ hδa⟩

/-- **Exercise 1.13** (`ex:1.13`) for the full tower: for a set `β`, an ordinal `δ < α` that is not
`0`, and each relation `R` among `≤`, `=`, `≥`, the relation `j(β) R δ` holds if and only if the set
of the `X ⊆ δ` with `β R ot(X)` belongs to `G`, as a stationary subset of `P(δ)`. For `δ = 0` there
is no stationary subset of `P(δ)`. The argument is Łoś's theorem for the representations of `j(β)`
by a constant function and of `δ` by `X ↦ ot(X ∩ δ)` (Remark 1.12). The paper states the
equivalences for ordinals `β ≤ δ`. -/
theorem exercise1_13_full {h : Suits none α} (G : Generic (towF none α h)) {β δ : V} (hδ : δ ∈ α)
    (h0 : δ ≠ ∅) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G δ (sep (power δ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G δ (sep (power δ) fun X => ot (X ∩ δ) ⊆ β)) := by
  obtain ⟨h1, h2⟩ := onLevel_power G (ord_mem_Vs h.lim hδ) h0
  have h3 := j_wf_iff_onLevel (β := β) h1 (h.lim.1.mem hδ) (h2.symm ▸ Subset.refl _)
  rwa [h2] at h3

/-- **Exercise 1.13** (`ex:1.13`), read literally, is false for every generic filter on the full
tower: the set of the `X ⊆ δ` with `β = ot(X ∩ δ)` can belong to `G` as a stationary subset of
`P(Z)` for a proper subset `Z` of `δ`. For `β = ω` and `δ = ω + 1`, this set consists of the
infinite subsets of `ω`, so it belongs to `G`, and `j(ω) = ω ≠ ω + 1`. -/
theorem exercise1_13_false_literal {h : Suits none α} (G : Generic (towF none α h)) :
    sep (power (succ omega)) (fun X => omega = ot (X ∩ succ omega)) ∈ G ∧
      (uf G).j omega ≠ wf G (succ omega) := by
  have hω := ord_mem_Vs h.lim h.omega_mem
  have hω' := ord_mem_Vs h.lim (h.lim.2.2 _ h.omega_mem)
  have hj := j_eq_wf_of_subset_omega (G := G) (Subset.refl omega)
  have hω0 : (omega : V) ≠ ∅ := nonempty_iff.2 ⟨∅, empty_mem_omega⟩
  -- almost all subsets of `ω` have the order type `ω`
  obtain ⟨h1, h2⟩ := (exercise1_13_full G h.omega_mem hω0).2.1.1 hj
  refine ⟨(gen_mono h1 (fun X hX => ?_) fun X hX => ?_).1, fun h3 => ?_⟩
  · obtain ⟨h3, h4⟩ := (mem_sep (by prove_def)).1 hX
    have h5 := mem_power.1 h3
    have h6 : X ⊆ succ omega := fun z hz => mem_succ.2 (.inl (h5 z hz))
    rw [inter_eq_left_of h5] at h4
    exact (mem_sep (by prove_def)).2 ⟨mem_power.2 h6, by rwa [inter_eq_left_of h6]⟩
  · obtain ⟨h3, h4⟩ := (mem_sep (by prove_def)).1 hX
    have h5 := mem_power.1 h3
    rw [inter_eq_left_of h5] at h4
    rw [h2]
    refine mem_power.2 fun z hz => (mem_succ.1 (h5 z hz)).resolve_right ?_
    rintro rfl
    -- the order type of a subset of `ω + 1` that contains `ω` has a largest element
    have h6 := col_mem_ot hz
    rw [← h4] at h6
    have h7 : succ (col X omega) ∈ ot X := by rw [← h4]; exact succ_mem_omega h6
    obtain ⟨y, hy, h7⟩ := mem_ot.1 h7
    obtain ⟨w, hw, hwX, h8⟩ := mem_col.1 (h7 ▸ mem_succ.2 (.inr rfl))
    have h9 : w ∈ omega := (mem_succ.1 (h5 y hy)).elim (fun h => isOrd_omega.1 _ h _ hw)
      fun h => h ▸ hw
    have h10 := col_mem_col h9 hwX
    rw [← h8] at h10
    exact mem_irrefl _ h10
  · rw [hj, wf_eq_wf_iff hω hω'] at h3
    have h4 : (omega : V) ∈ succ omega := mem_succ.2 (.inr rfl)
    rw [← h3] at h4
    exact mem_irrefl _ h4

/-- **Exercise 1.13** (`ex:1.13`) for the size-`κ` tower, with `[δ ∪ κ]^κ` in place of the full
power set. The paper prints `[β ∪ κ]^κ`. This is wrong: for `κ = β = ω` and `δ = ω₁`, the set of the
`X ∈ [ω]^ω` with `ω ≥ ot(X ∩ ω₁)` is `[ω]^ω`, which belongs to every generic filter, and `j(ω) = ω`.
The hypothesis `MeetsSize G` is that of Remark 1.7. The argument is that of `exercise1_13_full`. -/
theorem exercise1_13_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : MeetsSize G) (hκ : κ ∈ α) {β δ : V} (hδ : δ ∈ α) :
    ((uf G).j β ⊆ wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β ⊆ ot (X ∩ δ))) ∧
    ((uf G).j β = wf G δ ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => β = ot (X ∩ δ))) ∧
    (wf G δ ⊆ (uf G).j β ↔ OnLevel G (δ ∪ κ) (sep (pkEq (δ ∪ κ) κ) fun X => ot (X ∩ δ) ⊆ β)) := by
  have hf : Fits (some κ) (δ ∪ κ) := by
    have h1 : κ ⊆ δ ∪ κ := fun z hz => mem_union.2 (.inr hz)
    exact ⟨nonempty_iff.2 ⟨∅, h1 _ ((h.size κ rfl).2.1 _ empty_mem_omega)⟩,
      fun _ hκ => Option.some.inj hκ ▸ leC_of_subset h1⟩
  obtain ⟨h1, h2⟩ : OnLevel G (δ ∪ κ) (pkEq (δ ∪ κ) κ) := onLevel_subs hG
    (union_mem_Vs h.lim (ord_mem_Vs h.lim hδ) (ord_mem_Vs h.lim hκ)) hf
  have h3 := j_wf_iff_onLevel (β := β) h1 (h.lim.1.mem hδ)
    (h2.symm ▸ fun z hz => mem_union.2 (.inl hz))
  rwa [h2] at h3

/-- **Exercise 1.13** (`ex:1.13-succ`). For a generic embedding `j` induced by `ℚ^κ_{<α}`, the
ordinal `j(κ⁺)` is at least `α`: it contains all ordinals below `α`. The argument is that `δ < α` is
represented by `Y ↦ ot(Y ∩ δ)`, whose values are less than `κ⁺` because `|Y| = κ`. -/
theorem exercise1_13_succ {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) {δ : V}
    (hδ : δ ∈ α) : wf G δ ∈ (uf G).j (csucc κ) := by
  obtain ⟨a, ha, h1⟩ := gen_exists_subset G (ord_mem_Vs h.lim hδ)
  have hδ' := h.lim.1.mem hδ
  refine (up_j_wf_iff (P := fun _ c => c 1 ∈ c 0) (by prove_up) ha hδ' h1).2
    ((onLevel_sep_iff ha (D := fun Y => ot (Y ∩ δ) ∈ csucc κ)).2 ⟨a, ha, .refl a, fun Y hY => ?_⟩)
  have h2 := ((mem_tow_some.1 (gen_mem_tow ha)).2.2 Y hY).1
  rw [inter_eq_left_of (subset_sUnion hY)]
  exact (ot_mem_csucc_iff fun x hx => hδ'.mem (mem_inter.1 hx).2).2
    ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h2)

end Larson2012
