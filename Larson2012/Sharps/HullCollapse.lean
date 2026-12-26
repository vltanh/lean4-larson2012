module

public import Larson2012.Basic.SetTheory.DefinableHulls
public import Larson2012.Sharps.FiniteParameters
public import Larson2012.Sharps.Frames

/-!
# Hulls in the levels of `L(A)` and their collapse (Section 7)

Let `L_γ(A)` be a model of ZF, let `A` satisfy the conditions `IsBase`, and let `A ⊆ S ⊆ L_γ(A)`.

* `mem_Sat_dhull_iff`: the hull of the definable elements of `L_γ(A)`, with parameters from `S`, is
  an elementary submodel. In `L_γ(A)` every set is ordinal definable from `A` and a finite sequence
  of elements of `A`, so a formula with parameters from the hull that has a solution has one in the
  hull: the first solution that is ordinal definable from a suitable finite sequence.
* `exists_collapse_dhull`: the transitive collapse of the hull is a level `L_β(A)`, and it fixes the
  elements of `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A M S a c s x y γ : V}

/-- Two sets that are ordinal definable from `a` are comparable in the order of the definitions. -/
theorem ODLt.connected (hx : IsOD a x) (hy : IsOD a y) (h : x ≠ y) : ODLt a x y ∨ ODLt a y x := by
  obtain ⟨z, hz, -, h1⟩ := exists_oDLt_least (S := upair x y) (a := a)
    ⟨x, mem_upair.2 (.inl rfl), hx⟩
  rcases mem_upair.1 hz with rfl | rfl
  · exact .inl (h1 y (mem_upair.2 (.inr rfl)) h.symm)
  · exact .inr (h1 x (mem_upair.2 (.inl rfl)) h)

/-- **The Skolem functions.** If a formula has a solution in the model `M` of ZF that is ordinal
definable from `a`, then a formula defines one of its solutions from the parameters and `a`: the
first solution in the order of the definitions from `a`. -/
theorem exists_defBy_solution (hZ : IsZFs M) [IsZF (setSub M)] (hc : c ∈ Vs (omega : V))
    (hs : s ∈ FinSeq M) {a y : setSub M} (hy : IsOD a y) (hy' : snoc s y ∉ Sat M c) :
    ∃ d x, d ∈ Vs (omega : V) ∧ DefBy M d (snoc s a) x ∧ snoc s x ∉ Sat M c := by
  -- the first solution
  have hD : (sep M fun z => snoc s z ∈ Sat M (cNot c)) ∈ PDef M :=
    mem_PDef.2 ⟨fun z hz => ((mem_sep (by prove_def)).1 hz).1, _, cNot_mem hc, s, hs, fun x hx => by
      rw [mem_sep]; tauto⟩
  have hN : ∀ {z : V}, z ∈ M → (snoc s z ∈ Sat M (cNot c) ↔ snoc s z ∉ Sat M c) := fun hz =>
    mem_Sat_cNot (snoc_mem_FinSeq hs hz)
  obtain ⟨x, hx, hxO, h1⟩ := exists_oDLt_least_of_sep (V := setSub M) (a := a)
    (P := fun z : setSub M => snoc s (z : V) ∉ Sat M c) ⟨y, hy', hy⟩ fun ρ _ => by
      refine ⟨⟨_, (hZ.2.2.2.2.2 _ hD).1 _ (Vs ρ).2⟩, fun z => ?_⟩
      rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
      change (z : V) ∈ (Vs ρ : setSub M).val ∩ _ ↔ _
      rw [mem_inter, mem_sep, hN z.2]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, z.2, h.2⟩⟩
  -- its definition
  have hk := (mem_FinSeq_dom hs).1
  have hself : ∀ i : V, i ∈ succ i := fun i => mem_succ.2 (.inr rfl)
  have hup : ∀ {i j : V}, i ∈ j → i ∈ succ j := fun h => mem_succ.2 (.inl h)
  have hid : ∀ {m : V}, (∀ i, i ∈ dom s → i ∈ m) → IsFunc (lam (dom s) fun i => i) (dom s) m :=
    fun h => (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact h i hi
  have hk1 := succ_mem_omega hk
  have hk2 := succ_mem_omega hk1
  have hk3 := succ_mem_omega hk2
  obtain ⟨c₁, hc₁, k1⟩ := exists_rename_snoc hc hk hk1 (hid fun i hi => hup hi)
  obtain ⟨c₂, hc₂, k2⟩ := exists_rename_snoc hc hk hk2 (hid fun i hi => hup (hup hi))
  obtain ⟨φ, hφ⟩ : UP.{u} fun B (v : Fin 2 → B) => IsOD (v 0) (v 1) := by prove_up
  obtain ⟨ψ, hψ⟩ := up_oDLt.{u}
  obtain ⟨o, ho, k3⟩ := exists_code_at φ hk2 (v := ![dom s, succ (dom s)]) fun i => by
    fin_cases i <;> [exact hup (hself _); exact hself _]
  obtain ⟨l, hl, k4⟩ := exists_code_at ψ hk3
    (v := ![dom s, succ (succ (dom s)), succ (dom s)]) fun i => by
      fin_cases i <;> [exact hup (hup (hself _)); exact hself _; exact hup (hself _)]
  refine ⟨cAnd (cNot c₁) (cAnd o (cAll (cImp (cNot c₂) (cNot l)))), x, cAnd_mem (cNot_mem hc₁)
    (cAnd_mem ho (cAll_mem (cImp_mem (cNot_mem hc₂) (cNot_mem hl)))), ⟨x.2, fun z hz => ?_⟩, hx⟩
  obtain ⟨z, rfl⟩ : ∃ z' : setSub M, (z' : V) = z := ⟨⟨z, hz⟩, rfl⟩
  have hsa := snoc_mem_FinSeq hs a.2
  have hsz := snoc_mem_FinSeq hsa z.2
  have da : dom (snoc s (a : V)) = succ (dom s) := dom_snoc hs a.2
  have dz : dom (snoc (snoc s (a : V)) z) = succ (succ (dom s)) := by rw [dom_snoc hsa z.2, da]
  have va : app (snoc (snoc s (a : V)) z) (dom s) = a := by
    rw [app_snoc hsa z.2 (da ▸ hself _), app_snoc_dom hs a.2]
  have vz : app (snoc (snoc s (a : V)) z) (succ (dom s)) = z := by
    rw [← da, app_snoc_dom hsa z.2]
  have e1 : snoc s (z : V) ∈ Sat M c ↔ snoc (snoc s (a : V)) z ∈ Sat M c₁ :=
    k1 M s _ z hs hsa z.2 rfl da fun i hi => by rw [app_lam hi, app_snoc hs a.2 hi]
  have e3 : snoc (snoc s (a : V)) z ∈ Sat M o ↔ IsOD a z := by
    have h2 : IsOD a z ↔ RIn M φ fun i => ((![a, z] i : setSub M) : V) :=
      (hφ ⟨setSub M⟩ ![a, z]).trans (SetModel.rIn_iff φ _).symm
    rw [k3 M _ hsz dz, h2]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> [exact va; exact vz]
  have e4 : ∀ w : setSub M, (snoc (snoc (snoc s (a : V)) z) w ∈ Sat M c₂ ↔
      snoc s (w : V) ∈ Sat M c) ∧
        (snoc (snoc (snoc s (a : V)) z) w ∈ Sat M l ↔ ODLt a w z) := fun w => by
    have hsw := snoc_mem_FinSeq hsz w.2
    have dw : dom (snoc (snoc (snoc s (a : V)) z) w) = succ (succ (succ (dom s))) := by
      rw [dom_snoc hsz w.2, dz]
    refine ⟨(k2 M s _ w hs hsz w.2 rfl dz fun i hi => ?_).symm, ?_⟩
    · rw [app_lam hi, app_snoc hsa z.2 (da ▸ hup hi), app_snoc hs a.2 hi]
    · have h2 : ODLt a w z ↔ RIn M ψ fun i => ((![a, w, z] i : setSub M) : V) :=
        (hψ ⟨setSub M⟩ ![a, w, z]).trans (SetModel.rIn_iff ψ _).symm
      rw [k4 M _ hsw dw, h2]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i
      · exact (app_snoc hsz w.2 (by rw [dz]; exact hup (hself (dom s)))).trans va
      · exact (congrArg _ dz.symm).trans (app_snoc_dom hsz w.2)
      · exact (app_snoc hsz w.2 (by rw [dz]; exact hself (succ (dom s)))).trans vz
  rw [mem_Sat_cAnd hsz, mem_Sat_cAnd hsz, mem_Sat_cNot hsz, ← e1, e3, mem_Sat_cAll hsz]
  have key : (∀ w, w ∈ M → snoc (snoc (snoc s (a : V)) z) w ∈ Sat M (cImp (cNot c₂) (cNot l))) ↔
      ∀ w : setSub M, snoc s (w : V) ∉ Sat M c → ¬ ODLt a w z := by
    have h2 : ∀ w : setSub M, (snoc (snoc (snoc s (a : V)) z) w ∈
        Sat M (cImp (cNot c₂) (cNot l)) ↔ (snoc s (w : V) ∉ Sat M c → ¬ ODLt a w z)) := fun w => by
      have hsw := snoc_mem_FinSeq hsz w.2
      rw [mem_Sat_cImp hsw, mem_Sat_cNot hsw, mem_Sat_cNot hsw, (e4 w).1, (e4 w).2]
    exact ⟨fun h w => (h2 w).1 (h w w.2), fun h w hw => (h2 ⟨w, hw⟩).2 (h ⟨w, hw⟩)⟩
  rw [key]
  constructor
  · rintro ⟨h2, h3, h4⟩
    by_contra h5
    rcases ODLt.connected h3 hxO fun h => h5 (congrArg _ h) with h6 | h6
    · exact h1 z h2 h6
    · exact h4 x hx h6
  · intro h2
    obtain rfl := Subtype.ext h2
    exact ⟨hx, hxO, h1⟩

/-- **The hull of definable elements is an elementary submodel** of `L_γ(A)`. -/
theorem mem_Sat_dhull_iff (hA : IsBase A) (hγ : IsOrd γ) (hZ : IsZFs (Lv A γ)) (hAS : A ⊆ S)
    (hS : S ⊆ Lv A γ) : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (dhull (Lv A γ) S) →
      (s ∈ Sat (dhull (Lv A γ) S) c ↔ s ∈ Sat (Lv A γ) c) := by
  refine mem_Sat_iff_of_witness dhull_subset fun c hc s hs ⟨y, hy, hy'⟩ => ?_
  have := hZ.isZF
  have hAH := Subset.trans hAS (subset_dhull hS)
  -- the set `A` belongs to the hull
  have hA' : A ∈ dhull (Lv A γ) S := by
    obtain ⟨d, p, hd, hp, h⟩ := hA.defn
    exact mem_dhull.2 ⟨d, p, hd, FinSeq_mono hAS _ hp, h γ hγ hZ⟩
  let A' : setSub (Lv A γ) := ⟨A, self_mem_Lv A γ⟩
  let e := setEmb hZ.1
  -- the solution `y` is definable from `A` and a finite sequence of elements of `A`
  obtain ⟨r, hr, h1⟩ := exists_isOD_of_inL (A := A') (fun a ha x hx => by
    rw [← e.mem_iff, ← e.mem_iff (y := Vs omega), e.map_Vs_omega]
    exact hA.elem _ (e.mem_iff.2 ha) _ (e.mem_iff.2 hx)) (hZ.inL hγ (self_mem_Lv A γ) ⟨y, hy⟩)
  have hr' : (r : V) ∈ FinSeq A := by
    have h2 := e.mem_iff.2 hr
    rwa [e.map_FinSeq] at h2
  obtain ⟨d, x, hd, hx, h2⟩ := exists_defBy_solution hZ hc (FinSeq_mono dhull_subset _ hs) h1 hy'
  refine ⟨x, mem_dhull_of_defBy hS hd (snoc_mem_FinSeq hs ?_) hx, h2⟩
  have h3 := opair_mem_dhull hZ hS hA' (FinSeq_subset_dhull hZ hS _ (FinSeq_mono hAH _ hr'))
  rwa [show ((opair A' r : setSub (Lv A γ)) : V) = opair A r from e.map_opair A' r]

/-- **The collapse of the hull is a level of `L(A)`.** There is an elementary correspondence `ρ`
between `L_γ(A)` and a level `L_β(A)` that is a model of ZF. Its domain is the hull, its range is
`L_β(A)`, and it is the identity on `A`. -/
theorem exists_collapse_dhull (hA : IsBase A) (hγ : IsOrd γ) (hZ : IsZFs (Lv A γ)) (hAS : A ⊆ S)
    (hS : S ⊆ Lv A γ) : ∃ β ρ, IsOrd β ∧ IsZFs (Lv A β) ∧ Cor (Lv A γ) (Lv A β) ρ ∧
      (∀ x, (∃ y, opair x y ∈ ρ) ↔ x ∈ dhull (Lv A γ) S) ∧
      (∀ y, y ∈ Lv A β → ∃ x, opair x y ∈ ρ) ∧ ∀ a, a ∈ A → opair a a ∈ ρ := by
  obtain ⟨H, hH⟩ : ∃ H, H = dhull (Lv A γ) S := ⟨_, rfl⟩
  have hHM : H ⊆ Lv A γ := hH ▸ dhull_subset
  obtain ⟨hN, hC⟩ := cor_col (H := H) (isTrans_Lv A γ) hHM (hH ▸ empty_mem_dhull hZ hS)
    (hH ▸ mem_Sat_dhull_iff hA hγ hZ hAS hS)
  have hρ : ∀ {x y : V}, opair x y ∈ repl H (fun x => opair x (col H x)) ↔ x ∈ H ∧ y = col H x :=
    fun {x y} => by
      rw [mem_repl (by prove_def)]
      constructor
      · rintro ⟨z, hz, h1⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact ⟨hz, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have honto : ∀ y, y ∈ repl H (col H) →
      ∃ x, opair x y ∈ repl H fun x => opair x (col H x) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact ⟨x, hρ.2 ⟨hx, rfl⟩⟩
  -- the collapse fixes the elements of `A`, the hereditarily finite sets and `A`
  have hAH : A ⊆ H := hH ▸ Subset.trans hAS (subset_dhull hS)
  have hT : IsTrans (A ∪ Vs omega) := fun x hx y hy => by
    rcases mem_union.1 hx with hx | hx
    · exact mem_union.2 (hA.elem x hx y hy)
    · exact mem_union.2 (.inr (isTrans_Vs isOrd_omega x hx y hy))
  have hTH : A ∪ Vs omega ⊆ H := fun x hx => (mem_union.1 hx).elim (hAH x) fun h =>
    hH ▸ Vs_omega_subset_dhull hZ hS _ h
  have hfix : ∀ y, y ⊆ A ∪ Vs omega → col H y = y := fun y hy => col_eq_self hT hTH hy
  have hA' : A ∈ H := by
    obtain ⟨d, p, hd, hp, h⟩ := hA.defn
    exact hH ▸ mem_dhull.2 ⟨d, p, hd, FinSeq_mono hAS _ hp, h γ hγ hZ⟩
  have hfA : opair A A ∈ repl H fun x => opair x (col H x) :=
    hρ.2 ⟨hA', (hfix A fun z hz => mem_union.2 (.inl hz)).symm⟩
  -- the collapse is a model of ZF
  have hNZ : IsZFs (repl H (col H)) := by
    refine isZFs_of_local hN ?_ fun s hs => ?_
    · have h1 := mem_repl_of_mem (F := col H) (hH ▸ omega_mem_dhull hZ hS : omega ∈ H)
        (by prove_def)
      rwa [hfix omega fun z hz => mem_union.2 (.inr (mem_Vs_omega_of_mem_omega hz))] at h1
    · obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
      obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun i x =>
        opair x (app s i) ∈ repl H fun x => opair x (col H x)) hd fun i hi =>
          honto _ (hs'.app_mem hi)
      obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s) fun i => opair (app g i) (app s i) := ⟨_, rfl⟩
      have h1 : dom q = dom s := hq ▸ (isFn_lam _).dom_eq
      have h2 : ∀ i, i ∈ dom s → app q i = opair (app g i) (app s i) := fun i hi =>
        hq ▸ app_lam hi
      refine ⟨Lv A γ, _, q, hZ, hC, mem_FinSeq_of_isFunc hd
        ((hq ▸ isFn_lam _ : IsFn q (dom s)).isFunc fun i hi => h2 i hi ▸ hg i hi),
          (h1 ▸ isFn_snq q).ext hs'.isFn fun i hi => ?_⟩
      rw [app_snq_of_mem (h1.symm ▸ hi), h2 i hi, psnd_opair]
  -- the collapse satisfies `V = L(A)`
  have := hZ.isZF
  have := hNZ.isZF
  have hAN : A ∈ repl H (col H) := hC.snd_mem hfA
  obtain ⟨h1, h2⟩ := eq_Lv_of_forall_inL hNZ hAN fun x => by
    obtain ⟨w, hw⟩ := honto x x.2
    have h3 := (hC.up_iff (n := 2) (P := fun _ c => InL (c 0) (c 1)) (by prove_up)
      (c := ![⟨A, self_mem_Lv A γ⟩, ⟨w, hC.fst_mem hw⟩]) (c' := ![⟨A, hAN⟩, x]) fun i => by
        fin_cases i <;> [exact hfA; exact hw]).1 (hZ.inL hγ (self_mem_Lv A γ) _)
    exact h3
  refine ⟨_, _, h1, h2 ▸ hNZ, h2 ▸ hC, fun x => ?_, fun y hy => honto y (h2.symm ▸ hy),
    fun a ha => hρ.2 ⟨hAH a ha, (hfix a fun z hz => mem_union.2 (hA.elem a ha z hz)).symm⟩⟩
  rw [← hH]
  exact ⟨fun ⟨y, hy⟩ => (hρ.1 hy).1, fun hx => ⟨_, hρ.2 ⟨hx, rfl⟩⟩⟩

end Larson2012
