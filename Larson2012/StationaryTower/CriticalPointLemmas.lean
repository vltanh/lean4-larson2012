module

public import Larson2012.StationaryTower.CardinalConditions
public import Larson2012.StationaryTower.GenericEmbedding

/-!
# Lemmas on the critical point of the generic embedding

`isCritOf_iff_image_mem` is the step of the proof of Lemma 1.16 that is common to both towers: if
`j[λ]` is an element `u` of the generic ultrapower, then `u ∈ j(λ)` if and only if `λ` is the
critical point of `j`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012.Crit

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### The embedding of a tower ultrapower -/

section Embedding

variable (J : TowerUF V) {x y z : V}

theorem j_mem : J.j x ∈ J.j y ↔ x ∈ y :=
  up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) J ![x, y]

theorem j_inj : J.j x = J.j y ↔ x = y :=
  up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) J ![x, y]

theorem j_subset : J.j x ⊆ J.j y ↔ x ⊆ y :=
  up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) J ![x, y]

theorem j_isOrd : IsOrd (J.j x) ↔ IsOrd x :=
  up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![x]

theorem j_isCard : IsCard (J.j x) ↔ IsCard x :=
  up_j_iff (P := fun _ c => IsCard (c 0)) (by prove_up) J ![x]

theorem j_succ : J.j (succ x) = succ (J.j x) :=
  (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) J ![succ x, x]).2 rfl

theorem j_empty : J.j ∅ = ∅ :=
  (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) J ![∅]).2 rfl

theorem j_omega : J.j omega = omega :=
  (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) J ![omega]).2 rfl

theorem j_inter : J.j (x ∩ y) = J.j x ∩ J.j y :=
  (up_j_iff (P := fun _ c => c 0 = c 1 ∩ c 2) (by prove_up) J ![x ∩ y, x, y]).2 rfl

theorem j_leC : J.j x ≼ᶜ J.j y ↔ x ≼ᶜ y :=
  up_j_iff (P := fun _ c => c 0 ≼ᶜ c 1) (by prove_up) J ![x, y]

theorem j_csucc : J.j (csucc x) = csucc (J.j x) :=
  (up_j_iff (P := fun _ c => c 0 = csucc (c 1)) (by prove_up) J ![csucc x, x]).2 rfl

theorem j_pkEq : J.j (pkEq x y) = pkEq (J.j x) (J.j y) :=
  (up_j_iff (P := fun _ c => c 0 = pkEq (c 1) (c 2)) (by prove_up) J ![pkEq x y, x, y]).2 rfl

theorem ot_of_mem_j_changSet {X : J.Ult} (hX : X ∈ J.j (changSet x y)) : ot X = J.j x := by
  have h : ∀ X, X ∈ changSet x y → ot X = x := fun X hX => by
    rw [changSet, mem_sep] at hX; exact hX.2
  have h' := (up_j_iff (P := fun _ c => ∀ X, X ∈ c 0 → ot X = c 1) (by prove_up) J
    ![changSet x y, x]).2 h
  exact h' X hX

/-- Let `u` be `j[l]`, for an ordinal `l`. Then `u ∈ j(l)` if and only if `l` is the critical point
of `j`. -/
theorem isCritOf_iff_image_mem {l : V} {u : J.Ult} (hl : IsOrd l)
    (hu : ∀ z, z ∈ u ↔ ∃ x, x ∈ l ∧ z = J.j x) : u ∈ J.j l ↔ IsCritOf J.j l := by
  have hjl := (j_isOrd J).2 hl
  refine ⟨fun h => ⟨hl, fun β hβ z hz => ?_, u, h, fun γ hγ he => ?_⟩, fun h => ?_⟩
  · obtain ⟨γ, -, rfl⟩ := (hu z).1 ((hjl.mem h).1 _ ((hu _).2 ⟨β, hβ, rfl⟩) z hz)
    exact ⟨γ, (j_mem J).1 hz, rfl⟩
  · exact mem_irrefl u ((hu u).2 ⟨γ, hγ, he⟩)
  · obtain ⟨-, h1, z, hz, h2⟩ := h
    have h3 : IsOrd u := by
      refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := (hu y).1 hy
        obtain ⟨γ, hγ, rfl⟩ := h1 β hβ z hz
        exact (hu _).2 ⟨γ, hl.trans hγ hβ, rfl⟩
      · obtain ⟨β, hβ, rfl⟩ := (hu y).1 hy
        exact ((j_isOrd J).2 (hl.mem hβ)).1
    refine h3.mem_of_subset hjl (fun y hy => ?_) fun he => ?_
    · obtain ⟨β, hβ, rfl⟩ := (hu y).1 hy
      exact (j_mem J).2 hβ
    · obtain ⟨γ, hγ, rfl⟩ := (hu z).1 (he ▸ hz)
      exact h2 γ hγ rfl

end Embedding

/-! ### Successor cardinals -/

section Csucc

variable {κ x β : V}

/-- The elements of the cardinal successor of `x` are the ordinals that inject into `x`. -/
theorem mem_csucc : β ∈ csucc x ↔ IsOrd β ∧ β ≼ᶜ x := by
  obtain ⟨μ, hμ, h⟩ := exists_hartogs x
  have h1 : ¬ μ ≼ᶜ x := fun h' => mem_irrefl μ ((h μ).2 ⟨hμ.1, h'⟩)
  obtain ⟨h2, h3, h4⟩ := lst_spec (P := fun μ => ¬ μ ≼ᶜ x) hμ.1 h1
  refine ⟨fun hβ => ⟨h2.mem hβ, not_not.1 (h4 β hβ)⟩, fun ⟨h5, h6⟩ => ?_⟩
  exact (h5.mem_or_subset h2).resolve_right fun h7 => h3 ((leC_of_subset h7).trans h6)

theorem isOrd_csucc (x : V) : IsOrd (csucc x) := isOrd_lst _

theorem not_csucc_leC (x : V) : ¬ csucc x ≼ᶜ x := fun h =>
  mem_irrefl _ (mem_csucc.2 ⟨isOrd_csucc x, h⟩)

theorem isCard_csucc (x : V) : IsCard (csucc x) := ⟨isOrd_csucc x, fun _ hα h =>
  not_csucc_leC x (h.trans (mem_csucc.1 hα).2)⟩

theorem self_mem_csucc (hκ : IsOrd κ) : κ ∈ csucc κ := mem_csucc.2 ⟨hκ, .refl κ⟩

theorem subset_csucc (hκ : IsOrd κ) : κ ⊆ csucc κ := (isOrd_csucc κ).1 _ (self_mem_csucc hκ)

theorem smallCard_csucc (hω : omega ≼ᶜ x) : SmallCard (csucc x) := by
  obtain ⟨μ, hμ, h⟩ := exists_succCard hω
  have : csucc x = μ := ext fun β => mem_csucc.trans (h β).symm
  exact this ▸ hμ

theorem singleton_leC (a : V) (h : ∅ ∈ x) : upair a a ≼ᶜ x :=
  leC_of (F := fun _ => ∅) (fun _ _ => h) fun b c hb hc _ => by
    rw [mem_upair, or_self] at hb hc; rw [hb, hc]

/-- An infinite cardinal is a limit ordinal. -/
theorem isLim_of_isCard (hκ : IsCard κ) (hω : omega ⊆ κ) : IsLim κ := by
  refine ⟨hκ.1, ⟨∅, hω _ empty_mem_omega⟩, fun β hβ => ?_⟩
  refine (IsOrd.succ (hκ.1.mem hβ)).mem_of_subset hκ.1 (fun z hz => ?_) fun he => ?_
  · rcases mem_succ.1 hz with hz | rfl
    · exact hκ.1.trans hz hβ
    · exact hβ
  · refine hκ.2 β hβ (he ▸ ?_)
    have h1 := hκ.1.mem hβ
    have h2 : omega ⊆ β := by
      rcases isOrd_omega.mem_or_subset h1 with h | h
      · exact h1.1 _ h
      · rcases (h1.subset_iff isOrd_omega).1 h with h | rfl
        · exact (mem_irrefl κ (hω _ (he ▸ succ_mem_omega h))).elim
        · exact Subset.refl _
    exact union_leC_ord h1 h2 (.refl β) (singleton_leC β (h2 _ empty_mem_omega))

/-- For an infinite cardinal `κ`, every element of `κ⁺` is in a subset of `κ⁺` of order type `κ`. -/
theorem exists_ot_eq (hκ : IsOrd κ) (hω : omega ⊆ κ) (hβ : β ∈ csucc κ) :
    ∃ X, X ⊆ csucc κ ∧ ot X = κ ∧ β ∈ X := by
  rcases (mem_csucc.1 hβ).1.mem_or_subset hκ with h | h
  · exact ⟨κ, subset_csucc hκ, col_eq_self hκ.1 (Subset.refl κ) (Subset.refl κ), h⟩
  · -- the first `κ` elements of `κ⁺ ∖ β`
    let A : V := csucc κ \ β
    have hA : ∀ a, a ∈ A → IsOrd a := fun a ha => (isOrd_csucc κ).mem (mem_sdiff.1 ha).1
    have h1 : ¬ col A A ⊆ κ := fun h1 => not_csucc_leC κ <| by
      have h2 : A ≼ᶜ κ := leC_of (F := col A) (fun a ha => h1 _ (col_mem_col ha ha))
        fun a b ha hb => (isExt_of_isOrd hA).col_inj ha hb
      refine (leC_of_subset fun z hz => ?_).trans (union_leC_ord hκ hω (mem_csucc.1 hβ).2 h2)
      by_cases hz' : z ∈ β
      · exact mem_union.2 (.inl hz')
      · exact mem_union.2 (.inr (mem_sdiff.2 ⟨hz, hz'⟩))
    obtain ⟨a, haA, -, ha⟩ := mem_col.1 ((hκ.mem_or_subset (isOrd_otp hA)).resolve_right h1)
    have hβO := (mem_csucc.1 hβ).1
    refine ⟨A ∩ a, fun z hz => (mem_sdiff.1 (mem_inter.1 hz).1).1, ?_,
      mem_inter.2 ⟨mem_sdiff.2 ⟨hβ, mem_irrefl β⟩, ?_⟩⟩
    · exact ((hA a haA).col_eq_otp (m := A)).symm.trans ha.symm
    · refine ((hA a haA).mem_or_subset hβO).elim (fun h2 => ((mem_sdiff.1 haA).2 h2).elim)
        fun h2 => hβO.mem_of_subset (hA a haA) h2 fun he => ?_
      subst he
      obtain ⟨y, hy, hyA, -⟩ := mem_col.1 (ha ▸ hω _ empty_mem_omega)
      exact (mem_sdiff.1 hyA).2 hy

/-- `⋃ [κ⁺]^κ = κ⁺`. -/
theorem sUnion_pkEq_csucc {α : V} (h : Suits (some κ) α) :
    sUnion (pkEq (csucc κ) κ) = csucc κ := by
  have hκ := (h.size κ rfl).1.1
  refine h.sUnion_subs (X := csucc κ) ⟨nonempty_iff.2 ⟨κ, self_mem_csucc hκ⟩, fun κ' hκ' => ?_⟩
  obtain rfl := Option.some.inj hκ'
  exact leC_of_subset (subset_csucc hκ)

end Csucc

/-! ### Conditions in the generic filter -/

section Filter

variable {o : Option V} {α a b c x : V} {h : Suits o α} (G : Generic (towF o α h))

theorem mem_of_pr (ha : a ∈ G) (hb : b ∈ tow o α) (hab : Pr a b) : b ∈ G :=
  G.up ha (le_towF.2 ⟨G.mem_P ha, hb, hab⟩)

/-- `j[X] ∩ j(l) = j[l]` for `l ⊆ X`. -/
theorem mem_im_inter {X l : V} (hX : X ∈ Vs α) (hl : l ⊆ X) (z : (uf G).Ult) :
    z ∈ im G X ∩ (uf G).j l ↔ ∃ x, x ∈ l ∧ z = (uf G).j x := by
  rw [mem_inter, lemma1_11_1_im G hX]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, h⟩
    exact ⟨x, (j_mem _).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hl x hx, rfl⟩, (j_mem _).2 hx⟩

theorem sUnion_mem_Vs_of_mem (ha : a ∈ G) : sUnion a ∈ Vs α :=
  sUnion_mem_Vs h.lim (mem_tow.1 (G.mem_P ha)).1

/-- A subset of a condition `c ∈ G` that contains the traces on `⋃ c` of the elements of some
`b ≤ c` in `G` belongs to `G`, and it has the same union as `c`. -/
theorem mem_of_trace (hc : c ∈ G) (hb : b ∈ G) (hbc : Pr b c) {d : V} (hd : d ⊆ c)
    (h' : ∀ x, x ∈ b → x ∩ sUnion c ∈ d) : OnLevel G (sUnion c) d := by
  have hU : sUnion d = sUnion c := Subset.antisymm (sUnion_mono hd) fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 (hbc.1 z hz)
    exact mem_sUnion.2 ⟨_, h' x hx, mem_inter.2 ⟨hzx, hz⟩⟩
  have hsb := (mem_tow.1 (G.mem_P hb)).2.1
  have hsc := (mem_tow.1 (G.mem_P hc)).2.1
  have hst : Stat d := by
    have h1 := (lemma1_3_1 hsc.1 hbc.1 hsb).2.2
    refine ⟨by rw [hU]; exact hsc.1, fun x hx => mem_power.2 (subset_sUnion hx), fun e he => ?_⟩
    rw [hU] at he
    obtain ⟨A, hA, hAe⟩ := h1 e he
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hA
    exact ⟨_, h' x hx, hAe⟩
  exact ⟨mem_of_pr G hb (mem_tow_of_subset h.lim (G.mem_P hc) hd hst hU)
    ⟨by rw [hU]; exact hbc.1, fun x hx => by rw [hU]; exact h' x hx⟩, hU⟩

/-- A definable property of the elements of a condition `c ∈ G`, or its negation, defines a
condition in `G` with the same union. -/
theorem sep_mem_or (hc : c ∈ G) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    OnLevel G (sUnion c) (sep c D) ∨ OnLevel G (sUnion c) (sep c fun x => ¬ D x) := by
  obtain ⟨b, hb, hbc, h1⟩ := (uf G).ultra c hc (sep c D)
  have hsub : ∀ {E : V → Prop}, (DP fun c : Fin 1 → V => E (c 0)) → sep c E ⊆ c :=
    fun hE x hx => ((mem_sep hE).1 hx).1
  rcases h1 with h1 | h1
  · exact .inl (mem_of_trace G hc hb hbc (hsub hD) h1)
  · refine .inr (mem_of_trace G hc hb hbc (hsub hD.not) fun x hx => ?_)
    exact (mem_sep hD.not).2 ⟨hbc.2 x hx, fun h2 => h1 x hx ((mem_sep hD).2 ⟨hbc.2 x hx, h2⟩)⟩

/-- **Łoś's theorem for `j[⋃ c]`.** The set of the `x ∈ c` with the property `P(x, p)` belongs to
`G` with the same union as `c`, if and only if `P(j[⋃ c], j(p))` holds in the generic ultrapower. -/
theorem sep_mem_iff (hc : c ∈ G) {P : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hP : UP.{u} P)
    (p : V) : OnLevel G (sUnion c) (sep c fun x => P ⟨V⟩ ![x, p]) ↔
      P ⟨(uf G).Ult⟩ ![im G (sUnion c), (uf G).j p] := by
  have hD : ∀ {Q : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop}, UP.{u} Q →
      DP fun d : Fin 1 → V => Q ⟨V⟩ ![d 0, p] := fun {Q} hQ => by
    refine DP.congr (P := fun d : Fin 1 → V => Q ⟨V⟩ fun i => (![fun c => c 0, fun _ => p] :
      Fin 2 → (Fin 1 → V) → V) i d) ((hQ.dp ⟨V⟩).subst fun i => ?_)
      fun d => iff_of_eq (congrArg _ (funext fun i => ?_))
    · fin_cases i
      · exact .var 0
      · exact .const p
    · fin_cases i <;> rfl
  have key : ∀ {Q : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop}, UP.{u} Q →
      sep c (fun x => Q ⟨V⟩ ![x, p]) ∈ G → sUnion (sep c fun x => Q ⟨V⟩ ![x, p]) = sUnion c →
      Q ⟨(uf G).Ult⟩ ![im G (sUnion c), (uf G).j p] := fun {Q} hQ h1 h2 => by
    have h3 := (lemma1_11_3 G (G.mem_P h1)).1 h1
    rw [h2] at h3
    have h4 : UP.{u} fun A (c : Fin 2 → A) => ∀ x, x ∈ c 0 → Q A ![x, c 1] := by
      refine UP.all ((UP.mem (.var 2) (.var 0)).imp ?_)
      refine (hQ.rename ![2, 1]).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i <;> rfl
    have h5 : ∀ x, x ∈ sep c (fun x => Q ⟨V⟩ ![x, p]) → Q ⟨V⟩ ![x, p] :=
      fun x hx => ((mem_sep (hD hQ)).1 hx).2
    exact (up_j_iff h4 (uf G) ![sep c (fun x => Q ⟨V⟩ ![x, p]), p]).2 h5 _ h3
  refine ⟨fun h1 => key hP h1.1 h1.2, fun h1 =>
    (sep_mem_or G hc (hD hP)).resolve_right fun h2 => ?_⟩
  exact key hP.not h2.1 h2.2 h1

/-- If `j(δ) ≠ j[δ]` for an ordinal `δ < α`, then `j` has a critical point `l ≤ δ`. In the generic
ultrapower let `γ` be the least ordinal that is not in `j[δ]`. Then `j(l)` is the least element of
`j[δ] ∪ {j(δ)}` above `γ`, and `j[δ] ∩ j(l) = γ`. -/
theorem exists_isCritOf {δ : V} (hδ : δ ∈ α) {z : (uf G).Ult} (hz : z ∈ (uf G).j δ)
    (hz' : ∀ γ, γ ∈ δ → z ≠ (uf G).j γ) : ∃ l, l ⊆ δ ∧ IsCritOf (uf G).j l := by
  have hδO : IsOrd δ := h.lim.1.mem hδ
  have hV : δ ∈ Vs α := ord_mem_Vs h.lim hδ
  have hjO := (j_isOrd (uf G)).2 hδO
  have hu := lemma1_11_1_im G hV
  have hzu : z ∉ im G δ := fun h => by
    obtain ⟨γ, hγ, rfl⟩ := (hu z).1 h; exact hz' γ hγ rfl
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun x => x ∉ im G δ) (hjO.mem hz) hzu
  have h4 := lst_subset (P := fun x => x ∉ im G δ) (hjO.mem hz) hzu
  generalize lst (fun x => x ∉ im G δ) = γ at h1 h2 h3 h4
  have h5 : γ ∈ (uf G).j δ := h1.mem_of_subset_of_mem hjO h4 hz
  have h6 : γ ∈ (uf G).j δ ∧ ((uf G).j δ ∈ im G δ ∨ (uf G).j δ = (uf G).j δ) := ⟨h5, .inr rfl⟩
  obtain ⟨h7, h8, h9⟩ :=
    lst_spec (P := fun x => γ ∈ x ∧ (x ∈ im G δ ∨ x = (uf G).j δ)) hjO h6
  generalize lst (fun x => γ ∈ x ∧ (x ∈ im G δ ∨ x = (uf G).j δ)) = β at h7 h8 h9
  obtain ⟨l, hl, rfl⟩ : ∃ l, l ⊆ δ ∧ β = (uf G).j l := by
    rcases h8.2 with h | h
    · obtain ⟨l, hl, rfl⟩ := (hu β).1 h
      exact ⟨l, hδO.1 l hl, rfl⟩
    · exact ⟨δ, Subset.refl δ, h⟩
  have h10 : im G δ ∩ (uf G).j l = γ := ext fun y => by
    rw [mem_inter]
    refine ⟨fun ⟨hy, hyl⟩ => ?_, fun hy => ⟨not_not.1 (h3 y hy), h7.trans hy h8.1⟩⟩
    refine ((h7.mem hyl).mem_or_subset h1).resolve_right fun h => h9 y hyl ⟨?_, .inl hy⟩
    exact h1.mem_of_subset (h7.mem hyl) h fun he => h2 (he ▸ hy)
  refine ⟨l, hl, (isCritOf_iff_image_mem _ ((j_isOrd _).1 h7) (mem_im_inter G hV hl)).1 ?_⟩
  rw [h10]; exact h8.1

/-- **Lemma 1.16**, second part, for an ordinal `l ≤ κ⁺`: `j[κ⁺] ∩ j(l) = j[l]` is an element of
`j(l)` if and only if `l` is the critical point. -/
theorem onLevel_iff_isCritOf {κ l : V} {h : Suits (some κ) α} (G : Generic (towF (some κ) α h))
    (hG : pkEq (csucc κ) κ ∈ G) (hl : IsOrd l) (hlκ : l ⊆ csucc κ) (hα : csucc κ ∈ α) :
    OnLevel G (csucc κ) (sep (pkEq (csucc κ) κ) fun X => X ∩ l ∈ l) ↔ IsCritOf (uf G).j l := by
  have h3 := sep_mem_iff G hG (P := fun _ c => c 0 ∩ c 1 ∈ c 1) (by prove_up) l
  rw [sUnion_pkEq_csucc h] at h3
  rw [← isCritOf_iff_image_mem _ hl (mem_im_inter G (ord_mem_Vs h.lim hα) hlκ)]
  exact h3

end Filter

end Larson2012.Crit
