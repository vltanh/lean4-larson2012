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

/-- Let `X` contain the ordinal `γ` and not all elements of `γ`. Then `X ∩ β ∈ β` for some
`β ∈ X`, namely the least element of `X` above the least ordinal that is not in `X`. -/
theorem exists_gap {W : Type u} [L.Structure W] [IsZF W] {X γ : W} (hγ : IsOrd γ)
    (hγX : γ ∈ X) (h : ¬ γ ⊆ X) :
    ∃ β, β ∈ X ∧ IsOrd β ∧ β ⊆ γ ∧ X ∩ β ∈ β := by
  obtain ⟨z, hz, hzX⟩ : ∃ z, z ∈ γ ∧ z ∉ X := by
    by_contra hcon; push Not at hcon; exact h hcon
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun x => x ∉ X) (hγ.mem hz) hzX
  have h4 := lst_subset (P := fun x => x ∉ X) (hγ.mem hz) hzX
  generalize lst (fun x => x ∉ X) = ξ at h1 h2 h3 h4
  have h5 : ξ ∈ γ ∧ γ ∈ X := ⟨h1.mem_of_subset_of_mem hγ h4 hz, hγX⟩
  obtain ⟨h6, ⟨h7, h8⟩, h9⟩ := lst_spec (P := fun x => ξ ∈ x ∧ x ∈ X) hγ h5
  have h10 := lst_subset (P := fun x => ξ ∈ x ∧ x ∈ X) hγ h5
  generalize lst (fun x => ξ ∈ x ∧ x ∈ X) = β at h6 h7 h8 h9 h10
  refine ⟨β, h8, h6, h10, ?_⟩
  have h11 : X ∩ β = ξ := ext fun y => by
    rw [mem_inter]
    refine ⟨fun ⟨hy, hyβ⟩ => ?_, fun hy => ⟨not_not.1 (h3 y hy), h6.trans hy h7⟩⟩
    refine ((h6.mem hyβ).mem_or_subset h1).resolve_right fun h => h9 y hyβ ⟨?_, hy⟩
    exact h1.mem_of_subset (h6.mem hyβ) h fun he => h2 (he ▸ hy)
  rw [h11]; exact h7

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

/-- `j(A) = j[A]`: all elements of `j(A)` are in the range of `j`. -/
def Full (A : V) : Prop := ∀ z, z ∈ J.j A → ∃ x, x ∈ A ∧ z = J.j x

/-- An element of `j(A)` that `j(i)` maps to a point `j(y)` is in `j[A]`, for an injection `i`
on `A`. -/
theorem exists_eq_j_of_app {A B i y : V} (hi : IsInj i A B) {z : J.Ult} (hz : z ∈ J.j A)
    (he : app (J.j i) z = J.j y) : ∃ x, x ∈ A ∧ z = J.j x := by
  have hj : IsInj (J.j i) (J.j A) (J.j B) :=
    (up_j_iff (P := fun _ c => IsInj (c 0) (c 1) (c 2)) (by prove_up) J ![i, A, B]).2 hi
  have h1 : J.j y ∈ ran (J.j i) := mem_ran.2 ⟨z, he ▸ hj.1.opair_app_mem hz⟩
  have h2 : y ∈ ran i :=
    (up_j_iff (P := fun _ c => c 0 ∈ ran (c 1)) (by prove_up) J ![y, i]).1 h1
  obtain ⟨x, hx⟩ := mem_ran.1 h2
  have hxA : x ∈ A := (opair_mem_prod.1 (hi.1.1 _ hx)).1
  have h3 : J.j y = app (J.j i) (J.j x) :=
    (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) J ![y, i, x]).2
      ((hi.1.opair_mem_iff hxA).1 hx)
  exact ⟨x, hxA, hj.2 _ _ hz ((j_mem J).2 hxA) (he.trans h3)⟩

variable {J} in
/-- If `B` is at least as large as `A` and `j(B) = j[B]`, then `j(A) = j[A]`. -/
theorem full_of_leC {A B : V} (h : A ≼ᶜ B) (hB : Full J B) : Full J A := fun z hz => by
  obtain ⟨i, hi⟩ := h
  have hj : IsFunc (J.j i) (J.j A) (J.j B) :=
    (up_j_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) J ![i, A, B]).2 hi.1
  obtain ⟨y, -, he⟩ := hB _ (hj.app_mem hz)
  exact exists_eq_j_of_app J hi hz he

/-- If `j[δ]` is an element of the ultrapower and `j(δ) ≠ j[δ]`, for an ordinal `δ`, then `j` has a
critical point `l ≤ δ`. In the ultrapower, `j(l)` is the least element of `j[δ] ∪ {j(δ)}` above the
least ordinal that is not in `j[δ]`. -/
theorem exists_isCritOf {δ : V} {u : J.Ult} (hδ : IsOrd δ)
    (hu : ∀ z, z ∈ u ↔ ∃ x, x ∈ δ ∧ z = J.j x) (h : ¬ Full J δ) :
    ∃ l, l ⊆ δ ∧ IsCritOf J.j l := by
  have hX : ∀ z, z ∈ u ∪ upair (J.j δ) (J.j δ) ↔ z ∈ u ∨ z = J.j δ := fun z => by simp
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_gap ((j_isOrd J).2 hδ) ((hX _).2 (.inr rfl)) fun h' => by
    refine h fun z hz => (hu z).1 (((hX z).1 (h' z hz)).resolve_right fun he => ?_)
    exact mem_irrefl _ (he ▸ hz)
  obtain ⟨l, hl, rfl⟩ : ∃ l, l ⊆ δ ∧ β = J.j l := by
    rcases (hX β).1 h1 with h | h
    · obtain ⟨l, hl, rfl⟩ := (hu β).1 h
      exact ⟨l, hδ.1 l hl, rfl⟩
    · exact ⟨δ, Subset.refl δ, h⟩
  refine ⟨l, hl, (isCritOf_iff_image_mem J ((j_isOrd J).1 h2) fun z => ?_).1 h4⟩
  rw [mem_inter, hX]
  constructor
  · rintro ⟨h5 | rfl, h6⟩
    · obtain ⟨x, -, rfl⟩ := (hu z).1 h5
      exact ⟨x, (j_mem J).1 h6, rfl⟩
    · exact (mem_irrefl _ (h3 _ h6)).elim
  · rintro ⟨x, hx, rfl⟩
    exact ⟨.inl ((hu _).2 ⟨x, hl x hx, rfl⟩), (j_mem J).2 hx⟩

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

theorem sUnion_eq_of_isLim (h : IsLim x) : sUnion x = x := ext fun z => by
  rw [mem_sUnion]
  exact ⟨fun ⟨_, hy, hz⟩ => h.1.trans hz hy, fun hz => ⟨_, h.2.2 z hz, by simp⟩⟩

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

/-! ### Stationary sets and Skolem functions -/

section Skolem

variable {M S a c f p δ : V}

/-- A set that lies above a stationary set in the order of the towers is stationary. -/
theorem stat_of_pr (hc : Stat c) (h : Pr c a) (h0 : sUnion a ≠ ∅) : Stat a := by
  refine ⟨h0, fun x hx => mem_power.2 (subset_sUnion hx), fun e he => ?_⟩
  obtain ⟨A, hA, hAe⟩ := (lemma1_3_1 h0 h.1 hc).2.2 e he
  obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hA
  exact ⟨_, h.2 x hx, hAe⟩

/-- The set `A` contains a witness `u` of `R(x, y, u)` for all `x, y ∈ A` for which there is one in
`M`. -/
def Witnessed (M A : V) (R : V → V → V → Prop) : Prop :=
  ∀ x y, x ∈ A → y ∈ A → (∃ u, u ∈ M ∧ R x y u) → ∃ u, u ∈ A ∧ R x y u

/-- **Skolem functions.** For a definable relation `R` there is a function on the finite sequences
of elements of `M` such that a closed set contains witnesses for `R`. -/
theorem exists_skolem (hM : M ≠ ∅) {R : V → V → V → Prop}
    (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) :
    ∃ f, IsFunc f (FinSeq M) M ∧ ∀ A, A ⊆ M → ClosedSeq f A → Witnessed M A R := by
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => R (f c) (g c) (h c) := fun hf hg hh => hR.comp₃ hf hg hh
  obtain ⟨m, hm⟩ := nonempty_iff.1 hM
  obtain ⟨f, hf, h1⟩ := exists_fn (R := fun s u => u ∈ M ∧
    ((∃ u, u ∈ M ∧ R (app s ∅) (app s (succ ∅)) u) → R (app s ∅) (app s (succ ∅)) u)) (FinSeq M)
    fun s _ => by
      by_cases h : ∃ u, u ∈ M ∧ R (app s ∅) (app s (succ ∅)) u
      · obtain ⟨u, hu, h'⟩ := h; exact ⟨u, hu, fun _ => h'⟩
      · exact ⟨m, hm, fun h' => (h h').elim⟩
  refine ⟨f, hf.isFunc fun s hs => (h1 s hs).1, fun A hA hcl x y hx hy hu => ?_⟩
  have hs0 : IsFunc (∅ : V) ∅ A := by
    obtain ⟨k, hk, h⟩ := mem_FinSeq.1 (empty_mem_FinSeq A)
    have h2 := h.dom_eq
    rw [show dom (∅ : V) = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨b, hb⟩ := mem_dom.1 hz; exact notMem_empty _ hb] at h2
    rwa [← h2] at h
  have hs1 := isFunc_snoc hs0 hx
  have hs2 := isFunc_snoc hs1 hy
  have hs : snoc (snoc ∅ x) y ∈ FinSeq A :=
    mem_FinSeq.2 ⟨_, succ_mem_omega (succ_mem_omega empty_mem_omega), hs2⟩
  have e0 : app (snoc (snoc ∅ x) y) ∅ = x := by
    rw [app_snoc_of_mem hs1 hy (mem_succ.2 (.inr rfl)), app_snoc_last hs0 hx]
  have e1 : app (snoc (snoc ∅ x) y) (succ ∅) = y := app_snoc_last hs1 hy
  have h2 := (h1 _ (FinSeq_subset hA _ hs)).2
  rw [e0, e1] at h2
  exact ⟨_, hcl _ hs, h2 hu⟩

/-- Skolem functions for finitely many relations. -/
theorem exists_skolems (hM : M ≠ ∅) : ∀ {Rs : List (V → V → V → Prop)},
    (∀ R ∈ Rs, DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) →
    ∃ f, IsFunc f (FinSeq M) M ∧ ∀ A, A ⊆ M → ClosedSeq f A → ∀ R ∈ Rs, Witnessed M A R
  | [], _ => by
    obtain ⟨m, hm⟩ := nonempty_iff.1 hM
    exact ⟨lam (FinSeq M) fun _ => m, (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hm,
      fun _ _ _ R hR => (List.not_mem_nil hR).elim⟩
  | R :: Rs, h => by
    obtain ⟨f, hf, h1⟩ := exists_skolem hM (h R (.head _))
    obtain ⟨g, hg, h2⟩ := exists_skolems hM fun R' hR' => h R' (.tail _ hR')
    obtain ⟨k, hk, h3⟩ := exists_closedSeq_and hf hg
    refine ⟨k, hk, fun A hA hcl R' hR' => ?_⟩
    obtain ⟨h4, h5⟩ := h3 A hA hcl
    rcases List.mem_cons.1 hR' with rfl | hR'
    · exact h1 A hA h4
    · exact h2 A hA h5 R' hR'

/-- A set `b` of subsets of `M` is stationary in `P(M)` if it has a closed element for every
function on the finite sequences of elements of `M`. -/
theorem stat_of_forall {b : V} (hM : M ≠ ∅) (hb : ∀ X, X ∈ b → X ⊆ M)
    (h : ∀ f, IsFunc f (FinSeq M) M → ∃ X, X ∈ b ∧ ClosedSeq f X) : sUnion b = M ∧ Stat b := by
  have hs : IsStatIn (power M) M b := isStatIn_iff.2 ⟨hM, fun X hX => mem_power.2 (hb X hX),
    fun f hf => by
      obtain ⟨X, hX, hcl⟩ := h f hf
      exact ⟨X, hX, mem_power.2 (hb X hX), hcl⟩⟩
  have hU := stat_sUnion hs
  exact ⟨hU, by rw [Stat, hU]; exact hs⟩

/-- Let `a` be stationary with union `S ⊆ M`, let `f` be a function on the finite sequences of
elements of `M`, and let `p ∈ M`. Some closed set `X ∋ p` has its trace on `S` in `a`, and it is no
larger than the infinite ordinal `δ`, if `S` is not. -/
theorem exists_closed_small (ha : Stat a) (hSM : sUnion a ⊆ M) (hf : IsFunc f (FinSeq M) M)
    (hp : p ∈ M) (hδ : IsOrd δ) (hω : omega ⊆ δ) (hS : sUnion a ≼ᶜ δ) :
    ∃ X, X ⊆ M ∧ ClosedSeq f X ∧ p ∈ X ∧ X ∩ sUnion a ∈ a ∧ X ≼ᶜ δ := by
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_and hf (g := lam (FinSeq M) fun _ => p)
    ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hp)
  obtain ⟨Y, hY, -, hgY⟩ := (isStatIn_iff.1 (lemma1_3_2 hSM ha)).2.2 g hg
  obtain ⟨hYM, hYa⟩ := (mem_sep (by prove_def)).1 hY
  rw [mem_power] at hYM
  obtain ⟨h2, h3⟩ := h1 Y hYM hgY
  have hpY : p ∈ Y := by
    have h4 := app_empty_mem h3
    rwa [app_lam (empty_mem_FinSeq _)] at h4
  -- the closure in `Y` of the trace and of `p`
  have hfY : IsFunc (rst f (FinSeq Y)) (FinSeq Y) Y := by
    have h4 := hf.rst (FinSeq_subset hYM)
    exact h4.isFn.isFunc fun s hs => by
      rw [hf.app_rst (FinSeq_subset hYM) hs]; exact h2 s hs
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := exists_closedSeq hfY (A := (Y ∩ sUnion a) ∪ upair p p)
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact (mem_inter.1 hz).1
      · rw [mem_upair, or_self] at hz; exact hz ▸ hpY) hδ hω
    (union_leC_ord hδ hω ((leC_of_subset fun z hz => (mem_inter.1 hz).2).trans hS)
      (singleton_leC p (hω _ empty_mem_omega)))
  refine ⟨X, Subset.trans hX2 hYM, fun s hs => ?_, hX1 _ (by simp), ?_, hX4⟩
  · rw [← hf.app_rst (FinSeq_subset hYM) (FinSeq_subset hX2 s hs)]; exact hX3 s hs
  · have h4 : X ∩ sUnion a = Y ∩ sUnion a := ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨hX2 z h.1, h.2⟩, fun h => ⟨hX1 z (by simp [h]), h.2⟩⟩
    rw [h4]; exact hYa

end Skolem

/-! ### The proof of Lemma 1.17 -/

section BethFixed

variable {κ θ γ β X x a : V}

/-- For a `ℶ`-fixed point `κ`, the cardinal successor of a set in `V_κ` is less than `κ`. -/
theorem csucc_mem_of_isBethFixed (hκ : IsBethFixed κ) (hx : x ∈ Vs κ) : csucc x ∈ κ := by
  have hl : IsLim κ := isLim_of_isCard hκ.1 (hκ.1.1.1 _ hκ.2.1)
  have h1 : ∀ {y}, y ∈ Vs κ → ¬ κ ≼ᶜ y := fun {y} hy h => not_power_leC κ <|
    (power_leC h).trans ((leC_of_subset ((isTrans_Vs hl.1) _ (power_mem_Vs hl hy))).trans hκ.2.2)
  obtain ⟨μ, hμ, h2, h3⟩ := exists_card (power x)
  have h4 : csucc x ⊆ μ :=
    lst_subset (P := fun μ => ¬ μ ≼ᶜ x) hμ.1 fun h => not_power_leC x (h2.trans h)
  refine ((isOrd_csucc x).mem_or_subset hl.1).resolve_right fun h => ?_
  exact h1 (power_mem_Vs hl hx) ((leC_of_subset (Subset.trans h h4)).trans h3)

/-- If the limit ordinal `α > ω` is not a `ℶ`-fixed point, then `|α| ≤ |V_β|` for some `β < α`. -/
theorem exists_leC_Vs {α : V} (h : Suits none α) (hα : ¬ IsBethFixed α) :
    ∃ β, β ∈ α ∧ α ≼ᶜ Vs β := by
  by_contra hcon
  push Not at hcon
  have hO := h.lim.1
  have hω : omega ⊆ α := hO.1 _ h.omega_mem
  refine hα ⟨⟨hO, fun β hβ hle => hcon β hβ (hle.trans (leC_of_subset fun z hz =>
    (mem_Vs (hO.mem hβ)).2 (by rwa [rk_ord ((hO.mem hβ).mem hz)])))⟩, h.omega_mem, ?_⟩
  refine (leC_of_subset fun z hz => ?_).trans (bigU_leC_ord hO hω (.refl α) (F := Vs)
    (by prove_def) fun β hβ => (leC_total _ _).resolve_right (hcon β hβ))
  exact (mem_bigU (by prove_def)).2 ⟨succ (rk z), h.lim.2.2 _ ((mem_Vs hO).1 hz),
    mem_Vs_succ_rk z⟩

/-- The relations whose Skolem functions are used in the proof of Lemma 1.17. The first three give
the closure under `0`, the successor and the predecessor. The next two choose a function that shows
that the ordinal `x` is not regular, and the last one is the evaluation of functions. -/
def regRels (M : V) : List (V → V → V → Prop) :=
  [fun _ _ u => u = ∅, fun x _ u => u = succ x, fun x _ u => x = succ u,
    fun x _ d => d ∈ x ∧ ∃ f, f ∈ M ∧ IsFunc f d x ∧ ¬ ∃ b, b ∈ x ∧ ∀ i, i ∈ d → app f i ∈ b,
    fun x d f => IsFunc f d x ∧ ¬ ∃ b, b ∈ x ∧ ∀ i, i ∈ d → app f i ∈ b,
    fun f i u => u = app f i]

theorem dP_regRels (M : V) :
    ∀ R ∈ regRels M, DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2) := by
  simp only [regRels, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> prove_def

/-- If `X ∩ β ∈ β` for an element `β` of an elementary submodel `X` of `V_θ`, then `β` is regular
and uncountable: a function in `X` from an element of `β` to `β` is bounded by `X ∩ β`. The
hypothesis on `X` is that it contains the witnesses that the proof needs. -/
theorem isReg_of_inter_mem (hθ : IsLim θ) (hω : omega ⊆ Vs θ) (hX : X ⊆ Vs θ) (hX0 : X ≠ ∅)
    (h : ∀ R ∈ regRels (Vs θ), Witnessed (Vs θ) X R) (hβ : IsOrd β) (hβX : β ∈ X)
    (hβi : X ∩ β ∈ β) : IsReg β ∧ omega ∈ β := by
  simp only [regRels, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX0
  have ht := isTrans_Vs hθ.1
  have hβθ := hX β hβX
  have hsub : ∀ z, z ∈ X ∩ β ↔ z ∈ X ∧ z ∈ β := fun z => mem_inter
  have hωX : omega ⊆ X := fun k hk => by
    refine omega_induction (P := fun k => k ∈ X) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · obtain ⟨u, hu, rfl⟩ := r1 x₀ x₀ hx₀ hx₀ ⟨∅, hω _ empty_mem_omega, rfl⟩
      exact hu
    · obtain ⟨u, hu, rfl⟩ := r2 k k ih ih ⟨succ k, hω _ (succ_mem_omega hk), rfl⟩
      exact hu
  have hiO : IsOrd (X ∩ β) := hβ.mem hβi
  have hωβ : omega ⊆ β := by
    refine (hβ.mem_or_subset isOrd_omega).resolve_left fun h => mem_irrefl β ?_
    have h1 : X ∩ β = β := ext fun z => (hsub z).trans
      ⟨And.right, fun hz => ⟨hωX z (isOrd_omega.trans hz h), hz⟩⟩
    rwa [h1] at hβi
  have hlim : IsLim β := by
    rcases hβ.cases with rfl | ⟨d, hd, rfl⟩ | h
    · exact (notMem_empty _ hβi).elim
    · obtain ⟨u, hu, he⟩ := r3 _ _ hβX hβX ⟨d, ht _ hβθ d (by simp), rfl⟩
      obtain rfl := succ_inj he
      have h1 : d ∈ X ∩ succ d := (hsub d).2 ⟨hu, by simp⟩
      rcases mem_succ.1 hβi with h2 | h2
      · exact (mem_asymm h1 h2).elim
      · exact (mem_irrefl d (by rwa [h2] at h1)).elim
    · exact h
  refine ⟨⟨hlim, fun d hd f hf => ?_⟩, isOrd_omega.mem_of_subset_of_mem hβ
    (fun z hz => (hsub z).2 ⟨hωX z hz, hωβ z hz⟩) hβi⟩
  by_contra hcon
  have hdθ : d ∈ Vs θ := ht _ hβθ d hd
  have hfθ : f ∈ Vs θ := isTrans_mem_Vs hθ hf.1 (prod_mem_Vs hθ hdθ hβθ)
  obtain ⟨d', hd', hd'β, h1⟩ := r4 β β hβX hβX ⟨d, hdθ, hd, f, hfθ, hf, hcon⟩
  obtain ⟨f', hf', hf'1, hf'2⟩ := r5 β d' hβX hd' h1
  refine hf'2 ⟨X ∩ β, hβi, fun i hi => ?_⟩
  have hiX : i ∈ X := ((hsub i).1 (hiO.trans hi ((hsub d').2 ⟨hd', hd'β⟩))).1
  have h2 := hf'1.app_mem hi
  obtain ⟨u, hu, rfl⟩ := r6 f' i hf' hiX ⟨_, ht _ hβθ _ h2, rfl⟩
  exact (hsub _).2 ⟨hu, h2⟩

/-- **The step of the proof of Lemma 1.17.** Below every condition `a` of the full tower at a
`ℶ`-fixed point there is a condition `c` that is also below an uncountable regular cardinal `l`. -/
theorem exists_le_reg (hκ : IsBethFixed κ) (ha : a ∈ tow none κ) :
    ∃ c l, c ∈ tow none κ ∧ Pr c a ∧ l ∈ κ ∧ IsReg l ∧ omega ∈ l ∧ Pr c l := by
  have hl : IsLim κ := isLim_of_isCard hκ.1 (hκ.1.1.1 _ hκ.2.1)
  obtain ⟨haκ, hast⟩ := mem_tow_none.1 ha
  -- `T = V_ρ` is infinite and contains `⋃ a`
  let ρ : V := rk (sUnion a) ∪ omega
  have hρκ : ρ ∈ κ := hl.1.union_mem ((mem_Vs hl.1).1 (sUnion_mem_Vs hl haκ)) hκ.2.1
  have hρ : IsOrd ρ := hl.1.mem hρκ
  let T : V := Vs ρ
  have hTκ : T ∈ Vs κ := Vs_mem_Vs hl hρκ
  have hωT : omega ⊆ T := fun n hn => (mem_Vs hρ).2 (by
    rw [rk_ord (isOrd_omega.mem hn)]; exact mem_union.2 (.inr hn))
  have haT : sUnion a ⊆ T := fun z hz => (mem_Vs hρ).2 (mem_union.2 (.inl (rk_mem hz)))
  -- the cardinals `γ = |T|⁺` and `θ = γ⁺`
  let γ : V := csucc T
  have hγκ : γ ∈ κ := csucc_mem_of_isBethFixed hκ hTκ
  have hγs : SmallCard γ := smallCard_csucc (leC_of_subset hωT)
  have hγO : IsOrd γ := isOrd_csucc T
  let θ : V := csucc γ
  have hθκ : θ ∈ κ := csucc_mem_of_isBethFixed hκ (ord_mem_Vs hl hγκ)
  have hθ : IsLim θ := (smallCard_csucc (leC_of_subset (hγO.1 _ hγs.2.1))).1.1
  have hγθ : γ ∈ θ := self_mem_csucc hγO
  have hργ : ρ ∈ γ := mem_csucc.2 ⟨hρ, leC_of_subset fun z hz =>
    (mem_Vs hρ).2 (by rwa [rk_ord (hρ.mem hz)])⟩
  have hTM : T ⊆ Vs θ := Vs_mono hρ hθ.1 (hθ.1.1 _ (hθ.1.trans hργ hγθ))
  have hγM : γ ∈ Vs θ := ord_mem_Vs hθ hγθ
  have hM0 : Vs θ ≠ ∅ := nonempty_iff.2 ⟨γ, hγM⟩
  obtain ⟨F, hF, hFR⟩ := exists_skolems hM0 (dP_regRels (Vs θ))
  -- the condition `b`
  let b : V := sep (power (Vs θ)) fun X => ClosedSeq F X ∧ γ ∈ X ∧ X ≼ᶜ T ∧ X ∩ sUnion a ∈ a
  have hb : ∀ X, X ∈ b ↔ X ⊆ Vs θ ∧ ClosedSeq F X ∧ γ ∈ X ∧ X ≼ᶜ T ∧ X ∩ sUnion a ∈ a :=
    fun X => (mem_sep (by prove_def)).trans (and_congr_left fun _ => mem_power)
  obtain ⟨δ, hδ, hTδ, hδT⟩ := exists_card T
  have hωδ : omega ⊆ δ := (hδ.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 δ h ((leC_of_subset hωT).trans hTδ)
  obtain ⟨hbU, hbst⟩ := stat_of_forall hM0 (fun X hX => ((hb X).1 hX).1) fun f hf => by
    obtain ⟨g, hg, h1⟩ := exists_closedSeq_and hF hf
    obtain ⟨X, hX, hgX, h2, h3, h4⟩ := exists_closed_small hast (Subset.trans haT hTM) hg hγM
      hδ.1 hωδ ((leC_of_subset haT).trans hTδ)
    obtain ⟨h5, h6⟩ := h1 X hX hgX
    exact ⟨X, (hb X).2 ⟨hX, h5, h2, h4.trans hδT, h3⟩, h6⟩
  -- the function `X ↦ β` with `X ∩ β ∈ β`
  obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun X β => β ∈ X ∧ IsOrd β ∧ β ⊆ γ ∧ X ∩ β ∈ β) b
    fun X hX => exists_gap hγO ((hb X).1 hX).2.2.1 fun h =>
      not_csucc_leC T ((leC_of_subset h).trans ((hb X).1 hX).2.2.2.1)
  obtain ⟨l, -, hc⟩ := lemma1_4 hbst hf fun X hX => (hf' X hX).1
  have hcm : ∀ X, X ∈ sep b (fun A => app f A = l) ↔ X ∈ b ∧ app f X = l :=
    fun X => mem_sep (by prove_def)
  have hcU := stat_sUnion hc
  have hcst : Stat (sep b fun A => app f A = l) := by rw [Stat, hcU]; exact hc
  have hcb : sep b (fun A => app f A = l) ⊆ b := fun X hX => ((hcm X).1 hX).1
  have hcκ : sep b (fun A => app f A = l) ∈ Vs κ :=
    isTrans_mem_Vs hl (fun X hX => mem_power.2 ((hb X).1 (hcb X hX)).1)
      (power_mem_Vs hl (Vs_mem_Vs hl hθκ))
  obtain ⟨X, hX, -⟩ := (stat_iff.1 hcst).2 F (by rw [hcU, hbU]; exact hF)
  obtain ⟨hXb, rfl⟩ := (hcm X).1 hX
  obtain ⟨hXM, hXF, hγX, -, -⟩ := (hb X).1 hXb
  obtain ⟨h1, h2, h3, h4⟩ := hf' X hXb
  obtain ⟨h5, h6⟩ := isReg_of_inter_mem hθ (Subset.trans hωT hTM) hXM
    (nonempty_iff.2 ⟨γ, hγX⟩) (hFR X hXM hXF) h2 h1 h4
  refine ⟨_, _, mem_tow_none.2 ⟨hcκ, hcst⟩, ?_, h2.mem_of_subset_of_mem hl.1 h3 hγκ, h5, h6, ?_⟩
  · refine ⟨by rw [hcU, hbU]; exact Subset.trans haT hTM, fun Y hY => ?_⟩
    exact ((hb Y).1 (hcb Y hY)).2.2.2.2
  · have h7 : sUnion (app f X) = app f X := sUnion_eq_of_isLim h5.1
    refine ⟨by rw [h7, hcU, hbU]; exact (isTrans_Vs hθ.1) _ (hXM _ h1), fun Y hY => ?_⟩
    obtain ⟨hYb, hY⟩ := (hcm Y).1 hY
    rw [h7, ← hY]
    exact (hf' Y hYb).2.2.2

end BethFixed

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
  have hbd : Pr b d := ⟨by rw [hU]; exact hbc.1, fun x hx => by rw [hU]; exact h' x hx⟩
  have hst : Stat d := stat_of_pr (mem_tow.1 (G.mem_P hb)).2.1 hbd
    (by rw [hU]; exact (mem_tow.1 (G.mem_P hc)).2.1.1)
  exact ⟨mem_of_pr G hb (mem_tow_of_subset h.lim (G.mem_P hc) hd hst hU) hbd, hU⟩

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

/-- If `j` has no critical point, then `j(V_β) = j[V_β]` for all `β < α`. -/
theorem full_Vs_of_forall_not (hn : ∀ l, ¬ IsCritOf (uf G).j l) {β : V} (hβ : β ∈ α) :
    Full (uf G) (Vs β) := by
  obtain ⟨θ, hθ, h1, i, hi⟩ := exists_card (Vs β)
  refine full_of_leC h1 (by_contra fun hF => ?_)
  -- `j[θ]` is the set of the elements of `j(θ)` that `j(i)` maps into `j[V_β]`
  have him := lemma1_11_1_im G (Vs_mem_Vs h.lim hβ)
  have hu : ∀ z, z ∈ sep ((uf G).j θ) (fun z => app ((uf G).j i) z ∈ im G (Vs β)) ↔
      ∃ x, x ∈ θ ∧ z = (uf G).j x := fun z => by
    rw [mem_sep (by prove_def), him]
    constructor
    · rintro ⟨hz, y, -, he⟩
      exact exists_eq_j_of_app _ hi hz he
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(j_mem _).2 hx, app i x, hi.1.app_mem hx,
        ((up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (uf G)
          ![app i x, i, x]).2 rfl).symm⟩
  obtain ⟨l, -, hl⟩ := exists_isCritOf (uf G) hθ.1 hu hF
  exact hn l hl

/-- Below every condition `a` of the full tower there is a condition `c` none of whose elements
contains `V_β`, for some `β < α` with `V_β ⊆ ⋃ c`: the elements of `c` are smaller than `V_β`. -/
theorem exists_not_Vs_subset (h : Suits none α) (ha : a ∈ tow none α) :
    ∃ c β, c ∈ tow none α ∧ Pr c a ∧ β ∈ α ∧ Vs β ⊆ sUnion c ∧ ∀ X, X ∈ c → ¬ Vs β ⊆ X := by
  obtain ⟨haα, hast⟩ := mem_tow_none.1 ha
  let ρ : V := rk (sUnion a) ∪ omega
  have hρα : ρ ∈ α :=
    h.lim.1.union_mem ((mem_Vs h.lim.1).1 (sUnion_mem_Vs h.lim haα)) h.omega_mem
  have hρ : IsOrd ρ := h.lim.1.mem hρα
  have hωT : omega ⊆ Vs ρ := fun n hn => (mem_Vs hρ).2 (by
    rw [rk_ord (isOrd_omega.mem hn)]; exact mem_union.2 (.inr hn))
  have haT : sUnion a ⊆ Vs ρ := fun z hz =>
    (mem_Vs hρ).2 (mem_union.2 (.inl (rk_mem hz)))
  have hTM : Vs ρ ⊆ Vs (succ ρ) := Vs_mono hρ hρ.succ fun z hz => mem_succ.2 (.inl hz)
  have h0 : ∅ ∈ Vs (succ ρ) := hTM _ (hωT _ empty_mem_omega)
  have hc : ∀ X, X ∈ sep (power (Vs (succ ρ))) (fun X => X ≼ᶜ Vs ρ ∧ X ∩ sUnion a ∈ a) ↔
      X ⊆ Vs (succ ρ) ∧ X ≼ᶜ Vs ρ ∧ X ∩ sUnion a ∈ a :=
    fun X => (mem_sep (by prove_def)).trans (and_congr_left fun _ => mem_power)
  obtain ⟨δ, hδ, hTδ, hδT⟩ := exists_card (Vs ρ)
  have hωδ : omega ⊆ δ := (hδ.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 δ h ((leC_of_subset hωT).trans hTδ)
  obtain ⟨hcU, hcst⟩ := stat_of_forall (nonempty_iff.2 ⟨_, h0⟩) (fun X hX => ((hc X).1 hX).1)
    fun f hf => by
      obtain ⟨X, hX, hfX, -, h3, h4⟩ := exists_closed_small hast (Subset.trans haT hTM) hf h0
        hδ.1 hωδ ((leC_of_subset haT).trans hTδ)
      exact ⟨X, (hc X).2 ⟨hX, h4.trans hδT, h3⟩, hfX⟩
  have hsα := h.lim.2.2 ρ hρα
  refine ⟨_, succ ρ, mem_tow_none.2 ⟨isTrans_mem_Vs h.lim (fun X hX =>
    mem_power.2 ((hc X).1 hX).1) (power_mem_Vs h.lim (Vs_mem_Vs h.lim hsα)), hcst⟩,
    ⟨by rw [hcU]; exact Subset.trans haT hTM, fun X hX => ((hc X).1 hX).2.2⟩, hsα,
    by rw [hcU]; exact Subset.refl _, fun X hX hVX => ?_⟩
  refine not_power_leC (Vs ρ) (LeC.trans (leC_of_subset ?_) ((hc X).1 hX).2.1)
  rw [← Vs_succ hρ]; exact hVX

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
