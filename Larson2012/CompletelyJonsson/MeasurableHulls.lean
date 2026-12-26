module

public import Larson2012.External.Presat.EndExtension
public import Larson2012.Basic.SetTheory.StationaryOrdinals

/-!
# Elementary submodels with prescribed suprema below measurable cardinals

Let `κ` be an infinite cardinal and `I` a set of measurable cardinals above `κ` such that no member
of `I` is a limit of members of `I`. For `l ∈ I` let `A_l` be a set of ordinals with the cofinality
of `κ` that meets each closed unbounded subset of `l`. Every elementary submodel `X` of `V_Λ` of
size at most `κ` that contains the parameters is contained in one, `N`, of size at most `κ` with
`sup (N ∩ l) ∈ A_l` for all `l ∈ I ∩ N` (`IsHullSetting.exists_good`).

For one `l ∈ I ∩ X` this is the end-extension property of measurable cardinals. The construction
is repeated for the least `l ∈ I ∩ X` with `sup (X ∩ l) ∉ A_l`. The step for `l` adds no elements
to `m` and no new `m` to `I ∩ X`, for `m ∈ I ∩ l`, so these `l` increase strictly along the
iteration. The iteration stops before the stage `κ⁺`: at a limit stage `ξ`, the cardinal `l_ξ` is in
an earlier submodel, and by Fodor's lemma one submodel of size `κ` would contain `κ⁺` many `l_ξ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The member `l` of `I ∩ X` has `sup (X ∩ l) ∉ A_l`. -/
def IsBadAt (I A X l : V) : Prop := l ∈ I ∧ l ∈ X ∧ dl l X ∉ app A l

@[defn] protected theorem DP.isBadAt {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsBadAt (f c) (g c) (h c) (k c) := by
  unfold IsBadAt; prove_def

/-- The least `l ∈ I ∩ X` with `sup (X ∩ l) ∉ A_l`. -/
noncomputable def leastBad (I A X : V) : V := lst (IsBadAt I A X)

@[defn] protected theorem DT.leastBad {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => leastBad (f c) (g c) (h c) := by
  unfold Larson2012.leastBad; prove_def

/-- The iteration of the operation `s` on the subsets of a set, starting with `X`, with unions at
the limit stages. It is defined at once as the union of `X` and of the values of `s` at the earlier
stages. -/
noncomputable def iterSeq (s X ξ : V) : V :=
  recV (fun ξ G => X ∪ bigU ξ fun η => app s (app G η)) ξ

@[defn] protected theorem DT.iterSeq {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => iterSeq (f c) (g c) (h c) := by
  unfold Larson2012.iterSeq; prove_def

theorem mem_iterSeq {s X ξ z : V} :
    z ∈ iterSeq s X ξ ↔ z ∈ X ∨ ∃ η, η ∈ ξ ∧ z ∈ app s (iterSeq s X η) := by
  rw [iterSeq, recV_eq, mem_union, mem_bigU (by prove_def)]
  refine or_congr_right (exists_congr fun η => and_congr_right fun hη => ?_)
  rw [app_lam hη]; rfl

/-- The conditions on an elementary submodel of `V_Λ` in the construction: it contains the
parameters `U` and `b`, and its size is at most `κ`. -/
structure IsAdm (Λ g c κ U b X : V) : Prop where
  elem : IsElem (Vs Λ) g c X
  meas_mem : U ∈ X
  bound_mem : b ∈ X
  size : X ≼ᶜ κ

theorem isAdm_iff {Λ g c κ U b X : V} :
    IsAdm Λ g c κ U b X ↔ IsElem (Vs Λ) g c X ∧ U ∈ X ∧ b ∈ X ∧ X ≼ᶜ κ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isAdm {f g h k p q r : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hp : DT p) (hq : DT q) (hr : DT r) :
    DP fun d => IsAdm (f d) (g d) (h d) (k d) (p d) (q d) (r d) := by
  simp only [isAdm_iff]; prove_def

/-- The assumptions on the parameters: `U_l` is a complete nonprincipal ultrafilter on `l`, and
`b_l < l` is a bound of `I ∩ l`, for each `l ∈ I`. -/
structure IsHullSetting (Λ g c κ I A U b : V) : Prop where
  lim : IsLim Λ
  alg : IsAlg (Vs Λ) g c
  card : IsCard κ
  omega_subset : omega ⊆ κ
  mem : ∀ l, l ∈ I → κ ∈ l
  meas : ∀ l, l ∈ I → IsMeasOn (app U l) l
  bound : ∀ l, l ∈ I → app b l ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ app b l
  cof_eq : ∀ l, l ∈ I → ∀ β, β ∈ app A l → cof β = cof κ
  stat : ∀ l, l ∈ I → ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ β ∈ app A l

end ZF

namespace IsHullSetting

variable [IsZFC V] {Λ g c κ I A U b X Y l m : V} (h : IsHullSetting Λ g c κ I A U b)

include h

theorem isOrd (hl : l ∈ I) : IsOrd l := (h.meas l hl).card.1

/-- **The step for one cardinal.** An elementary submodel has an end-extension below `l` in which
the supremum of the ordinals below `l` is in `A_l`. -/
theorem exists_step (hX : IsAdm Λ g c κ U b X) (hl : l ∈ I) (hlX : l ∈ X) :
    ∃ Y, IsAdm Λ g c κ U b Y ∧ X ⊆ Y ∧ EndExt l Y X ∧ dl l Y ∈ app A l := by
  have h1 : IsExtendable Λ g c l (app U l) X := ⟨h.lim, h.alg, hX.elem, h.meas l hl,
    hX.elem.app_mem h.lim h.alg hX.meas_mem hlX, ⟨κ, h.mem l hl, hX.size⟩⟩
  obtain ⟨Y, h2, h3, h4, h5, -⟩ := h1.exists_endExt_dl_mem_leC (S := app A l) (ν := κ)
    (h.stat l hl) h.card.1 h.omega_subset hX.size fun β hβ _ => by
      rw [h.cof_eq l hl β hβ]; exact leC_of_subset (cof_subset h.card.1)
  exact ⟨Y, ⟨h2, h3.1 _ hX.meas_mem, h3.1 _ hX.bound_mem, h4⟩, h3.1, h3, h5⟩

/-- An end-extension below `l` has the same members of `I` below `l`, and the same ordinals below
each of them. -/
theorem inter_eq_of_endExt (hX : IsAdm Λ g c κ U b X) (hl : l ∈ I) (hlX : l ∈ X)
    (hY : EndExt l Y X) (hm : m ∈ I) (hml : m ∈ l) (hmY : m ∈ Y) : m ∈ X ∧ Y ∩ m = X ∩ m := by
  have hlo := h.isOrd hl
  obtain ⟨h1, h2⟩ := h.bound l hl
  have hbo := hlo.mem h1
  have hmo := h.isOrd hm
  -- `b_l + 1` is an element of `X ∩ l`
  have h3 : m ∈ dl l X := mem_sUnion.2 ⟨succ (app b l), mem_inter.2 ⟨hX.elem.succ_mem h.lim h.alg
    (hX.elem.app_mem h.lim h.alg hX.bound_mem hlX), (h.meas l hl).isLim.2.2 _ h1⟩,
      (hmo.mem_succ_iff hbo).2 (h2 m hm hml)⟩
  have hd := isOrd_dl hlo X
  have h4 : ∀ z, IsOrd z → z ∈ dl l X → (z ∈ X ↔ z ∈ Y) := fun z hz hzd =>
    hY.mem_iff ((mem_Vs hd).2 (by rwa [rk_ord hz]))
  refine ⟨(h4 m hmo h3).2 hmY, ext fun z => ?_⟩
  simp only [mem_inter]
  exact and_congr_left fun hz => (h4 z (hmo.mem hz) (hd.trans hz h3)).symm

omit h in
theorem dl_eq_of_inter_eq (hXY : Y ∩ l = X ∩ l) : dl l Y = dl l X := by rw [dl, dl, hXY]

/-- **Elementary submodels with prescribed suprema.** -/
theorem exists_good (hX : IsAdm Λ g c κ U b X) :
    ∃ N, IsAdm Λ g c κ U b N ∧ X ⊆ N ∧ ∀ l, l ∈ I → l ∈ N → dl l N ∈ app A l := by
  by_contra hcon
  -- the least bad member of `I`
  have hbad : ∀ N, IsAdm Λ g c κ U b N → X ⊆ N → IsBadAt I A N (leastBad I A N) ∧
      ∀ l, l ∈ leastBad I A N → ¬ IsBadAt I A N l := fun N hN hXN => by
    by_contra h1
    refine hcon ⟨N, hN, hXN, fun l hl hlN => ?_⟩
    by_contra h2
    exact h1 (lst_spec (h.isOrd hl) (P := IsBadAt I A N) ⟨hl, hlN, h2⟩).2
  obtain ⟨s, -, hs⟩ := exists_fn (R := fun N Y => IsAdm Λ g c κ U b Y ∧ N ⊆ Y ∧
      EndExt (leastBad I A N) Y N ∧ dl (leastBad I A N) Y ∈ app A (leastBad I A N))
    (sep (power (Vs Λ)) fun N => IsAdm Λ g c κ U b N ∧ X ⊆ N) (fun N hN => by
      obtain ⟨-, h1, h2⟩ := (mem_sep).1 hN
      obtain ⟨h3, h4, -⟩ := (hbad N h1 h2).1
      exact h.exists_step h1 h3 h4) (by prove_def)
  have hs' : ∀ N, IsAdm Λ g c κ U b N → X ⊆ N → IsAdm Λ g c κ U b (app s N) ∧ N ⊆ app s N ∧
      EndExt (leastBad I A N) (app s N) N ∧
        dl (leastBad I A N) (app s N) ∈ app A (leastBad I A N) := fun N h1 h2 =>
    hs N ((mem_sep).2 ⟨mem_power.2 h1.elem.1, h1, h2⟩)
  have hXN : ∀ ξ, X ⊆ iterSeq s X ξ := fun ξ z hz => mem_iterSeq.2 (.inl hz)
  have hsN : ∀ η ξ, η ∈ ξ → app s (iterSeq s X η) ⊆ iterSeq s X ξ := fun η ξ hη z hz =>
    mem_iterSeq.2 (.inr ⟨η, hη, hz⟩)
  -- the least bad members increase, as long as the traces below them do not change
  have hinc : ∀ η ξ, η ∈ ξ → IsAdm Λ g c κ U b (iterSeq s X η) → IsAdm Λ g c κ U b (iterSeq s X ξ) →
      (∀ z, z ∈ iterSeq s X ξ → z ∈ leastBad I A (iterSeq s X η) → z ∈ app s (iterSeq s X η)) →
        leastBad I A (iterSeq s X η) ∈ leastBad I A (iterSeq s X ξ) := fun η ξ hη h1 h2 h3 => by
    obtain ⟨-, h4, h5, h6⟩ := hs' _ h1 (hXN η)
    obtain ⟨⟨h7, h8, -⟩, h9⟩ := hbad _ h1 (hXN η)
    obtain ⟨⟨h10, h11, h12⟩, -⟩ := hbad _ h2 (hXN ξ)
    refine ((h.isOrd h7).mem_or_subset (h.isOrd h10)).resolve_right fun h13 => ?_
    have h14 : ∀ z, z ∈ iterSeq s X ξ ∩ leastBad I A (iterSeq s X ξ) ↔
        z ∈ app s (iterSeq s X η) ∩ leastBad I A (iterSeq s X ξ) := fun z => by
      simp only [mem_inter]
      exact and_congr_left fun hz => ⟨fun h15 => h3 z h15 (h13 z hz), hsN η ξ hη z⟩
    have h15 := dl_eq_of_inter_eq (ext h14)
    rcases ((h.isOrd h10).subset_iff (h.isOrd h7)).1 h13 with h16 | h16
    · obtain ⟨h17, h18⟩ := h.inter_eq_of_endExt h1 h7 h8 h5 h10 h16 (h3 _ h11 h16)
      exact h9 _ h16 ⟨h10, h17, by rwa [← dl_eq_of_inter_eq h18, ← h15]⟩
    · rw [h15, h16] at h12
      exact h12 h6
  have hω : (omega : V) ≼ᶜ κ := leC_of_subset h.omega_subset
  have hμ := smallCard_csucc hω
  -- the stages before `κ⁺`
  have key : ∀ ξ, ξ ∈ csucc κ → IsAdm Λ g c κ U b (iterSeq s X ξ) ∧ ∀ η, η ∈ ξ →
      ∀ z, z ∈ iterSeq s X ξ → z ∈ leastBad I A (iterSeq s X η) → z ∈ app s (iterSeq s X η) :=
        fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => ξ ∈ csucc κ → IsAdm Λ g c κ U b (iterSeq s X ξ) ∧
      ∀ η, η ∈ ξ → ∀ z, z ∈ iterSeq s X ξ → z ∈ leastBad I A (iterSeq s X η) →
        z ∈ app s (iterSeq s X η)) (fun ξ hξo ih hξ => ?_) (hμ.isOrd.mem hξ) (by prove_def) hξ
    have ih' := fun η hη => ih η hη (hμ.isOrd.trans hη hξ)
    have h1 := fun η hη => hs' _ (ih' η hη).1 (hXN η)
    have h2 : iterSeq s X ξ = sUnion (upair X X ∪ repl ξ fun η => app s (iterSeq s X η)) :=
      ext fun z => by
        rw [mem_iterSeq, mem_sUnion]
        simp only [mem_union, mem_upair, or_self]
        constructor
        · rintro (hz | ⟨η, hη, hz⟩)
          · exact ⟨X, .inl rfl, hz⟩
          · exact ⟨_, .inr (mem_repl_of_mem hη (by prove_def)), hz⟩
        · rintro ⟨y, rfl | hy, hz⟩
          · exact .inl hz
          · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hy
            exact .inr ⟨η, hη, hz⟩
    have hXs : ∀ η, η ∈ ξ → X ⊆ app s (iterSeq s X η) := fun η hη =>
      Subset.trans (hXN η) (h1 η hη).2.1
    refine ⟨⟨?_, hXN ξ _ hX.meas_mem, hXN ξ _ hX.bound_mem, ?_⟩, fun η hη z hz hzη => ?_⟩
    · rw [h2]
      refine isElem_sUnion ⟨X, by simp⟩ (fun Y hY => ?_) fun Y Y' hY hY' => ?_
      · rcases mem_union.1 hY with hY | hY
        · rw [mem_upair, or_self] at hY; exact hY ▸ hX.elem
        · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hY
          exact (h1 η hη).1.elem
      · rcases mem_union.1 hY with hY1 | hY1
        · rw [mem_upair, or_self] at hY1
          subst hY1
          rcases mem_union.1 hY' with hY2 | hY2
          · rw [mem_upair, or_self] at hY2
            exact ⟨Y, hY, Subset.refl _, hY2 ▸ Subset.refl _⟩
          · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hY2
            exact ⟨_, hY', hXs η hη, Subset.refl _⟩
        · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hY1
          rcases mem_union.1 hY' with hY2 | hY2
          · rw [mem_upair, or_self] at hY2
            exact ⟨_, hY, Subset.refl _, hY2 ▸ hXs η hη⟩
          · obtain ⟨ζ, hζ, rfl⟩ := (mem_repl (by prove_def)).1 hY2
            rcases (hξo.mem hη).trichotomy (hξo.mem hζ) with h3 | rfl | h3
            · exact ⟨_, hY', Subset.trans (hsN η ζ h3) (h1 ζ hζ).2.1, Subset.refl _⟩
            · exact ⟨_, hY, Subset.refl _, Subset.refl _⟩
            · exact ⟨_, hY, Subset.refl _, Subset.trans (hsN ζ η h3) (h1 η hη).2.1⟩
    · refine (leC_of_subset (y := X ∪ bigU ξ fun η => app s (iterSeq s X η)) fun z hz => ?_).trans
        (union_leC_ord h.card.1 h.omega_subset hX.size (bigU_leC_ord h.card.1 h.omega_subset
          (mem_csucc.1 hξ).2 (by prove_def) fun η hη => (h1 η hη).1.size))
      rw [mem_union, mem_bigU (by prove_def)]
      exact mem_iterSeq.1 hz
    · rcases mem_iterSeq.1 hz with hz | ⟨ζ, hζ, hz⟩
      · exact hXs η hη z hz
      rcases (hξo.mem hη).trichotomy (hξo.mem hζ) with h3 | rfl | h3
      · -- the step at the stage `ζ` does not add elements to the bad member of the stage `η`
        obtain ⟨h4, h5⟩ := ih' ζ hζ
        have h6 := hinc η ζ h3 (ih' η hη).1 h4 (h5 η h3)
        obtain ⟨⟨h7, h8, -⟩, -⟩ := hbad _ (ih' η hη).1 (hXN η)
        obtain ⟨⟨h9, -, -⟩, -⟩ := hbad _ h4 (hXN ζ)
        have hd := isOrd_dl (h.isOrd h9) (iterSeq s X ζ)
        have h10 : z ∈ dl (leastBad I A (iterSeq s X ζ)) (iterSeq s X ζ) := mem_sUnion.2
          ⟨_, mem_inter.2 ⟨hsN η ζ h3 _ ((h1 η hη).2.1 _ h8), h6⟩, hzη⟩
        exact h5 η h3 z (((h1 ζ hζ).2.2.1.mem_iff ((mem_Vs hd).2
          (by rwa [rk_ord (hd.mem h10)]))).2 hz) hzη
      · exact hz
      · exact (h1 η hη).2.1 z (hsN ζ η h3 z hz)
  -- the least bad member of a limit stage is in an earlier stage
  let l : V → V := fun ξ => leastBad I A (iterSeq s X ξ)
  have hl : ∀ ξ, ξ ∈ csucc κ → l ξ ∈ iterSeq s X ξ := fun ξ hξ =>
    (hbad _ (key ξ hξ).1 (hXN ξ)).1.2.1
  have hle : ∀ ξ ζ, IsOrd ζ → l ξ ∈ iterSeq s X ζ →
      (lst fun ζ => l ξ ∈ iterSeq s X ζ) ⊆ ζ ∧
        l ξ ∈ iterSeq s X (lst fun ζ => l ξ ∈ iterSeq s X ζ) := fun ξ ζ hζ h1 =>
    ⟨lst_subset hζ (P := fun ζ => l ξ ∈ iterSeq s X ζ) h1,
      (lst_spec hζ (P := fun ζ => l ξ ∈ iterSeq s X ζ) h1).2.1⟩
  have h0 : succ ∅ ∈ csucc κ := hμ.isOrd.1 _ hμ.2.1 _ (succ_mem_omega empty_mem_omega)
  obtain ⟨γ, hγ, h1⟩ := (statO_cof hμ).fodor hμ h0
    (h := fun ξ => lst fun ζ => l ξ ∈ iterSeq s X ζ) (by prove_def) fun ξ hξ => by
      obtain ⟨hξμ, a, -, h1, h2⟩ := mem_cofw.1 hξ
      have hξo := hμ.isOrd.mem hξμ
      rcases mem_iterSeq.1 (hl ξ hξμ) with h3 | ⟨ζ, hζ, h3⟩
      · refine .inr ((isOrd_lst _).mem_succ_iff isOrd_empty |>.2 ?_)
        exact (hle ξ ∅ isOrd_empty (hXN ∅ _ h3)).1
      · obtain ⟨η, hη, h4⟩ := h2 ζ hζ
        have h5 := h1 η hη
        exact .inl ((isOrd_lst _).mem_of_subset_of_mem hξo
          (hle ξ η (hξo.mem h5) (hsN ζ η h4 _ h3)).1 h5)
  -- one stage would contain `κ⁺` many bad members
  have hT : ∀ ξ, ξ ∈ (sep (cofw (csucc κ)) fun ξ => (lst fun ζ => l ξ ∈ iterSeq s X ζ) = γ) →
      ξ ∈ csucc κ ∧ l ξ ∈ iterSeq s X γ := fun ξ hξ => by
    obtain ⟨h2, h3⟩ := (mem_sep (by prove_def)).1 hξ
    have h4 := (mem_cofw.1 h2).1
    exact ⟨h4, h3 ▸ (hle ξ ξ (hμ.isOrd.mem h4) (hl ξ h4)).2⟩
  have h2 : (sep (cofw (csucc κ)) fun ξ => (lst fun ζ => l ξ ∈ iterSeq s X ζ) = γ) ≼ᶜ κ :=
    (leC_of (F := l) (fun ξ hξ => (hT ξ hξ).2) (fun ξ η hξ hη he => by
      have h3 := (hT ξ hξ).1
      have h4 := (hT η hη).1
      rcases (hμ.isOrd.mem h3).trichotomy (hμ.isOrd.mem h4) with h5 | h5 | h5
      · have h6 : l ξ ∈ l η := hinc ξ η h5 (key ξ h3).1 (key η h4).1 ((key η h4).2 ξ h5)
        exact absurd (he ▸ h6) (mem_irrefl (l η))
      · exact h5
      · have h6 : l η ∈ l ξ := hinc η ξ h5 (key η h4).1 (key ξ h3).1 ((key ξ h3).2 η h5)
        exact absurd (he ▸ h6) (mem_irrefl (l η))) (by prove_def)).trans (key γ hγ).1.size
  have h3 := hμ.sup_mem (sizeLt_csucc_iff.2 h2) (F := fun ξ => ξ) (by prove_def)
    fun ξ hξ => (hT ξ hξ).1
  obtain ⟨ξ, hξ, hξμ, -⟩ := h1.tail hμ h3 (lam (csucc κ) fun x => x)
    ((isFn_lam _).isFunc fun x hx => by rwa [app_lam hx])
  obtain ⟨h4, h5⟩ := (mem_sep).1 hξ
  exact mem_asymm h5 ((mem_bigU (by prove_def)).2 ⟨ξ, h4, by simp⟩)

end IsHullSetting

section Sets

variable [IsZFC V] {κ I A T F l S : V}

/-- **Closed sets with prescribed suprema below measurable cardinals.** Each function
`F : T^{<ω} → T` on a transitive set `T ⊇ κ` has a closed set `X` of size `κ` with
`sup (X ∩ l) ∈ A_l` for all `l ∈ I ∩ X`. -/
theorem exists_closedSeq_sup_mem (hκ : IsCard κ) (hω : omega ⊆ κ)
    (hI : ∀ l, l ∈ I → κ ∈ l ∧ IsMeasurable l)
    (hd : ∀ l, l ∈ I → ∃ β, β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β)
    (hc : ∀ l, l ∈ I → ∀ β, β ∈ app A l → cof β = cof κ)
    (hA : ∀ l, l ∈ I → ∀ C, IsClubOrd C l → ∃ β, β ∈ C ∧ β ∈ app A l)
    (hT : IsTrans T) (hκT : κ ⊆ T) (hF : IsFunc F (FinSeq T) T) :
    ∃ X, X ∈ pkEq T κ ∧ ClosedSeq F X ∧ ∀ l, l ∈ I → l ∈ X → sUnion (X ∩ l) ∈ app A l := by
  obtain ⟨U, -, hU⟩ := exists_fn
    (R := fun l u => IsComplUF u l l ∧ ∀ ξ, ξ ∈ l → upair ξ ξ ∉ u) I fun l hl => (hI l hl).2.2.2
  obtain ⟨b, -, hb⟩ := exists_fn (R := fun l β => β ∈ l ∧ ∀ m, m ∈ I → m ∈ l → m ⊆ β) I hd
  obtain ⟨Λ, g, hΛ, hcΛ, hg⟩ := exists_isAlg_mem (opair κ (opair F (opair U b)))
  have hset : IsHullSetting Λ g (opair κ (opair F (opair U b))) κ I A U b :=
    ⟨hΛ, hg, hκ, hω, fun l hl => (hI l hl).1, fun l hl => ⟨(hI l hl).2.1, (hI l hl).2.2.1,
      (hU l hl).1, (hU l hl).2⟩, hb, hc, hA⟩
  have hTΛ := isTrans_Vs hΛ.1
  have hpΛ : upair κ (opair F (opair U b)) ∈ Vs Λ := hTΛ _ hcΛ _ (by simp [opair])
  have hκΛ : κ ⊆ Vs Λ := hTΛ _ (hTΛ _ hpΛ _ (by simp))
  have h1 := isElem_Hull hg hκΛ ⟨∅, hω _ empty_mem_omega⟩
  have h2 := h1.const_mem
  have h3 := h1.psnd_mem hg (h1.psnd_mem hg h2)
  simp only [psnd_opair] at h3
  have hμ := smallCard_csucc (leC_of_subset hω)
  obtain ⟨N, h4, h5, h6⟩ := hset.exists_good ⟨h1, by simpa using h1.pfst_mem hg h3,
    by simpa using h1.psnd_mem hg h3, sizeLt_csucc_iff.1 (sizeLt_Hull hμ (sizeLt_csucc_iff.2
      (LeC.refl κ)))⟩
  have hFN : F ∈ N := by
    have h7 := h4.elem.pfst_mem hg (h4.elem.psnd_mem hg h4.elem.const_mem)
    simpa using h7
  refine ⟨N ∩ T, mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h4.size,
    leC_of_subset fun z hz => mem_inter.2 ⟨h5 _ (subset_Hull z hz), hκT z hz⟩⟩,
    h4.elem.closedSeq_inter hΛ hg hF hFN, fun l hl hlX => ?_⟩
  obtain ⟨h7, h8⟩ := mem_inter.1 hlX
  rw [inter_inter_of (hT l h8)]
  exact h6 l hl h7

/-- A set of ordinals that contains a closure point of each function `l → l` meets each closed
unbounded subset of `l`. -/
theorem exists_mem_club_of_statO (hl : IsLim l) (hS : StatO l S) {C : V} (hC : IsClubOrd C l) :
    ∃ β, β ∈ C ∧ β ∈ S := by
  obtain ⟨f, hf, h1⟩ := exists_fn (R := fun ξ γ => γ ∈ C ∧ ξ ∈ γ) l fun ξ hξ => by
    obtain ⟨γ, h1, h2⟩ := hC.2.1 _ (hl.2.2 ξ hξ)
    exact ⟨γ, h1, h2 ξ (by simp)⟩
  obtain ⟨β, h2, h3, h4, h5⟩ := hS f (hf.isFunc fun ξ hξ => hC.1 _ (h1 ξ hξ).1)
  have hβ := hl.1.mem h3
  have h6 : ∀ ξ, ξ ∈ β → app f ξ ∈ C ∧ ξ ∈ app f ξ := fun ξ hξ => h1 ξ (hl.1.trans hξ h3)
  refine ⟨β, hC.2.2 β h3 ⟨hβ, h4, fun ξ hξ => ?_⟩ fun ξ hξ => ⟨_, (h6 ξ hξ).1, h5 ξ hξ, ?_⟩, h2⟩
  · refine (hβ.mem hξ).succ.mem_of_subset_of_mem hβ (fun z hz => ?_) (h5 ξ hξ)
    rcases mem_succ.1 hz with hz | rfl
    · exact (hβ.mem (h5 ξ hξ)).trans hz (h6 ξ hξ).2
    · exact (h6 z hξ).2
  · exact (hβ.mem (h5 ξ hξ)).1 ξ (h6 ξ hξ).2

end Sets

end Larson2012
