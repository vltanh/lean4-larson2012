module

public import Larson2012.Basic.SetTheory.Measurable
public import Larson2012.Basic.SetTheory.SkolemClosure
public import Larson2012.Basic.SetTheory.ElementarySubmodelDefs
public import Larson2012.Basic.StationarySets.Defs
public import SetModel.StationaryTower.EndExtension

/-!
# End-extensions of elementary submodels at a measurable cardinal

Let `U` be a `κ`-complete nonprincipal ultrafilter on the uncountable cardinal `κ`, and let `X` be
an elementary submodel of `V_Λ` of size less than `κ` with `U ∈ X`. A seed of `X` is an element `γ`
of `⋂ (X ∩ U)`. The hull `X[γ]` of `X` and `γ` is an elementary submodel that end-extends `X` below
`κ`, and `γ` is above all elements of `X ∩ κ`. This is Theorem 1.20 of P. B. Larson, *Notes on
getting presaturation from collapsing a Woodin cardinal*, where the ultrafilter is normal
(`presat_theorem1_20`). The end-extension property needs only the completeness of `U`.

Elementary submodels are the sets `X` with `IsElem (Vs Λ) g c X`: they are closed under the Skolem
functions of `(V_Λ, ∈, g, c)`, where `Λ` is a limit ordinal, `g` is a choice function, and `c` is an
arbitrary element, which can code finitely many parameters. `IsExtendable Λ g c κ U X` lists the
assumptions on `X`. The end-extension is expressed by `EndExt κ Y X`: `X ⊆ Y`, and `X` and `Y` have
the same elements of rank less than `dl κ X = sup (X ∩ κ)`. In particular `Y ∩ Z = X ∩ Z` for each
`Z ∈ X ∩ V_κ` (`endExt_inter_eq`).

* `IsSeed.endExt`: the hull end-extends `X` below `κ`. `IsSeed.dl_eq`: it does not change the
  suprema below regular cardinals above `κ`.
* `hullChain`: the chain of the iterated hulls of `X`, with unions at limit ordinals, and
  `IsExtendable.chain`: all its stages up to `κ` are elementary submodels that end-extend the
  earlier stages.
* `IsExtendable.exists_endExt_size`, `IsExtendable.exists_endExt_ot`: end-extensions `Y` with a
  prescribed size or order type of `Y ∩ κ`.
* `IsExtendable.exists_endExt_dl_mem`, `IsExtendable.exists_endExt_dl_mem_leC`: end-extensions with
  `sup (Y ∩ κ)` in a prescribed stationary subset of `κ`, in the second case of a prescribed size.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `γ ∈ κ` belongs to all sets in `X ∩ U`. -/
def IsSeed (κ U X γ : V) : Prop := γ ∈ κ ∧ ∀ A, A ∈ X → A ∈ U → γ ∈ A

omit [IsZF V] in
@[defn] protected theorem DP.isSeed {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsSeed (f c) (g c) (h c) (k c) := by
  unfold IsSeed; prove_def

/-- The least element of `κ` that belongs to all sets in `X ∩ U`. -/
noncomputable def seed (κ U X : V) : V := lst (IsSeed κ U X)

@[defn] protected theorem DT.seed {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => seed (f c) (g c) (h c) := by unfold Larson2012.seed; prove_def

/-- A set of size less than `κ` has a seed, by `κ`-completeness. -/
theorem IsMeasOn.isSeed_seed {κ U X : V} (hU : IsMeasOn U κ) (hX : SizeLt X κ) :
    IsSeed κ U X (seed κ U X) := by
  obtain ⟨γ, hγ, h⟩ := hU.compl.exists_of_ae (hU.compl.ball hX (R := fun A s => A ∈ U → s ∈ A)
    fun A _ => by
      by_cases hA : A ∈ U
      · exact hU.compl.mono _ _ hA (fun s hs => (mem_sep).2 ⟨hU.compl.subset _ hA s hs,
          fun _ => hs⟩) fun s hs => ((mem_sep).1 hs).1
      · exact hU.compl.ae_of_forall fun s _ h => (hA h).elim)
  exact lst_spec (hU.card.1.mem hγ) (P := IsSeed κ U X) ⟨hγ, h⟩ |>.2.1

/-- The ultrafilter `U` on `κ` is **normal**: a function that is regressive almost everywhere is
constant almost everywhere. -/
def IsNormalOn (U κ : V) : Prop :=
  ∀ f, IsFn f κ → sep κ (fun ξ => app f ξ ∈ ξ) ∈ U → ∃ α, sep κ (fun ξ => app f ξ = α) ∈ U

@[defn] protected theorem DP.isNormalOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsNormalOn (f c) (g c) := by unfold IsNormalOn; prove_def

end ZF

section Hull

variable [IsZF V] {Λ g c X κ U γ : V}

/-- An elementary submodel that contains an ultrafilter on `κ` contains `κ`. -/
theorem IsMeasOn.mem_of_mem (hU : IsMeasOn U κ) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
    (hX : IsElem (Vs Λ) g c X) (hUX : U ∈ X) : κ ∈ X := by
  rw [show κ = sUnion U from ext fun z => by
    rw [mem_sUnion]
    exact ⟨fun hz => ⟨κ, hU.compl.univ_mem, hz⟩, fun ⟨A, hA, hz⟩ => hU.compl.subset A hA z hz⟩]
  exact hX.sUnion_mem hΛ hB hUX

namespace IsSeed

variable (hγ : IsSeed κ U X γ) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
  (hX : IsElem (Vs Λ) g c X) (hU : IsMeasOn U κ) (hUX : U ∈ X)

include hγ hΛ hB hX hUX

/-- A property of the elements of `κ` that is definable with parameters in `X` and holds almost
everywhere holds at the seed. -/
theorem of_ae {R : V → V → Prop} (hR : SkP (Vs Λ) g c fun z => R (pfst z) (psnd z)) {x : V}
    (hx : x ∈ X) (h : sep κ (R x) ∈ U)
    (hRd : DP fun c : Fin 1 → V => R x (c 0) := by prove_def) : R x γ := by
  have hR' : SkP (Vs Λ) g c fun z => R (pfst (pfst (pfst z))) (psnd z) :=
    (SkP.comp hB hR (G := fun z => opair (pfst (pfst (pfst z))) (psnd z)) (by prove_sk)).congr
      fun z _ => by simp only [pfst_opair, psnd_opair]
  obtain ⟨A, hA, h1⟩ := (isElem_iff.1 hX).exists_mem hB (x := opair x U)
    (P := fun p A => A ∈ psnd p ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ A → R (pfst p) ξ) (by prove_sk)
    (hX.opair_mem hx hUX) ⟨_, isTrans_Vs hΛ.1 _ (hX.1 U hUX) _ h, by simpa using h,
      fun ξ _ hξ => by simpa using ((mem_sep hRd).1 hξ).2⟩
  simp only [pfst_opair, psnd_opair] at h1
  have h2 := hγ.2 A hA h1.1
  exact h1.2 γ (isTrans_Vs hΛ.1 _ (hX.1 A hA) γ h2) h2

include hU

theorem iff_ae {R : V → V → Prop} (hR : SkP (Vs Λ) g c fun z => R (pfst z) (psnd z)) {x : V}
    (hx : x ∈ X) (hRd : DP fun c : Fin 1 → V => R x (c 0) := by prove_def) :
    R x γ ↔ sep κ (R x) ∈ U := by
  refine ⟨fun h => (hU.compl.ae_or_not (R x) hRd).resolve_right fun h1 => ?_,
    fun h => hγ.of_ae hΛ hB hX hUX hR hx h hRd⟩
  exact hγ.of_ae hΛ hB hX hUX (R := fun x ξ => ¬ R x ξ) (SkP.not hB hR) hx h1 hRd.not h

/-- A Skolem function with a parameter in `X` that is constant almost everywhere has a value in `X`
at the seed. -/
theorem app_mem_of_const {f x w : V} (hf : f ∈ Sk (Vs Λ) g c) (hx : x ∈ X)
    (h : sep κ (fun ξ => app f (opair x ξ) = w) ∈ U) : app f (opair x γ) ∈ X := by
  have hUΛ := hX.1 U hUX
  have hκΛ : κ ∈ Vs Λ := isTrans_Vs hΛ.1 _ hUΛ _ hU.compl.univ_mem
  have hw : w ∈ Vs Λ := by
    obtain ⟨ξ, hξ, rfl⟩ := hU.compl.exists_of_ae h
    exact Sk.app_mem hB hf (hB.opair_mem _ _ (hX.1 x hx) (isTrans_Vs hΛ.1 _ hκΛ ξ hξ))
  obtain ⟨v, hv, A, -, h1, h2⟩ := (isElem_iff.1 hX).exists_mem hB (x := opair x U)
    (P := fun p v => ∃ A, A ∈ Vs Λ ∧ (A ∈ psnd p ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ A →
      app f (opair (pfst p) ξ) = v)) (by prove_sk) (hX.opair_mem hx hUX)
    ⟨w, hw, _, isTrans_Vs hΛ.1 _ hUΛ _ h, by simpa using h, fun ξ _ hξ => by
      simpa using ((mem_sep).1 hξ).2⟩
  simp only [pfst_opair, psnd_opair] at h1 h2
  have h3 := hγ.of_ae hΛ hB hX hUX (R := fun p ξ => app f (opair (pfst p) ξ) = psnd p)
    (by prove_sk) (hX.opair_mem hx hv) (hU.compl.mono _ _ h1 (fun ξ hξ => (mem_sep).2
      ⟨hU.compl.subset _ h1 ξ hξ, by
        simpa using h2 ξ (isTrans_Vs hΛ.1 _ (isTrans_Vs hΛ.1 _ hUΛ _ h1) ξ hξ) hξ⟩)
      fun ξ hξ => ((mem_sep).1 hξ).1)
  simp only [pfst_opair, psnd_opair] at h3
  exact h3 ▸ hv

end IsSeed

end Hull

section HullZFC

variable [IsZFC V] {Λ g c X κ U γ : V}

variable (Λ g c X γ) in
/-- The hull `X[γ]` of the elementary submodel `X` of `(V_Λ, ∈, g, c)` and `γ`: the set of the
values `f(γ)` of the functions `f` that are definable with parameters in `X`. -/
noncomputable def hullAt : V := hul (Vs Λ) g c X (upair γ γ)

@[defn] protected theorem DT.hullAt {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DT fun d => hullAt (f d) (g d) (h d) (k d) (l d) := by unfold Larson2012.hullAt; prove_def

theorem mem_hullAt {z : V} :
    z ∈ hullAt Λ g c X γ ↔ ∃ f, f ∈ Sk (Vs Λ) g c ∧ ∃ x, x ∈ X ∧ z = app f (opair x γ) := by
  rw [hullAt, mem_hul]
  simp only [mem_upair, or_self, exists_eq_left]

section

variable (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X) (hγ : γ ∈ Vs Λ)

include hB hX hγ

theorem isElem_hullAt : IsElem (Vs Λ) g c (hullAt Λ g c X γ) := isElem_hul_singleton hB hX hγ

theorem subset_hullAt : X ⊆ hullAt Λ g c X γ :=
  subset_hul_left hB hX.1 (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hγ)
    ⟨γ, by simp⟩

theorem mem_hullAt_self : γ ∈ hullAt Λ g c X γ :=
  subset_hul_right hB hX.1 (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hγ) hX.2.1 γ
    (by simp)

end

namespace IsSeed

variable (hγ : IsSeed κ U X γ) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
  (hX : IsElem (Vs Λ) g c X) (hU : IsMeasOn U κ) (hUX : U ∈ X)

include hγ hΛ hB hX hU hUX

omit hB in
theorem mem_Vs : γ ∈ Vs Λ :=
  isTrans_Vs hΛ.1 _ (isTrans_Vs hΛ.1 _ (hX.1 U hUX) _ hU.compl.univ_mem) γ hγ.1

theorem mem_of_mem_ord {ξ : V} (hξ : ξ ∈ X) (hξκ : ξ ∈ κ) : ξ ∈ γ :=
  hγ.of_ae hΛ hB hX hUX (R := fun x s => x ∈ s) (by prove_sk) hξ (hU.ae_gt hξκ)

theorem dl_subset : dl κ X ⊆ γ := fun z hz => by
  obtain ⟨ξ, hξ, hz⟩ := mem_sUnion.1 hz
  obtain ⟨h1, h2⟩ := mem_inter.1 hξ
  exact (hU.card.1.mem hγ.1).trans hz (hγ.mem_of_mem_ord hΛ hB hX hU hUX h1 h2)

/-- **The end-extension property.** The hull `X[γ]` end-extends `X` below `κ`: an element of `X[γ]`
of rank less than some element of `X ∩ κ` belongs to `X`. -/
theorem endExt : EndExt κ (hullAt Λ g c X γ) X := by
  have hγΛ := hγ.mem_Vs hΛ hX hU hUX
  refine .of_mem (subset_hullAt hB hX hγΛ) fun z hz hzV => ?_
  obtain ⟨f, hf, x, hx, rfl⟩ := mem_hullAt.1 hz
  obtain ⟨δ, hδ, hzδ⟩ := mem_sUnion.1 ((SetModel.mem_Vs (isOrd_dl hU.card.1 X)).1 hzV)
  obtain ⟨hδX, hδκ⟩ := mem_inter.1 hδ
  have hδo := hU.card.1.mem hδκ
  have hVX := hX.Vs_mem hΛ hB hδo hδX
  -- the function has values in `V_δ` almost everywhere, so it is constant almost everywhere
  have h1 := (hγ.iff_ae hΛ hB hX hU hUX (R := fun p ξ => app f (opair (pfst p) ξ) ∈ psnd p)
    (by prove_sk) (hX.opair_mem hx hVX)).1 (by
      simpa only [pfst_opair, psnd_opair] using (SetModel.mem_Vs hδo).2 hzδ)
  simp only [pfst_opair, psnd_opair] at h1
  obtain ⟨w, -, h2⟩ := hU.compl.exists_const hU.omega_subset (hU.isInacc.sizeLt_Vs hδκ) h1
  exact hγ.app_mem_of_const hΛ hB hX hU hUX hf hx h2

/-- The hull `X[γ]` has the same supremum as `X` below each regular cardinal of `X` above `κ`. -/
theorem dl_eq {ρ : V} (hρ : IsReg ρ) (hκρ : κ ∈ ρ) (hρX : ρ ∈ X) :
    dl ρ (hullAt Λ g c X γ) = dl ρ X := by
  have hγΛ := hγ.mem_Vs hΛ hX hU hUX
  have hκX := hU.mem_of_mem hΛ hB hX hUX
  refine Subset.antisymm (fun ξ hξ => ?_) (dl_mono (subset_hullAt hB hX hγΛ))
  obtain ⟨z, hz, hξ⟩ := mem_sUnion.1 hξ
  obtain ⟨hz, hzρ⟩ := mem_inter.1 hz
  obtain ⟨f, hf, x, hx, rfl⟩ := mem_hullAt.1 hz
  -- the values of the function in `ρ` are bounded by some `δ ∈ X ∩ ρ`
  obtain ⟨δ, hδX, hδρ, h1⟩ := (isElem_iff.1 hX).exists_mem hB (x := opair x (opair κ ρ))
    (P := fun p δ => δ ∈ psnd (psnd p) ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ pfst (psnd p) →
      app f (opair (pfst p) ξ) ∈ psnd (psnd p) → app f (opair (pfst p) ξ) ∈ δ) (by prove_sk)
    (hX.opair_mem hx (hX.opair_mem hκX hρX)) (by
      obtain ⟨δ, hδ, h⟩ := (hρ.smallCard (hρ.1.1.trans hU.omega_mem hκρ)).bounded
        (a := sep κ fun ξ => app f (opair x ξ) ∈ ρ) (F := fun ξ => app f (opair x ξ))
        ⟨κ, hκρ, leC_of_subset fun z hz => ((mem_sep).1 hz).1⟩ (by prove_def)
        fun ξ hξ => ((mem_sep).1 hξ).2
      simp only [pfst_opair, psnd_opair]
      exact ⟨δ, isTrans_Vs hΛ.1 _ (hX.1 ρ hρX) δ hδ, hδ, fun ξ _ hξ h1 => h ξ
        ((mem_sep).2 ⟨hξ, h1⟩)⟩)
  simp only [pfst_opair, psnd_opair] at hδρ h1
  exact mem_sUnion.2 ⟨δ, mem_inter.2 ⟨hδX, hδρ⟩,
    (hρ.1.1.mem hδρ).trans hξ (h1 γ hγΛ hγ.1 hzρ)⟩

/-- If `U` is normal, then `X[γ] ∩ γ = X ∩ γ`. -/
theorem inter_eq (hN : IsNormalOn U κ) : hullAt Λ g c X γ ∩ γ = X ∩ γ := by
  have hγΛ := hγ.mem_Vs hΛ hX hU hUX
  refine Subset.antisymm (fun z hz => ?_) fun z hz => mem_inter.2
    ⟨subset_hullAt hB hX hγΛ z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  obtain ⟨hz, hzγ⟩ := mem_inter.1 hz
  refine mem_inter.2 ⟨?_, hzγ⟩
  obtain ⟨f, hf, x, hx, rfl⟩ := mem_hullAt.1 hz
  -- the function is regressive almost everywhere, so it is constant almost everywhere
  have h1 := (hγ.iff_ae hΛ hB hX hU hUX (R := fun p ξ => app f (opair p ξ) ∈ ξ) (by prove_sk)
    hx).1 hzγ
  have h2 : ∀ ξ, ξ ∈ κ → app (lam κ fun ξ => app f (opair x ξ)) ξ = app f (opair x ξ) :=
    fun ξ hξ => app_lam hξ
  obtain ⟨w, h3⟩ := hN (lam κ fun ξ => app f (opair x ξ)) (isFn_lam _)
    (hU.compl.ae_mono h1 fun ξ hξ h => by rwa [h2 ξ hξ])
  exact hγ.app_mem_of_const hΛ hB hX hU hUX hf hx
    (hU.compl.ae_mono h3 fun ξ hξ h => by rwa [h2 ξ hξ] at h)

omit hUX in
/-- If `Λ` is a regular cardinal, then the elements of the hull `X[γ]` are the values `f(γ)` of the
functions `f ∈ X` from `κ` to `V_Λ`. -/
theorem hullAt_eq (hΛr : IsReg Λ) (hκX : κ ∈ X) :
    hullAt Λ g c X γ = repl (sep X fun f => IsFunc f κ (Vs Λ)) fun f => app f γ := by
  have hκΛ : κ ∈ Λ := by simpa [rk_ord hU.card.1] using (SetModel.mem_Vs hΛ.1).1 (hX.1 κ hκX)
  have hγΛ : γ ∈ Vs Λ := isTrans_Vs hΛ.1 _ (hX.1 κ hκX) γ hγ.1
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨f, hf, x, hx, rfl⟩ := mem_hullAt.1 hz
    have hin : ∀ ξ, ξ ∈ κ → app f (opair x ξ) ∈ Vs Λ := fun ξ hξ =>
      Sk.app_mem hB hf (hB.opair_mem _ _ (hX.1 x hx) (isTrans_Vs hΛ.1 _ (hX.1 κ hκX) ξ hξ))
    -- the values of the function belong to some `W ∈ X`
    obtain ⟨W, hWX, h1⟩ := (isElem_iff.1 hX).exists_mem hB (x := opair x κ)
      (P := fun p W => ∀ ξ, ξ ∈ Vs Λ → ξ ∈ psnd p → app f (opair (pfst p) ξ) ∈ W) (by prove_sk)
      (hX.opair_mem hx hκX) (by
        obtain ⟨β, hβ, h⟩ := (hΛr.smallCard (hΛ.1.trans hU.omega_mem hκΛ)).bounded (a := κ)
          (F := fun ξ => rk (app f (opair x ξ))) ⟨κ, hκΛ, .refl _⟩ (by prove_def)
          fun ξ hξ => (SetModel.mem_Vs hΛ.1).1 (hin ξ hξ)
        simp only [pfst_opair, psnd_opair]
        exact ⟨Vs β, Vs_mem_Vs hΛ hβ, fun ξ _ hξ => (SetModel.mem_Vs (hΛ.1.mem hβ)).2 (h ξ hξ)⟩)
    simp only [pfst_opair, psnd_opair] at h1
    have h2 : ∀ ξ, ξ ∈ κ → app f (opair x ξ) ∈ W := fun ξ hξ =>
      h1 ξ (isTrans_Vs hΛ.1 _ (hX.1 κ hκX) ξ hξ) hξ
    refine (mem_repl (by prove_def)).2 ⟨_, (mem_sep).2
      ⟨(isElem_iff.1 hX).cut hB hf hx hκX hWX, ?_, fun ξ hξ => ?_⟩, (app_cut hγ.1 (h2 γ hγ.1)).symm⟩
    · exact fun p hp => by
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (cut_subset _ _ _ _ p hp)
        exact opair_mem_prod.2 ⟨ha, isTrans_Vs hΛ.1 _ (hX.1 W hWX) b hb⟩
    · exact ⟨_, opair_mem_cut.2 ⟨hξ, h2 ξ hξ, rfl⟩, fun b hb => (opair_mem_cut.1 hb).2.2⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact (isElem_hullAt hB hX hγΛ).app_mem hΛ hB
      (subset_hullAt hB hX hγΛ f ((mem_sep).1 hf).1) (mem_hullAt_self hB hX hγΛ)

end IsSeed

/-- **Theorem 1.20** of P. B. Larson, *Notes on getting presaturation from collapsing a Woodin
cardinal*. Let `U` be a normal ultrafilter on `κ`, let `λ > κ` be a regular cardinal, and let `X` be
an elementary submodel of `V_λ` of size less than `κ` with `U ∈ X`. Let `γ` be an element of
`⋂ (X ∩ U)`, and let `Y = {f(γ) | f : κ → V_λ, f ∈ X}`. Then `X ⊆ Y`, `Y` is an elementary submodel
of `V_λ`, and `Y ∩ γ = X ∩ γ`. Such a `γ` exists.

The elementary submodels are those of a structure `(V_λ, ∈, g, c)`, where `g` is a choice function
and `c` a constant, so that they are the sets that are closed under the Skolem functions. -/
theorem presat_theorem1_20 (hU : IsMeasOn U κ) (hN : IsNormalOn U κ) (hΛ : IsReg Λ)
    (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X) (hXκ : SizeLt X κ) (hUX : U ∈ X) :
    (∃ γ, γ ∈ κ ∧ ∀ A, A ∈ X → A ∈ U → γ ∈ A) ∧
    ∀ γ Y, (γ ∈ κ ∧ ∀ A, A ∈ X → A ∈ U → γ ∈ A) →
      Y = repl (sep X fun f => IsFunc f κ (Vs Λ)) (fun f => app f γ) →
      X ⊆ Y ∧ IsElem (Vs Λ) g c Y ∧ Y ∩ γ = X ∩ γ := by
  refine ⟨⟨_, hU.isSeed_seed hXκ⟩, fun γ Y hγ hY => ?_⟩
  have hκX := hU.mem_of_mem hΛ.1 hB hX hUX
  have hγΛ := IsSeed.mem_Vs hγ hΛ.1 hX hU hUX
  rw [← IsSeed.hullAt_eq hγ hΛ.1 hB hX hU hΛ hκX] at hY
  subst hY
  exact ⟨subset_hullAt hB hX hγΛ, isElem_hullAt hB hX hγΛ,
    IsSeed.inter_eq hγ hΛ.1 hB hX hU hUX hN⟩

end HullZFC

/-! ### The parts of end-extensions of small rank -/

section Traces

variable [IsZF V] {Λ g c X Y κ : V} (hκ : IsLim κ) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
  (hX : IsElem (Vs Λ) g c X)

include hκ hΛ hB hX

theorem rk_mem_dl {z : V} (hz : z ∈ X) (hzκ : z ∈ Vs κ) : rk z ∈ dl κ X :=
  mem_sUnion.2 ⟨succ (rk z), mem_inter.2 ⟨hX.succ_mem hΛ hB (hX.rk_mem hΛ hB hz),
    hκ.2.2 _ ((mem_Vs hκ.1).1 hzκ)⟩, by simp⟩

/-- An end-extension of `X` below `κ` has the same elements as `X` in each set of `X ∩ V_κ`. -/
theorem endExt_inter_eq (h : EndExt κ Y X) {Z : V} (hZ : Z ∈ X) (hZκ : Z ∈ Vs κ) :
    Y ∩ Z = X ∩ Z := ext fun z => by
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hz => (h.mem_iff ((mem_Vs (isOrd_dl hκ.1 X)).2 ?_)).symm
  exact (isOrd_dl hκ.1 X).trans (rk_mem hz) (rk_mem_dl hκ hΛ hB hX hZ hZκ)

/-- An end-extension of `X` below `κ` has the same elements as `X` in `V_β`, for `β ∈ X ∩ κ`. -/
theorem endExt_inter_Vs_eq (h : EndExt κ Y X) {β : V} (hβ : β ∈ X) (hβκ : β ∈ κ) :
    Y ∩ Vs β = X ∩ Vs β :=
  endExt_inter_eq hκ hΛ hB hX h (hX.Vs_mem hΛ hB (hκ.1.mem hβκ) hβ) (Vs_mem_Vs hκ hβκ)

/-- The rank of `X ∩ V_κ` is `sup (X ∩ κ)`. -/
theorem rk_inter_Vs : rk (X ∩ Vs κ) = dl κ X := by
  refine Subset.antisymm (rk_subset (isOrd_dl hκ.1 X) fun z hz =>
    rk_mem_dl hκ hΛ hB hX (mem_inter.1 hz).1 (mem_inter.1 hz).2) fun ξ hξ => ?_
  obtain ⟨y, hy, hξ⟩ := mem_sUnion.1 hξ
  obtain ⟨hyX, hyκ⟩ := mem_inter.1 hy
  have h1 := rk_mem (mem_inter.2 ⟨hyX, ord_mem_Vs hκ hyκ⟩ : y ∈ X ∩ Vs κ)
  rw [rk_ord (hκ.1.mem hyκ)] at h1
  exact (isOrd_rk _).trans hξ h1

/-- For elementary submodels the two notions of end-extension agree: `Y ∩ V_κ` end-extends
`X ∩ V_κ`. -/
theorem endExtends_of_endExt (h : EndExt κ Y X) : EndExtends (Y ∩ Vs κ) (X ∩ Vs κ) := by
  refine ⟨fun z hz => mem_inter.2 ⟨h.1 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩, ext fun z => ?_⟩
  rw [rk_inter_Vs hκ hΛ hB hX]
  simp only [mem_inter]
  refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h.1 z h1, h2⟩, (mem_Vs (isOrd_dl hκ.1 X)).2
    (rk_mem_dl hκ hΛ hB hX h1 h2)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨(h.mem_iff h3).2 h1, h2⟩⟩

end Traces

/-! ### Chains of end-extensions -/

section Chain

variable [IsZFC V] {Λ g c X κ U : V}

variable (Λ g c κ U) in
/-- The hull of `X` and of its least seed. -/
noncomputable def hullStep (X : V) : V := hullAt Λ g c X (seed κ U X)

@[defn] protected theorem DT.hullStep {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DT fun d => hullStep (f d) (g d) (h d) (k d) (l d) (m d) := by
  unfold Larson2012.hullStep; prove_def

variable (Λ g c κ U X) in
/-- The chain of the iterated hulls of `X`: `X_0 = X`, `X_{ξ+1}` is the hull of `X_ξ` and of its
least seed, and `X_ξ` is the union of the earlier sets for limit ordinals `ξ`. It is defined at once
as the union of `X` and of the hulls of the earlier sets. -/
noncomputable def hullChain (ξ : V) : V :=
  recV (fun ξ G => X ∪ bigU ξ fun η => hullStep Λ g c κ U (app G η)) ξ

@[defn] protected theorem DT.hullChain {f g h k l m p : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) (hp : DT p) :
    DT fun d => hullChain (f d) (g d) (h d) (k d) (l d) (m d) (p d) := by
  unfold Larson2012.hullChain; prove_def

theorem mem_hullChain {ξ z : V} : z ∈ hullChain Λ g c X κ U ξ ↔
    z ∈ X ∨ ∃ η, η ∈ ξ ∧ z ∈ hullStep Λ g c κ U (hullChain Λ g c X κ U η) := by
  rw [hullChain, recV_eq, mem_union, mem_bigU (by prove_def)]
  refine or_congr_right (exists_congr fun η => and_congr_right fun hη => ?_)
  rw [app_lam hη]; rfl

theorem hullChain_empty : hullChain Λ g c X κ U ∅ = X := ext fun z => by
  rw [mem_hullChain]
  exact ⟨fun h => h.resolve_right fun ⟨η, hη, _⟩ => notMem_empty η hη, .inl⟩

theorem hullChain_mono {ξ η : V} (h : η ⊆ ξ) :
    hullChain Λ g c X κ U η ⊆ hullChain Λ g c X κ U ξ := fun z hz => by
  rw [mem_hullChain] at hz ⊢
  exact hz.imp_right fun ⟨ζ, hζ, hz⟩ => ⟨ζ, h ζ hζ, hz⟩

theorem subset_hullChain (ξ : V) : X ⊆ hullChain Λ g c X κ U ξ := fun _ hz =>
  mem_hullChain.2 (.inl hz)

/-- At a limit ordinal the chain is the union of the earlier sets. -/
theorem mem_hullChain_lim {ξ z : V} (hξ : IsLim ξ) : z ∈ hullChain Λ g c X κ U ξ ↔
    ∃ η, η ∈ ξ ∧ z ∈ hullChain Λ g c X κ U η := by
  refine ⟨fun hz => ?_, fun ⟨η, hη, hz⟩ => hullChain_mono (hξ.1.1 η hη) z hz⟩
  rcases mem_hullChain.1 hz with hz | ⟨η, hη, hz⟩
  · obtain ⟨η, hη⟩ := hξ.2.1
    exact ⟨η, hη, subset_hullChain η z hz⟩
  · exact ⟨succ η, hξ.2.2 η hη, mem_hullChain.2 (.inr ⟨η, by simp, hz⟩)⟩

/-- The assumptions on an elementary submodel that is extended below the measurable cardinal `κ`. -/
structure IsExtendable (Λ g c κ U X : V) : Prop where
  lim : IsLim Λ
  alg : IsAlg (Vs Λ) g c
  elem : IsElem (Vs Λ) g c X
  meas : IsMeasOn U κ
  mem : U ∈ X
  small : SizeLt X κ

namespace IsExtendable

variable (h : IsExtendable Λ g c κ U X)

include h

theorem isSeed : IsSeed κ U X (seed κ U X) := h.meas.isSeed_seed h.small

theorem subset_hullStep : X ⊆ hullStep Λ g c κ U X :=
  subset_hullAt h.alg h.elem (h.isSeed.mem_Vs h.lim h.elem h.meas h.mem)

theorem step : IsExtendable Λ g c κ U (hullStep Λ g c κ U X) where
  lim := h.lim
  alg := h.alg
  elem := isElem_hullAt h.alg h.elem (h.isSeed.mem_Vs h.lim h.elem h.meas h.mem)
  meas := h.meas
  mem := h.subset_hullStep U h.mem
  small := by
    have hκ := h.meas.isInacc.smallCard
    exact sizeLt_hul hκ h.small (hκ.singleton _)

omit h in
theorem hullChain_succ_of {η : V} (h : IsExtendable Λ g c κ U (hullChain Λ g c X κ U η)) :
    hullChain Λ g c X κ U (succ η) = hullStep Λ g c κ U (hullChain Λ g c X κ U η) := ext fun z => by
  refine ⟨fun hz => ?_, fun hz => mem_hullChain.2 (.inr ⟨η, by simp, hz⟩)⟩
  rcases mem_hullChain.1 hz with hz | ⟨ζ, hζ, hz'⟩
  · exact h.subset_hullStep z (subset_hullChain η z hz)
  · rcases mem_succ.1 hζ with hζ | hζ
    · exact h.subset_hullStep z (mem_hullChain.2 (.inr ⟨ζ, hζ, hz'⟩))
    · exact hζ ▸ hz'

/-- The stages of the chain before `κ` are extendable, and each stage end-extends the earlier
ones. -/
theorem chain {ξ : V} (hξ : IsOrd ξ) : ξ ⊆ κ → IsElem (Vs Λ) g c (hullChain Λ g c X κ U ξ) ∧
    (ξ ∈ κ → SizeLt (hullChain Λ g c X κ U ξ) κ) ∧ ∀ η, η ∈ ξ →
      EndExt κ (hullChain Λ g c X κ U ξ) (hullChain Λ g c X κ U η) := by
  have hκ := h.meas.isInacc.smallCard
  refine IsOrd.induction (P := fun ξ => ξ ⊆ κ → IsElem (Vs Λ) g c (hullChain Λ g c X κ U ξ) ∧
    (ξ ∈ κ → SizeLt (hullChain Λ g c X κ U ξ) κ) ∧ ∀ η, η ∈ ξ →
      EndExt κ (hullChain Λ g c X κ U ξ) (hullChain Λ g c X κ U η)) (fun ξ hξ ih hξκ => ?_) hξ
  -- the earlier stages
  have h1 : ∀ η, η ∈ ξ → IsExtendable Λ g c κ U (hullChain Λ g c X κ U η) := fun η hη => by
    obtain ⟨h1, h2, -⟩ := ih η hη (hκ.isOrd.1 η (hξκ η hη))
    exact ⟨h.lim, h.alg, h1, h.meas, subset_hullChain η U h.mem, h2 (hξκ η hη)⟩
  have h2 := fun η hη => hullChain_succ_of (h1 η hη)
  have h3 : ∀ η, η ∈ ξ →
      EndExt κ (hullChain Λ g c X κ U (succ η)) (hullChain Λ g c X κ U η) := fun η hη => by
    have h4 := h1 η hη
    rw [h2 η hη]
    exact h4.isSeed.endExt h4.lim h4.alg h4.elem h4.meas h4.mem
  have h4 : ξ ∈ κ → SizeLt (hullChain Λ g c X κ U ξ) κ := fun hξ' => by
    refine SmallCard.subset (y := X ∪ bigU ξ fun η => hullStep Λ g c κ U (hullChain Λ g c X κ U η))
      (fun z hz => ?_) (hκ.union h.small (hκ.bigU ⟨ξ, hξ', .refl _⟩ (by prove_def)
        fun η hη => (h1 η hη).step.small))
    rw [mem_union, mem_bigU (by prove_def)]
    exact mem_hullChain.1 hz
  rcases hξ.cases with rfl | ⟨ζ, hζ, rfl⟩ | hl
  · rw [hullChain_empty]
    exact ⟨h.elem, fun _ => h.small, fun η hη => (notMem_empty η hη).elim⟩
  · have hζ' : ζ ∈ succ ζ := by simp
    refine ⟨h2 ζ hζ' ▸ (h1 ζ hζ').step.elem, h4, fun η hη => ?_⟩
    rcases mem_succ.1 hη with hη | rfl
    · exact (h3 ζ hζ').trans hκ.isOrd ((ih ζ hζ' (hκ.isOrd.1 ζ (hξκ ζ hζ'))).2.2 η hη)
    · exact h3 η hζ'
  · have h6 : hullChain Λ g c X κ U ξ = sUnion (repl ξ (hullChain Λ g c X κ U)) := ext fun z => by
      rw [mem_hullChain_lim hl, ← bigU, mem_bigU (by prove_def)]
    refine ⟨?_, h4, fun η hη => .of_mem (hullChain_mono (hξ.1 η hη)) fun z hz hzV => ?_⟩
    · rw [h6]
      refine isElem_sUnion ?_ (fun Y hY => ?_) fun Y Y' hY hY' => ?_
      · obtain ⟨η, hη⟩ := hl.2.1
        exact ⟨_, mem_repl_of_mem hη (by prove_def)⟩
      · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hY
        exact (h1 η hη).elem
      · obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hY
        obtain ⟨ζ, hζ, rfl⟩ := (mem_repl (by prove_def)).1 hY'
        rcases (hξ.mem hη).mem_or_subset (hξ.mem hζ) with h7 | h7
        · exact ⟨_, hY', hullChain_mono ((hξ.mem hζ).1 η h7), Subset.refl _⟩
        · exact ⟨_, hY, Subset.refl _, hullChain_mono h7⟩
    · obtain ⟨ζ, hζ, hz⟩ := (mem_hullChain_lim hl).1 hz
      rcases (hξ.mem hη).mem_or_subset (hξ.mem hζ) with h7 | h7
      · exact (((ih ζ hζ (hκ.isOrd.1 ζ (hξκ ζ hζ))).2.2 η h7).mem_iff hzV).2 hz
      · exact hullChain_mono h7 z hz

theorem isElem_hullChain {ξ : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) :
    IsElem (Vs Λ) g c (hullChain Λ g c X κ U ξ) := (h.chain hξ' hξ).1

theorem hullChain_endExt {ξ η : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hη : η ∈ ξ) :
    EndExt κ (hullChain Λ g c X κ U ξ) (hullChain Λ g c X κ U η) := (h.chain hξ' hξ).2.2 η hη

/-- Each stage of the chain end-extends `X`. -/
theorem hullChain_endExt_self {ξ : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) :
    EndExt κ (hullChain Λ g c X κ U ξ) X := by
  rcases hξ'.cases with rfl | h1
  · rw [hullChain_empty]; exact .refl κ X
  · have h2 : ∅ ∈ ξ := by
      rcases h1 with ⟨β, hβ, rfl⟩ | h1
      · exact (isOrd_empty.mem_succ_iff hβ).2 fun z hz => (notMem_empty z hz).elim
      · exact empty_mem_lim h1
    simpa only [hullChain_empty] using h.hullChain_endExt hξ hξ' h2

theorem hullChain_of_mem {η : V} (hη : η ∈ κ) :
    IsExtendable Λ g c κ U (hullChain Λ g c X κ U η) := by
  have hκ := h.meas.card.1
  obtain ⟨h1, h2, -⟩ := h.chain (hκ.mem hη) (hκ.1 η hη)
  exact ⟨h.lim, h.alg, h1, h.meas, subset_hullChain η U h.mem, h2 hη⟩

theorem hullChain_succ {η : V} (hη : η ∈ κ) :
    hullChain Λ g c X κ U (succ η) = hullStep Λ g c κ U (hullChain Λ g c X κ U η) :=
  hullChain_succ_of (h.hullChain_of_mem hη)

theorem seed_mem {η ξ : V} (hξ : ξ ⊆ κ) (hη : η ∈ ξ) :
    seed κ U (hullChain Λ g c X κ U η) ∈ hullChain Λ g c X κ U ξ := by
  have h1 := h.hullChain_of_mem (hξ η hη)
  exact mem_hullChain.2 (.inr ⟨η, hη, mem_hullAt_self h.alg h1.elem
    (h1.isSeed.mem_Vs h.lim h1.elem h.meas h1.mem)⟩)

/-- The suprema of the stages below `κ` are strictly increasing. -/
theorem dl_mem_dl {η ξ : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hη : η ∈ ξ) :
    dl κ (hullChain Λ g c X κ U η) ∈ dl κ (hullChain Λ g c X κ U ξ) := by
  have hκ := h.meas.card.1
  have h1 := h.hullChain_of_mem (hξ η hη)
  have h2 := h1.isSeed.dl_subset h.lim h.alg h1.elem h.meas h1.mem
  refine mem_sUnion.2 ⟨_, mem_inter.2 ⟨(h.isElem_hullChain hξ hξ').succ_mem h.lim h.alg
    (h.seed_mem hξ hη), h.meas.isLim.2.2 _ h1.isSeed.1⟩, ?_⟩
  exact ((isOrd_dl hκ _).mem_succ_iff (hκ.mem h1.isSeed.1)).2 h2

/-- The supremum of the stage `ξ` below `κ` is at least `ξ`. -/
theorem subset_dl {ξ : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) :
    ξ ⊆ dl κ (hullChain Λ g c X κ U ξ) := by
  have hκ := h.meas.card.1
  refine IsOrd.induction (P := fun ξ => ξ ⊆ κ → ξ ⊆ dl κ (hullChain Λ g c X κ U ξ))
    (fun ξ hξ' ih hξ η hη => ?_) hξ' (by prove_def) hξ
  exact (hξ'.mem hη).mem_of_subset_of_mem (isOrd_dl hκ _) (ih η hη (hκ.1 η (hξ η hη)))
    (h.dl_mem_dl hξ hξ' hη)

omit h in
theorem mem_dl_hullChain_lim {ξ z : V} (hξ : IsLim ξ) : z ∈ dl κ (hullChain Λ g c X κ U ξ) ↔
    ∃ η, η ∈ ξ ∧ z ∈ dl κ (hullChain Λ g c X κ U η) := by
  simp only [dl, mem_sUnion, mem_inter, mem_hullChain_lim hξ]
  constructor
  · rintro ⟨y, ⟨⟨η, hη, hy⟩, hyκ⟩, hz⟩; exact ⟨η, hη, y, ⟨hy, hyκ⟩, hz⟩
  · rintro ⟨η, hη, y, ⟨hy, hyκ⟩, hz⟩; exact ⟨y, ⟨⟨η, hη, hy⟩, hyκ⟩, hz⟩

/-- The stages of the chain have the same suprema below the regular cardinals of `X` above `κ`. -/
theorem dl_hullChain {ξ ρ : V} (hξ : ξ ⊆ κ) (hρ : IsReg ρ) (hκρ : κ ∈ ρ) (hρX : ρ ∈ X) :
    dl ρ (hullChain Λ g c X κ U ξ) = dl ρ X := by
  have hκ := h.meas.card.1
  have key : ∀ η, IsOrd η → η ∈ κ → dl ρ (hullChain Λ g c X κ U η) = dl ρ X := fun η hη => by
    refine IsOrd.induction (P := fun η => η ∈ κ → dl ρ (hullChain Λ g c X κ U η) = dl ρ X)
      (fun η _ ih hηκ => Subset.antisymm (fun z hz => ?_) (dl_mono (subset_hullChain η))) hη
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    obtain ⟨hy, hyρ⟩ := mem_inter.1 hy
    rcases mem_hullChain.1 hy with hy | ⟨ζ, hζ, hy⟩
    · exact mem_sUnion.2 ⟨y, mem_inter.2 ⟨hy, hyρ⟩, hz⟩
    · have hζκ := hκ.trans hζ hηκ
      have h1 := h.hullChain_of_mem hζκ
      rw [← ih ζ hζ hζκ, ← h1.isSeed.dl_eq h.lim h.alg h1.elem h.meas h1.mem hρ hκρ
        (subset_hullChain ζ ρ hρX)]
      exact mem_sUnion.2 ⟨y, mem_inter.2 ⟨hy, hyρ⟩, hz⟩
  refine Subset.antisymm (fun z hz => ?_) (dl_mono (subset_hullChain ξ))
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  obtain ⟨hy, hyρ⟩ := mem_inter.1 hy
  rcases mem_hullChain.1 hy with hy | ⟨ζ, hζ, hy⟩
  · exact mem_sUnion.2 ⟨y, mem_inter.2 ⟨hy, hyρ⟩, hz⟩
  · have hζκ := hξ ζ hζ
    rw [← key (succ ζ) (hκ.mem hζκ).succ (h.meas.isLim.2.2 ζ hζκ), h.hullChain_succ hζκ]
    exact mem_sUnion.2 ⟨y, mem_inter.2 ⟨hy, hyρ⟩, hz⟩

omit h in
/-- The size of the stages of the chain. -/
theorem hullChain_leC {ξ μ : V} (hμ : IsOrd μ) (hω : omega ⊆ μ) (hX : X ≼ᶜ μ) (hξ : ξ ≼ᶜ μ)
    (hξ' : IsOrd ξ) : hullChain Λ g c X κ U ξ ≼ᶜ μ := by
  have hsk : Sk (Vs Λ) g c ≼ᶜ μ := by
    obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
    exact (h1.sizeLt_iff.1 (sizeLt_Sk h1.smallCard)).trans (leC_of_subset hω)
  have hstep : ∀ Y, Y ≼ᶜ μ → hullStep Λ g c κ U Y ≼ᶜ μ := fun Y hY => by
    have h1 : upair (seed κ U Y) (seed κ U Y) ≼ᶜ μ :=
      leC_of (F := fun _ => ∅) (fun _ _ => hω _ empty_mem_omega) fun a b ha hb _ => by
        rw [mem_upair, or_self] at ha hb; rw [ha, hb]
    exact (repl_leC _).trans ((prod_leC hsk ((prod_leC hY h1).trans (square_leC_ord hμ hω))).trans
      (square_leC_ord hμ hω))
  refine IsOrd.induction (P := fun ξ => ξ ≼ᶜ μ → hullChain Λ g c X κ U ξ ≼ᶜ μ)
    (fun ξ hξ' ih hξ => ?_) hξ' (by prove_def) hξ
  refine (leC_of_subset (y := X ∪ bigU ξ fun η => hullStep Λ g c κ U (hullChain Λ g c X κ U η))
    fun z hz => ?_).trans (union_leC_ord hμ hω hX (bigU_leC_ord hμ hω hξ (by prove_def)
      fun η hη => hstep _ (ih η hη ((leC_of_subset (hξ'.1 η hη)).trans hξ))))
  rw [mem_union, mem_bigU (by prove_def)]
  exact mem_hullChain.1 hz

theorem leC_hullChain {ξ : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) :
    ξ ≼ᶜ hullChain Λ g c X κ U ξ ∩ κ := by
  have hlt : ∀ η ζ, ζ ∈ ξ → η ∈ ζ →
      seed κ U (hullChain Λ g c X κ U η) ∈ seed κ U (hullChain Λ g c X κ U ζ) :=
    fun η ζ hζ hη => by
      have h1 := h.hullChain_of_mem (hξ ζ hζ)
      have h2 := h.hullChain_of_mem (hξ η (hξ'.trans hη hζ))
      exact h1.isSeed.mem_of_mem_ord h.lim h.alg h1.elem h.meas h1.mem
        (h.seed_mem (h.meas.card.1.1 ζ (hξ ζ hζ)) hη) h2.isSeed.1
  refine leC_of (F := fun η => seed κ U (hullChain Λ g c X κ U η)) (fun η hη => mem_inter.2
    ⟨h.seed_mem hξ hη, (h.hullChain_of_mem (hξ η hη)).isSeed.1⟩) fun η ζ hη hζ he => ?_
  rcases (hξ'.mem hη).trichotomy (hξ'.mem hζ) with h1 | h1 | h1
  · exact absurd (he ▸ hlt η ζ hζ h1) (mem_irrefl _)
  · exact h1
  · exact absurd (he ▸ hlt ζ η hη h1) (mem_irrefl _)

/-! ### End-extensions with a prescribed trace on `κ` -/

/-- **End-extensions of a prescribed size.** For each infinite cardinal `μ ≤ κ` with `|X| ≤ μ`, some
elementary submodel `Y` of size `μ`, with `|Y ∩ κ| = μ`, end-extends `X` below `κ`. The suprema
below the regular cardinals of `X` above `κ` do not change. -/
theorem exists_endExt_size {μ : V} (hμ : IsCard μ) (hω : omega ⊆ μ) (hμκ : μ ⊆ κ) (hX : X ≼ᶜ μ) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ EndExt κ Y X ∧ Y ≼ᶜ μ ∧ μ ≼ᶜ Y ∩ κ ∧
      ∀ ρ, IsReg ρ → κ ∈ ρ → ρ ∈ X → dl ρ Y = dl ρ X :=
  ⟨hullChain Λ g c X κ U μ, h.isElem_hullChain hμκ hμ.1, h.hullChain_endExt_self hμκ hμ.1,
    hullChain_leC hμ.1 hω hX (.refl μ) hμ.1, h.leC_hullChain hμκ hμ.1,
    fun _ h1 h2 h3 => h.dl_hullChain hμκ h1 h2 h3⟩

/-- **End-extensions of a prescribed order type.** For each uncountable cardinal `μ ≤ κ` with
`|X| < μ`, some elementary submodel `Y` of size `μ` end-extends `X` below `κ`, and `Y ∩ κ` has the
order type `μ`. -/
theorem exists_endExt_ot {μ : V} (hμ : IsCard μ) (hω : omega ∈ μ) (hμκ : μ ⊆ κ)
    (hX : SizeLt X μ) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ EndExt κ Y X ∧ Y ≼ᶜ μ ∧ ot (Y ∩ κ) = μ ∧
      ∀ ρ, IsReg ρ → κ ∈ ρ → ρ ∈ X → dl ρ Y = dl ρ X := by
  have hκ := h.meas.card.1
  have hω' := hμ.1.1 _ hω
  obtain ⟨α, hα, hXα⟩ := hX
  have hYo : ∀ a, a ∈ hullChain Λ g c X κ U μ ∩ κ → IsOrd a := fun a ha =>
    hκ.mem (mem_inter.1 ha).2
  have ho : IsOrd (ot (hullChain Λ g c X κ U μ ∩ κ)) := isOrd_ot hYo
  refine ⟨hullChain Λ g c X κ U μ, h.isElem_hullChain hμκ hμ.1, h.hullChain_endExt_self hμκ hμ.1,
    hullChain_leC hμ.1 hω' (hXα.trans (leC_of_subset (hμ.1.1 α hα))) (.refl μ) hμ.1,
    Subset.antisymm (fun a ha => ?_) (hμ.subset_of_leC ho
      ((h.leC_hullChain hμκ hμ.1).trans (leC_ot hYo))),
    fun _ h1 h2 h3 => h.dl_hullChain hμκ h1 h2 h3⟩
  -- a proper initial segment of `Y ∩ κ` is contained in an earlier stage of the chain
  obtain ⟨b, hb, rfl⟩ := (mem_ot_iff hYo).1 ha
  obtain ⟨hbY, hbκ⟩ := mem_inter.1 hb
  obtain ⟨η, hη, hbη⟩ := (mem_hullChain_lim (hμ.isLim hω')).1 hbY
  have hηκ := hμκ η hη
  let ν : V := omega ∪ (α ∪ η)
  have hν : ν ∈ μ := hμ.1.union_mem hω (hμ.1.union_mem hα hη)
  have hωη : hullChain Λ g c X κ U η ≼ᶜ ν := hullChain_leC (hμ.1.mem hν)
    (fun z hz => mem_union.2 (.inl hz))
    (hXα.trans (leC_of_subset fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))))
    (leC_of_subset fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) (hμ.1.mem hη)
  have h1 : hullChain Λ g c X κ U μ ∩ κ ∩ b ⊆ hullChain Λ g c X κ U η := fun z hz => by
    obtain ⟨hz, hzb⟩ := mem_inter.1 hz
    have hzo := hκ.trans hzb hbκ
    refine ((h.hullChain_endExt hμκ hμ.1 hη).mem_iff ?_).2 (mem_inter.1 hz).1
    rw [mem_Vs (isOrd_dl hκ _), rk_ord (hκ.mem hzo)]
    exact mem_sUnion.2 ⟨b, mem_inter.2 ⟨hbη, hbκ⟩, hzb⟩
  have hSo : ∀ a, a ∈ hullChain Λ g c X κ U μ ∩ κ ∩ b → IsOrd a := fun a ha =>
    hYo a (mem_inter.1 ha).1
  refine (hμ.mem_iff (isOrd_ot hSo)).2 fun h2 => hμ.2 ν hν ?_
  exact h2.trans ((ot_leC hSo).trans ((leC_of_subset h1).trans hωη))

/-- **End-extensions with the supremum in a stationary set.** If `S` meets each closed unbounded
subset of `κ`, then some elementary submodel `Y` of size less than `κ` end-extends `X` below `κ`,
and `sup (Y ∩ κ) ∈ S`. -/
theorem exists_endExt_dl_mem {S : V} (hS : ∀ C, IsClubOrd C κ → ∃ β, β ∈ C ∧ β ∈ S) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ EndExt κ Y X ∧ SizeLt Y κ ∧ dl κ Y ∈ S ∧
      ∀ ρ, IsReg ρ → κ ∈ ρ → ρ ∈ X → dl ρ Y = dl ρ X := by
  have hκ := h.meas.card.1
  have hs := h.meas.isInacc.smallCard
  let D : V → V := fun ξ => dl κ (hullChain Λ g c X κ U ξ)
  have hD : ∀ ξ, ξ ∈ κ → D ξ ∈ κ := fun ξ hξ => dl_mem hs (h.hullChain_of_mem hξ).small
  have hsub : ∀ ξ, ξ ∈ κ → ξ ⊆ κ := hκ.1
  have hDo : ∀ ξ, IsOrd (D ξ) := fun ξ => isOrd_dl hκ _
  have hlt : ∀ η ξ, ξ ∈ κ → (η ∈ ξ ↔ η ∈ κ ∧ D η ∈ D ξ) := fun η ξ hξ => by
    refine ⟨fun hη => ⟨hκ.trans hη hξ, h.dl_mem_dl (hsub ξ hξ) (hκ.mem hξ) hη⟩, fun ⟨hη, h1⟩ => ?_⟩
    rcases (hκ.mem hη).trichotomy (hκ.mem hξ) with h2 | rfl | h2
    · exact h2
    · exact absurd h1 (mem_irrefl _)
    · exact absurd ((hDo _).trans h1 (h.dl_mem_dl (hsub η hη) (hκ.mem hη) h2)) (mem_irrefl _)
  -- the suprema of the stages form a closed unbounded set
  obtain ⟨β, hβ, hβS⟩ := hS (repl κ D) ⟨fun β hβ => by
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hβ
      exact hD ξ hξ, fun β hβ => ⟨D β, mem_repl_of_mem hβ (by prove_def),
        h.subset_dl (hsub β hβ) (hκ.mem hβ)⟩, fun β hβ hl hcof => by
    let ζ : V := sep κ fun ξ => D ξ ∈ β
    have hmem : ∀ ξ, ξ ∈ ζ ↔ ξ ∈ κ ∧ D ξ ∈ β := fun ξ => mem_sep (by prove_def)
    have hζo : IsOrd ζ := ⟨fun ξ hξ η hη => by
      obtain ⟨h1, h2⟩ := (hmem ξ).1 hξ
      obtain ⟨h3, h4⟩ := (hlt η ξ h1).1 hη
      exact (hmem η).2 ⟨h3, hl.1.trans h4 h2⟩, fun ξ hξ => (hκ.mem ((hmem ξ).1 hξ).1).1⟩
    have hcof' : ∀ ξ, ξ ∈ β → ∃ η, η ∈ ζ ∧ ξ ⊆ D η := fun ξ hξ => by
      obtain ⟨γ, hγ, h1, h2⟩ := hcof ξ hξ
      obtain ⟨η, hη, rfl⟩ := (mem_repl (by prove_def)).1 hγ
      exact ⟨η, (hmem η).2 ⟨hη, h1⟩, h2⟩
    have hζl : IsLim ζ := by
      refine ⟨hζo, ?_, fun ξ hξ => ?_⟩
      · obtain ⟨ξ, hξ⟩ := hl.2.1
        obtain ⟨η, hη, -⟩ := hcof' ξ hξ
        exact ⟨η, hη⟩
      · obtain ⟨h1, h2⟩ := (hmem ξ).1 hξ
        obtain ⟨η, hη, h3⟩ := hcof' _ (hl.2.2 _ h2)
        have h4 : ξ ∈ η := (hlt ξ η ((hmem η).1 hη).1).2 ⟨h1, h3 _ (by simp)⟩
        rcases (hκ.mem h1).succ.trichotomy (hζo.mem hη) with h5 | h5 | h5
        · exact hζo.trans h5 hη
        · exact h5 ▸ hη
        · rcases mem_succ.1 h5 with h6 | rfl
          · exact absurd h4 (mem_asymm h6)
          · exact absurd h4 (mem_irrefl _)
    have hζκ : ζ ∈ κ := by
      refine hζo.mem_of_subset_of_mem hκ (fun ξ hξ => ?_) hβ
      obtain ⟨h1, h2⟩ := (hmem ξ).1 hξ
      exact (hκ.mem h1).mem_of_subset_of_mem hl.1 (h.subset_dl (hsub ξ h1) (hκ.mem h1)) h2
    refine (mem_repl (by prove_def)).2 ⟨ζ, hζκ, ext fun z => ?_⟩
    change z ∈ β ↔ z ∈ dl κ (hullChain Λ g c X κ U ζ)
    rw [mem_dl_hullChain_lim hζl]
    constructor
    · intro hz
      obtain ⟨η, hη, h1⟩ := hcof' _ (hl.2.2 z hz)
      exact ⟨η, hη, h1 z (by simp)⟩
    · rintro ⟨η, hη, hz⟩
      exact hl.1.trans hz ((hmem η).1 hη).2⟩
  obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hβ
  have h1 := h.hullChain_of_mem hξ
  exact ⟨_, h1.elem, h.hullChain_endExt_self (hsub ξ hξ) (hκ.mem hξ), h1.small, hβS,
    fun _ h1 h2 h3 => h.dl_hullChain (hsub ξ hξ) h1 h2 h3⟩

/-- **End-extensions of a prescribed size with the supremum in a stationary set.** Let `ν` be an
infinite ordinal with `|X| ≤ |ν|`, and let `S` meet each closed unbounded subset of `κ`. If the
limit ordinals in `S` have cofinality at most `|ν|`, then some elementary submodel `Y` of size at
most `|ν|` end-extends `X` below `κ`, and `sup (Y ∩ κ) ∈ S`. It is the hull of `X` and of a cofinal
subset of `Y' ∩ κ`, for an end-extension `Y'` of size less than `κ` with `sup (Y' ∩ κ) ∈ S`. -/
theorem exists_endExt_dl_mem_leC {S ν : V} (hS : ∀ C, IsClubOrd C κ → ∃ β, β ∈ C ∧ β ∈ S)
    (hν : IsOrd ν) (hω : omega ⊆ ν) (hX : X ≼ᶜ ν) (hc : ∀ β, β ∈ S → IsLim β → cof β ≼ᶜ ν) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ EndExt κ Y X ∧ Y ≼ᶜ ν ∧ dl κ Y ∈ S ∧
      ∀ ρ, IsReg ρ → κ ∈ ρ → ρ ∈ X → dl ρ Y = dl ρ X := by
  have hκ := h.meas.card.1
  obtain ⟨Y, hY, hYX, -, hYS, hYρ⟩ := h.exists_endExt_dl_mem hS
  have hYl : IsLim (dl κ Y) := by
    refine ⟨isOrd_dl hκ Y, ⟨∅, mem_sUnion.2 ⟨succ ∅, mem_inter.2 ⟨hY.succ_mem h.lim h.alg
      (hY.empty_mem h.alg), h.meas.isLim.2.2 _ (empty_mem_lim h.meas.isLim)⟩, by simp⟩⟩,
      fun β hβ => ?_⟩
    obtain ⟨y, hy, hβy⟩ := mem_sUnion.1 hβ
    obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
    refine mem_sUnion.2 ⟨succ y, mem_inter.2 ⟨hY.succ_mem h.lim h.alg hy,
      h.meas.isLim.2.2 y hyκ⟩, ?_⟩
    have hyo := hκ.mem hyκ
    exact ((hyo.mem hβy).succ.mem_succ_iff hyo).2 fun z hz => by
      rcases mem_succ.1 hz with hz | rfl
      · exact hyo.trans hz hβy
      · exact hβy
  -- a cofinal subset of `Y ∩ κ` of size at most `|ν|`
  obtain ⟨D, hD, hDc, hDcof⟩ := exists_cofinal_subset hYl
  let e : V → V := fun δ => lst fun y => y ∈ Y ∧ y ∈ κ ∧ δ ∈ y
  have he : ∀ δ, δ ∈ D → e δ ∈ Y ∧ e δ ∈ κ ∧ δ ∈ e δ := fun δ hδ => by
    obtain ⟨y, hy, hδy⟩ := mem_sUnion.1 (hD δ hδ)
    obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
    exact (lst_spec (hκ.mem hyκ) (P := fun y => y ∈ Y ∧ y ∈ κ ∧ δ ∈ y) ⟨hy, hyκ, hδy⟩).2.1
  have hE : ∀ y, y ∈ repl D e → y ∈ Y := fun y hy => by
    obtain ⟨δ, hδ, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact (he δ hδ).1
  have hXY := hYX.1
  have hsub : X ∪ repl D e ⊆ Y := fun z hz => (mem_union.1 hz).elim (hXY z) (hE z)
  have h1 : Hull (Vs Λ) g c (X ∪ repl D e) ⊆ Y := Hull_subset hsub hY
  have h2 : X ⊆ Hull (Vs Λ) g c (X ∪ repl D e) := fun z hz =>
    subset_Hull z (mem_union.2 (.inl hz))
  have h3 : dl κ (Hull (Vs Λ) g c (X ∪ repl D e)) = dl κ Y := by
    refine Subset.antisymm (dl_mono h1) fun β hβ => ?_
    obtain ⟨δ, hδ, hβδ⟩ := hDcof β hβ
    obtain ⟨-, h4, h5⟩ := he δ hδ
    exact mem_sUnion.2 ⟨e δ, mem_inter.2 ⟨subset_Hull _ (mem_union.2 (.inr
      (mem_repl_of_mem hδ (by prove_def)))), h4⟩, (hκ.mem h4).trans hβδ h5⟩
  obtain ⟨x, hx⟩ := h.elem.2.1
  refine ⟨_, isElem_Hull h.alg (Subset.trans hsub hY.1) ⟨x, mem_union.2 (.inl hx)⟩,
    .of_mem h2 fun z hz hzV => (hYX.mem_iff hzV).2 (h1 z hz), ?_, h3 ▸ hYS,
    fun ρ hρ hκρ hρX => Subset.antisymm (fun z hz => ?_) (dl_mono h2)⟩
  · refine sizeLt_csucc_iff.1 (sizeLt_Hull (smallCard_csucc (leC_of_subset hω))
      (sizeLt_csucc_iff.2 (union_leC_ord hν hω hX ?_)))
    exact (repl_leC _).trans (hDc.trans (hc _ hYS hYl))
  · rw [← hYρ ρ hρ hκρ hρX]; exact dl_mono h1 z hz

end IsExtendable

end Chain

end Larson2012
