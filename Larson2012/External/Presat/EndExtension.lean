module

public import Larson2012.External.Presat.Measurable
public import Larson2012.Basic.SetTheory.SkolemClosure
public import SetModel.StationaryTower.EndExtension

/-!
# End-extensions of elementary submodels at a measurable cardinal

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

end ZF

section Hull

variable [IsZF V] {Λ g c X κ U γ : V}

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
/-- The hull `X[γ]` of the elementary submodel `X` of `(V_Λ, ∈, g, c)` and `γ`: the set of the values
`f(γ)` of the functions `f` that are definable with parameters in `X`. -/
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
  have hκX : κ ∈ X := by
    rw [show κ = sUnion U from ext fun z => by
      rw [mem_sUnion]
      exact ⟨fun hz => ⟨κ, hU.compl.univ_mem, hz⟩, fun ⟨A, hA, hz⟩ => hU.compl.subset A hA z hz⟩]
    exact hX.sUnion_mem hΛ hB hUX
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

end IsSeed

end HullZFC

end Larson2012
