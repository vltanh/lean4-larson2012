module

public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.External.ForemanMagidor.MutualStationarity
public import Larson2012.Basic.SetTheory.Levels
public import Larson2012.StationaryTower.StationarySets
public import Larson2012.Basic.StationaryTower.Defs
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Conditions given by the suprema of coded sets of ordinals

For an infinite ordinal `η < α` the cardinal `|V_η|⁺` can be greater than `α`, but its elements have
codes `I_η(ξ) ∈ V_{η+1}`. So a set `Z ⊆ V_α` has a supremum below `|V_η|⁺`: the supremum of the
ordinals `ξ < |V_η|⁺` with `I_η(ξ) ∈ Z`.

* `supSet`: the conditions of `ℙ_{<α}` such that for some `η` these suprema are in a given
  stationary set `S (|V_η|⁺)` of ordinals of cofinality `ω`.
* `predense_supSet`: this set of conditions is predense.
* `exists_closedSeq_forall_idxIn`: for stationary sets `T (|V_η|⁺)` of ordinals of cofinality `ω`
  there are, by the theorem of Foreman and Magidor, countable closed sets with these suprema in
  `T (|V_η|⁺)` for all their infinite elements `η < α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {f α I S : V}

/-- The ordinals `ξ < |V_η|⁺` with `I_η(ξ) ∈ Z`, for a family `I` of functions `I_η`. -/
noncomputable def idxIn (I η Z : V) : V :=
  sep (csucc (Vs η)) fun ξ => app (app I η) ξ ∈ Z

@[defn] protected theorem DT.idxIn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => idxIn (f c) (g c) (h c) := by unfold Larson2012.idxIn; prove_def

theorem mem_idxIn {I η Z ξ : V} :
    ξ ∈ idxIn I η Z ↔ ξ ∈ csucc (Vs η) ∧ app (app I η) ξ ∈ Z := by rw [idxIn, mem_sep]

/-- For infinite `η < α`, the function `I_η` is an injection of `|V_η|⁺` into `V_{η+1}`. -/
def IsIdx (I α : V) : Prop :=
  ∀ η, η ∈ α → omega ⊆ η → IsFunc (app I η) (csucc (Vs η)) (Vs (succ η)) ∧
    ∀ ξ ζ, ξ ∈ csucc (Vs η) → ζ ∈ csucc (Vs η) → app (app I η) ξ = app (app I η) ζ → ξ = ζ

theorem exists_isIdx (hα : IsOrd α) : ∃ I, IsIdx I α := by
  obtain ⟨I, -, hI⟩ := exists_fn (R := fun η i => IsFunc i (csucc (Vs η)) (Vs (succ η)) ∧
    ∀ ξ ζ, ξ ∈ csucc (Vs η) → ζ ∈ csucc (Vs η) → app i ξ = app i ζ → ξ = ζ) α fun η hη => by
      rw [Vs_succ (hα.mem hη)]
      exact csucc_leC_iff.2 (not_power_leC (Vs η))
  exact ⟨I, fun η hη _ => hI η hη⟩

/-- An elementary submodel `A` of `V_θ` that contains `I` and `η` contains `ξ < |V_η|⁺` if and only
if it contains `I_η(ξ)`. -/
theorem IsElemSub.idxIn_eq {θ A η U : V} (hθ : IsLim θ) (hA : IsElemSub A (Vs θ)) (hI : IsIdx I α)
    (hIA : I ∈ A) (hηA : η ∈ A) (hη : η ∈ α) (hω : omega ⊆ η) (hU : Vs (succ η) ⊆ U) :
    csucc (Vs η) ∈ A ∧ idxIn I η (A ∩ U) = A ∩ csucc (Vs η) := by
  obtain ⟨h1, h2⟩ := hI η hη hω
  have h3 : app I η ∈ A := hA.app_mem_of_defF hθ (F := fun z => app I z) (by prove_in) hηA
  have h4 : dom (app I η) ∈ A := hA.app_mem_of_defF hθ (F := fun z => dom z) (by prove_in) h3
  refine ⟨by rwa [h1.dom_eq] at h4, ext fun ξ => ?_⟩
  rw [mem_idxIn, mem_inter, mem_inter]
  constructor
  · rintro ⟨hξ, hv, -⟩
    obtain ⟨ζ, hζ, h5, h6⟩ := hA.exists_mem (P := fun ζ => ζ ∈ dom (app I η) ∧
      app (app I η) ζ = app (app I η) ξ) (by prove_in)
      ⟨ξ, hA.1 _ h4 |> fun h => isTrans_Vs hθ.1 _ h ξ (by rwa [h1.dom_eq]),
        by rwa [h1.dom_eq], rfl⟩
    rw [h1.dom_eq] at h5
    exact ⟨h2 ζ ξ h5 hξ h6 ▸ hζ, hξ⟩
  · rintro ⟨hξA, hξ⟩
    exact ⟨hξ, hA.app_mem_of_defF hθ (F := fun z => app (app I η) z) (by prove_in) hξA,
      hU _ (h1.app_mem hξ)⟩

/-- The restriction of a function to the finite sequences of elements of a closed set has the same
closed subsets. -/
theorem exists_closedSeq_restrict {Y N : V} (hf : IsFunc f (FinSeq Y) Y) (hNY : N ⊆ Y)
    (hN : ClosedSeq f N) :
    ∃ g, IsFunc g (FinSeq N) N ∧ ∀ A, A ⊆ N → ClosedSeq g A → ClosedSeq f A := by
  have h1 : FinSeq N ⊆ FinSeq Y := FinSeq_subset hNY
  have h2 : ∀ {s}, s ∈ FinSeq N → app (rst f (FinSeq N)) s = app f s := fun hs => hf.app_rst h1 hs
  exact ⟨rst f (FinSeq N), (hf.rst h1).isFn.isFunc fun s hs => by rw [h2 hs]; exact hN s hs,
    fun A hA h s hs => by rw [← h2 (FinSeq_subset hA s hs)]; exact h s hs⟩

/-- Let `S ⊆ |V_η|⁺` be a stationary set of ordinals of cofinality `ω`, and let `e` be stationary
with `⋃ e ⊆ V_η`. Each function `f` has a closed set `Z ⊆ V_{η+1}` with `Z ∩ ⋃ e ∈ e` such that the
ordinals `ξ < |V_η|⁺` with `I_η(ξ) ∈ Z` have their supremum in `S`. -/
theorem exists_closedSeq_idxIn (hα : IsLim α) (hI : IsIdx I α) {e η : V} (hη : η ∈ α)
    (hω : omega ⊆ η) (he : Stat e) (heη : sUnion e ⊆ Vs η) (hS : StatO (csucc (Vs η)) S)
    (hSω : ∀ δ, δ ∈ S → cof δ = omega) (hf : IsFunc f (FinSeq (Vs (succ η))) (Vs (succ η))) :
    ∃ Z, Z ⊆ Vs (succ η) ∧ ClosedSeq f Z ∧ Z ∩ sUnion e ∈ e ∧ η ∈ Z ∧
      sUnion (idxIn I η Z) ∈ S := by
  have hηO := hα.1.mem hη
  have hωV : omega ≼ᶜ Vs η := leC_of_subset (Subset.trans hω (ord_subset_Vs hηO))
  have hr := isReg_csucc hωV
  have hωr : omega ∈ csucc (Vs η) := mem_csucc.2 ⟨isOrd_omega, hωV⟩
  -- an injection of `V_η` into an ordinal `μ < |V_η|⁺`
  obtain ⟨μ, hμ, j, hj, hjinj⟩ : ∃ μ, μ ∈ csucc (Vs η) ∧ Vs η ≼ᶜ μ :=
    ⟨card (Vs η), mem_csucc.2 ⟨(isCard_card _).1, card_leC _⟩, leC_card _⟩
  obtain ⟨θ, hθ, hωθ, hp⟩ := exists_isLim_omega_mem_Vs
    (opair f (opair I (opair j (opair η (csucc (Vs η))))))
  obtain ⟨hfθ, h1⟩ := mem_Vs_of_opair hθ hp
  obtain ⟨hIθ, h2⟩ := mem_Vs_of_opair hθ h1
  obtain ⟨hjθ, h3⟩ := mem_Vs_of_opair hθ h2
  obtain ⟨-, hrθ⟩ := mem_Vs_of_opair hθ h3
  have hrO := hr.1.1
  have hrsub := isTrans_Vs hθ.1 _ hrθ
  -- closed subsets of `V_θ` are elementary submodels that contain the parameters
  obtain ⟨F₀, hF₀, h3⟩ := remark1_2_mem (M := Vs θ) (nonempty_iff.2 ⟨_, hp⟩)
  obtain ⟨F₁, hF₁, h4⟩ := exists_closedSeq_mem hp
  obtain ⟨F, hF, h5⟩ := exists_closedSeq_and hF₀ hF₁
  have hpar : ∀ {A}, A ⊆ Vs θ → ClosedSeq F A → IsElemSub A (Vs θ) ∧ f ∈ A ∧ I ∈ A ∧
      j ∈ A ∧ η ∈ A :=
    fun {A} hA h => by
      obtain ⟨h6, h7⟩ := h5 A hA h
      have h8 := h3 A hA h6
      have h9 := h4 A h7
      have h10 : f ∈ A := by
        simpa using h8.app_mem_of_defF hθ (F := fun z => pfst z) (by prove_in) h9
      have h11 : I ∈ A := by
        simpa using h8.app_mem_of_defF hθ (F := fun z => pfst (psnd z)) (by prove_in) h9
      have h12 : j ∈ A := by
        simpa using h8.app_mem_of_defF hθ (F := fun z => pfst (psnd (psnd z))) (by prove_in) h9
      have h13 : η ∈ A := by
        simpa using h8.app_mem_of_defF hθ (F := fun z => pfst (psnd (psnd (psnd z))))
          (by prove_in) h9
      exact ⟨h8, h10, h11, h12, h13⟩
  -- a closed set `N` with `V_η ⊆ N` and `N ∩ |V_η|⁺ = δ ∈ S`
  obtain ⟨e₁, he₁, h6⟩ := exists_closedSeq_lift (nonempty_iff.2 ⟨_, hμ⟩) hrsub hF
  obtain ⟨e₂, he₂, h7⟩ := exists_closedSeq_mem hμ
  obtain ⟨e₃, he₃, h8⟩ := exists_closedSeq_and he₁ he₂
  obtain ⟨δ, hδS, hδ, hδe⟩ := exists_closedSeq_statO hr hωr hS he₃
  have hδO := hrO.mem hδ
  obtain ⟨h9, h10⟩ := h8 δ (hrO.1 _ hδ) hδe
  obtain ⟨N, hNθ, hNF, hδN, hNr, -⟩ := h6 δ (hrO.1 _ hδ) h9
  obtain ⟨hNe, -, -, hjN, hηN'⟩ := hpar hNθ hNF
  have hηN : Vs η ⊆ N := fun z hz => by
    have h11 : app j z ∈ N := hδN _ (hδO.trans (hj.app_mem hz) (h7 δ h10))
    obtain ⟨z', hz', h12, h13⟩ := hNe.exists_mem (P := fun z' => z' ∈ dom j ∧ app j z' = app j z)
      (by prove_in) ⟨z, mem_Vs_of_opair_mem hθ hjθ (hj.opair_app_mem hz) |>.1,
        by rwa [hj.dom_eq], rfl⟩
    rw [hj.dom_eq] at h12
    exact hjinj z' z h12 hz h13 ▸ hz'
  -- a closed set `A ⊆ N` with `A ∩ ⋃ e ∈ e` that is cofinal in `δ`
  have hδc := hSω δ hδS
  obtain ⟨c, hc, hcδ⟩ := exists_cofinal hδO
  rw [hδc] at hc hcδ
  have hδl := isLim_of_omega_subset_cof hδO (hδc ▸ Subset.refl _)
  obtain ⟨g₁, hg₁, h11⟩ := exists_closedSeq_restrict hF hNθ hNF
  obtain ⟨g₂, hg₂, h12⟩ := exists_closedSeq_app (X := N) (W := omega) (f := c)
    (nonempty_iff.2 ⟨_, hηN'⟩) (hc.isFn.isFunc fun k hk => hδN _ (hc.app_mem hk))
  obtain ⟨g, hg, h13⟩ := exists_closedSeq_and hg₁ hg₂
  obtain ⟨-, -, h16⟩ := isStatIn_iff.1 (lemma1_3_2 (Subset.trans heη hηN) he)
  obtain ⟨A, hA, -, hAg⟩ := h16 g hg
  obtain ⟨hAN, hAe⟩ := (mem_sep).1 hA
  have hAN := mem_power.1 hAN
  obtain ⟨h17, h18⟩ := h13 A hAN hAg
  obtain ⟨hAE, hfA, hIA, -, hηA⟩ := hpar (Subset.trans hAN hNθ) (h11 A hAN h17)
  have hωA : omega ⊆ A := Subset.trans (fun k hk => ord_mem_Vs isLim_omega hk)
    (hAE.Vs_omega_subset hθ hωθ)
  have hUU : Vs η ⊆ Vs (succ η) := Vs_subset_succ hηO
  refine ⟨A ∩ Vs (succ η), fun z hz => (mem_inter.1 hz).2, fun s hs => ?_, ?_,
    mem_inter.2 ⟨hηA, ord_subset_Vs hηO.succ _ (mem_succ.2 (.inr rfl))⟩, ?_⟩
  · have h21 := hAE.finSeq_mem hθ hωθ (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    exact mem_inter.2 ⟨hAE.app_mem_of_defF hθ (F := fun z => app f z) (by prove_in) h21,
      hf.app_mem (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩
  · rwa [show A ∩ Vs (succ η) ∩ sUnion e = A ∩ sUnion e from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hUU z (heη z hz.2)⟩, hz.2⟩⟩]
  · rw [(hAE.idxIn_eq hθ hI hIA hηA hη hω (Subset.refl _)).2]
    rwa [show sUnion (A ∩ csucc (Vs η)) = δ from ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨x, hx, hz⟩
        refine hδO.trans hz ?_
        rw [← hNr]
        exact mem_inter.2 ⟨hAN x (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      · intro hz
        obtain ⟨k, hk, h21⟩ := hcδ _ (hδl.2.2 z hz)
        exact ⟨_, mem_inter.2 ⟨h12 A hAN h18 k (hωA k hk) hk,
          hrO.trans (hc.app_mem hk) hδ⟩, h21 z (mem_succ.2 (.inr rfl))⟩]

/-- **Countable sets with prescribed suprema.** Let `T k`, for the cardinals `k = |V_η|⁺` with
`ω ≤ η < α`, be stationary subsets of `k` whose elements have cofinality `ω`. Each function `f` on
the finite sequences of elements of a set `U ⊇ V_α` has a countable closed set `X` such that, for
all infinite `η ∈ X ∩ α`, the ordinals `ξ < |V_η|⁺` with `I_η(ξ) ∈ X` have their supremum in
`T (|V_η|⁺)`. -/
theorem exists_closedSeq_forall_idxIn (hα : IsLim α) (hI : IsIdx I α) {U T : V} (hU : Vs α ⊆ U)
    (hT : ∀ η, η ∈ α → omega ⊆ η → StatO (csucc (Vs η)) (app T (csucc (Vs η))) ∧
      ∀ δ, δ ∈ app T (csucc (Vs η)) → δ ∈ csucc (Vs η) ∧ cof δ = omega)
    (hf : IsFunc f (FinSeq U) U) : ∃ X, X ⊆ U ∧ ClosedSeq f X ∧ X ≼ᶜ omega ∧
      ∀ η, η ∈ α → omega ⊆ η → η ∈ X → sUnion (idxIn I η X) ∈ app T (csucc (Vs η)) := by
  obtain ⟨K, hK⟩ : ∃ K : V, ∀ k, k ∈ K ↔ ∃ η, (η ∈ α ∧ omega ⊆ η) ∧ k = csucc (Vs η) :=
    ⟨repl (sep α fun η => omega ⊆ η) fun η => csucc (Vs η), fun k => by
      rw [mem_repl (by prove_def)]
      exact exists_congr fun η => and_congr_left fun _ => mem_sep⟩
  obtain ⟨θ, hθ, hωθ, hp⟩ := exists_isLim_omega_mem_Vs (opair f (opair I (opair U K)))
  obtain ⟨hfθ, h1⟩ := mem_Vs_of_opair hθ hp
  obtain ⟨hIθ, h2⟩ := mem_Vs_of_opair hθ h1
  obtain ⟨hUθ, hKθ⟩ := mem_Vs_of_opair hθ h2
  have hθT := isTrans_Vs hθ.1
  have hUsub := hθT _ hUθ
  obtain ⟨F₀, hF₀, h3⟩ := remark1_2_mem (M := Vs θ) (nonempty_iff.2 ⟨_, hp⟩)
  obtain ⟨F₁, hF₁, h4⟩ := exists_closedSeq_mem hp
  obtain ⟨F, hF, h5⟩ := exists_closedSeq_and hF₀ hF₁
  obtain ⟨A, hAθ, hAF, hAω, hAK⟩ := exists_closedSeq_mutuallyStat hF (hθT _ hKθ) (S := T)
    (fun k hk => by
      obtain ⟨η, ⟨hη, hω⟩, rfl⟩ := (hK k).1 hk
      have h6 : omega ≼ᶜ Vs η := leC_of_subset (Subset.trans hω (ord_subset_Vs (hα.1.mem hη)))
      exact ⟨isReg_csucc h6, mem_csucc.2 ⟨isOrd_omega, h6⟩, hθT _ (hθT _ hKθ _ hk)⟩)
    fun k hk => by
      obtain ⟨η, ⟨hη, hω⟩, rfl⟩ := (hK k).1 hk
      exact hT η hη hω
  obtain ⟨h6, h7⟩ := h5 A hAθ hAF
  have hAE := h3 A hAθ h6
  have hpA := h4 A h7
  have hfA : f ∈ A := by
    simpa using hAE.app_mem_of_defF hθ (F := fun z => pfst z) (by prove_in) hpA
  have hIA : I ∈ A := by
    simpa using hAE.app_mem_of_defF hθ (F := fun z => pfst (psnd z)) (by prove_in) hpA
  refine ⟨A ∩ U, fun z hz => (mem_inter.1 hz).2, fun s hs => ?_,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hAω, fun η hη hω hηA => ?_⟩
  · have h8 := hAE.finSeq_mem hθ hωθ (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    exact mem_inter.2 ⟨hAE.app_mem_of_defF hθ (F := fun z => app f z) (by prove_in) h8,
      hf.app_mem (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩
  · obtain ⟨h8, h9⟩ := hAE.idxIn_eq hθ hI hIA (mem_inter.1 hηA).1 hη hω (Subset.trans
      (isTrans_Vs hα.1 _ (Vs_mem_Vs hα (hα.2.2 η hη))) hU)
    rw [h9]
    exact hAK _ ((hK _).2 ⟨η, ⟨hη, hω⟩, rfl⟩) h8

/-- The conditions `d` for which there is an infinite `η < α` with `V_{η+1} ⊆ ⋃ d` such that for all
`Z ∈ d` the ordinals `ξ < |V_η|⁺` with `I_η(ξ) ∈ Z` have their supremum in `S (|V_η|⁺)`, and
`η ∈ Z`. -/
noncomputable def supSet (I S α : V) : V :=
  sep (tow none α) fun d => ∃ η, η ∈ α ∧ omega ⊆ η ∧ Vs (succ η) ⊆ sUnion d ∧
    ∀ Z, Z ∈ d → η ∈ Z ∧ sUnion (idxIn I η Z) ∈ app S (csucc (Vs η))

theorem mem_supSet {d : V} : d ∈ supSet I S α ↔ d ∈ tow none α ∧ ∃ η, η ∈ α ∧ omega ⊆ η ∧
    Vs (succ η) ⊆ sUnion d ∧
      ∀ Z, Z ∈ d → η ∈ Z ∧ sUnion (idxIn I η Z) ∈ app S (csucc (Vs η)) := by
  rw [supSet, mem_sep]

theorem predense_supSet (h : Suits none α) (hI : IsIdx I α)
    (hS : ∀ η, η ∈ α → omega ⊆ η → StatO (csucc (Vs η)) (app S (csucc (Vs η))) ∧
      ∀ δ, δ ∈ app S (csucc (Vs η)) → cof δ = omega) :
    Predense (tow none α) (supSet I S α) := by
  refine ⟨fun d hd => (mem_supSet.1 hd).1, fun e he => ?_⟩
  obtain ⟨heα, he⟩ := mem_tow_none.1 he
  obtain ⟨β, hβ, hU⟩ := mem_Vs'.1 (sUnion_mem_Vs h.lim heα)
  have hβO := h.lim.1.mem hβ
  -- an infinite ordinal above `β`
  obtain ⟨η, hη, hω, hβη⟩ : ∃ η, η ∈ α ∧ omega ⊆ η ∧ β ⊆ η := by
    rcases hβO.mem_or_subset isOrd_omega with h1 | h1
    · exact ⟨omega, h.omega_mem, Subset.refl _, isOrd_omega.1 _ h1⟩
    · exact ⟨β, hβ, h1, Subset.refl _⟩
  have hηO := h.lim.1.mem hη
  have heη := Subset.trans hU (Vs_mono hβO hηO hβη)
  have hUU : Vs η ⊆ Vs (succ η) := Vs_subset_succ hηO
  obtain ⟨hS1, hS2⟩ := hS η hη hω
  obtain ⟨d, hd⟩ : ∃ d, ∀ Z, Z ∈ d ↔ Z ⊆ Vs (succ η) ∧ Z ∩ sUnion e ∈ e ∧ η ∈ Z ∧
      sUnion (idxIn I η Z) ∈ app S (csucc (Vs η)) :=
    ⟨sep (power (Vs (succ η))) fun Z => Z ∩ sUnion e ∈ e ∧ η ∈ Z ∧
      sUnion (idxIn I η Z) ∈ app S (csucc (Vs η)), fun Z => by rw [mem_sep, mem_power]⟩
  have hdU : d ⊆ power (Vs (succ η)) := fun Z hZ => mem_power.2 ((hd Z).1 hZ).1
  obtain ⟨h1, h2⟩ := IsStatIn.stat (X := Vs (succ η)) (a := d) (isStatIn_iff.2 ⟨nonempty_iff.2
    ⟨η, ord_subset_Vs hηO.succ _ (mem_succ.2 (.inr rfl))⟩, hdU, fun f hf => by
      obtain ⟨Z, h3, h4, h5⟩ := exists_closedSeq_idxIn h.lim hI hη hω he heη hS1 hS2 hf
      exact ⟨Z, (hd Z).2 ⟨h3, h5⟩, mem_power.2 h3, h4⟩⟩)
  have h3 : d ∈ tow none α := mem_tow_none.2 ⟨isTrans_mem_Vs h.lim hdU
    (power_mem_Vs h.lim (Vs_mem_Vs h.lim (h.lim.2.2 η hη))), h1⟩
  exact ⟨d, mem_supSet.2 ⟨h3, η, hη, hω, by rw [h2]; exact Subset.refl _,
    fun Z hZ => ((hd Z).1 hZ).2.2⟩, d, h3, ⟨by rw [h2]; exact Subset.trans heη hUU,
      fun Z hZ => ((hd Z).1 hZ).2.1⟩, definition1_5_order.1 _⟩

end Larson2012
