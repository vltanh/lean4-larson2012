module

public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.SetTheory.SeqClosure

/-!
# Sets that are closed under countable sequences

A set `Z` is countably closed (`SeqClosed`) if every function from `ω` to `Z` is an element of `Z`.
Let `X` be countably closed, and let `ν` be a cardinal with `ν^ω = ν`. Every subset of `X` of size
at most `ν` is contained in a countably closed subset of `X` of size at most `ν` that is closed
under a given function on finite sequences (`exists_seqClosed`). It is the union of a chain of
length `ω₁`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A D F X Z ν ξ η : V}

/-- The set `Z` contains every sequence of type `ω` of its elements. -/
def SeqClosed (Z : V) : Prop := ∀ f, IsFunc f omega Z → f ∈ Z

@[defn] protected theorem DP.seqClosed {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => SeqClosed (f c) := by unfold SetModel.SeqClosed; prove_def

/-- The number of the sequences of type `ω` of elements of a set. -/
theorem funcs_omega_leC (h : Z ≼ᶜ ν) (hν : funcs omega ν ≼ᶜ ν) : funcs omega Z ≼ᶜ ν := by
  obtain ⟨j, hj, hinj⟩ := h
  refine (leC_of (F := fun f => lam omega fun i => app j (app f i)) (fun f hf => ?_)
    fun f g hf hg hfg => ?_).trans hν
  · refine mem_funcs.2 ((isFn_lam _).isFunc fun i hi => ?_)
    rw [app_lam hi]; exact hj.app_mem ((mem_funcs.1 hf).app_mem hi)
  · refine (mem_funcs.1 hf).isFn.ext (mem_funcs.1 hg).isFn fun i hi => ?_
    have h1 : app (lam omega fun i => app j (app f i)) i =
        app (lam omega fun i => app j (app g i)) i := congrArg (fun z => app z i) hfg
    rw [app_lam hi, app_lam hi] at h1
    exact hinj _ _ ((mem_funcs.1 hf).app_mem hi) ((mem_funcs.1 hg).app_mem hi) h1

/-- The set `D` with the values of `F` on the finite sequences and the sequences of type `ω` of
elements of `D`. -/
noncomputable def seqStep (F D : V) : V := D ∪ (repl (FinSeq D) (app F) ∪ funcs omega D)

@[defn] protected theorem DT.seqStep {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => seqStep (f c) (g c) := by unfold SetModel.seqStep; prove_def

theorem subset_seqStep : D ⊆ seqStep F D := fun _ hz => mem_union.2 (.inl hz)

/-- The stages of the closure of `A`. -/
noncomputable def seqStage (F A ξ : V) : V :=
  recV (fun ξ g => A ∪ bigU ξ fun η => seqStep F (app g η)) ξ

@[defn] protected theorem DT.seqStage {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => seqStage (f c) (g c) (h c) := by
  unfold SetModel.seqStage; prove_def

theorem seqStage_eq (F A ξ : V) :
    seqStage F A ξ = A ∪ bigU ξ fun η => seqStep F (seqStage F A η) := by
  rw [seqStage, recV_eq]
  exact congrArg _ (bigU_congr fun β hβ => by rw [app_lam hβ]; rfl)

theorem step_subset_stage (h : η ∈ ξ) :
    seqStep F (seqStage F A η) ⊆ seqStage F A ξ := fun z hz => by
  rw [seqStage_eq F A ξ]
  exact mem_union.2 (.inr ((mem_bigU (by prove_def)).2 ⟨η, h, hz⟩))

theorem seqStage_subset (hF : IsFunc F (FinSeq X) X) (hX : SeqClosed X) (hAX : A ⊆ X) :
    ∀ ξ, seqStage F A ξ ⊆ X := fun ξ => by
  refine mem_induction (P := fun ξ => seqStage F A ξ ⊆ X) (by prove_def) (fun ξ ih z hz => ?_) ξ
  rw [seqStage_eq] at hz
  rcases mem_union.1 hz with hz | hz
  · exact hAX z hz
  obtain ⟨η, hη, hz⟩ := (mem_bigU (by prove_def)).1 hz
  rcases mem_union.1 hz with hz | hz
  · exact ih η hη z hz
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨s, hs, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact hF.app_mem (FinSeq_subset (ih η hη) s hs)
  · exact hX z ((mem_funcs.1 hz).isFn.isFunc fun i hi => ih η hη _ ((mem_funcs.1 hz).app_mem hi))

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {A D F X ν : V}

theorem seqStep_leC (hν : IsOrd ν) (hω : omega ⊆ ν) (h2 : funcs omega ν ≼ᶜ ν) (hD : D ≼ᶜ ν) :
    seqStep F D ≼ᶜ ν := by
  have h1 := FinSeq_leC_of_leC_ord hD hν hω
  have h3 : repl (FinSeq D) (app F) ≼ᶜ ν := (repl_leC_of_leC_ord hν h1 (by prove_def)).trans h1
  rw [seqStep]
  exact union_leC_ord hν hω hD (union_leC_ord hν hω h3 (funcs_omega_leC hD h2))

theorem seqStage_leC (hν : IsOrd ν) (hω : omega ⊆ ν) (h2 : funcs omega ν ≼ᶜ ν) (hA : A ≼ᶜ ν)
    {κ : V} (hκ : IsOrd κ) (h1 : κ ⊆ ν) : ∀ ξ : V, ξ ∈ κ → seqStage F A ξ ≼ᶜ ν := fun ξ => by
  refine mem_induction (P := fun ξ => ξ ∈ κ → seqStage F A ξ ≼ᶜ ν) (by prove_def)
    (fun ξ ih hξ => ?_) ξ
  rw [seqStage_eq]
  exact union_leC_ord hν hω hA (bigU_leC_ord hν hω (leC_of_subset
    (Subset.trans (hκ.1 _ hξ) h1)) (by prove_def) fun η hη =>
      seqStep_leC hν hω h2 (ih η hη (hκ.1 _ hξ η hη)))

/-- **Countably closed sets of size `ν`.** -/
theorem exists_seqClosed (hF : IsFunc F (FinSeq X) X) (hX : SeqClosed X) (hAX : A ⊆ X)
    (hν : IsOrd ν) (h1 : csucc omega ⊆ ν) (h2 : funcs omega ν ≼ᶜ ν) (hA : A ≼ᶜ ν) :
    ∃ Z, A ⊆ Z ∧ Z ⊆ X ∧ ClosedSeq F Z ∧ SeqClosed Z ∧ Z ≼ᶜ ν := by
  obtain ⟨κ, hκ⟩ : ∃ κ : V, κ = csucc omega := ⟨_, rfl⟩
  have hreg : IsReg κ := hκ ▸ isReg_csucc (.refl _)
  have hω : omega ∈ κ := hκ ▸ omega_mem_csucc (Subset.refl _)
  rw [← hκ] at h1
  have hων : omega ⊆ ν := Subset.trans (hreg.1.1.1 _ hω) h1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = bigU κ fun ξ => seqStage F A ξ := ⟨_, rfl⟩
  have hZ' : ∀ {z}, z ∈ Z ↔ ∃ ξ, ξ ∈ κ ∧ z ∈ seqStage F A ξ := by
    rw [hZ]; exact mem_bigU (by prove_def)
  -- a countable sequence of elements of `Z` belongs to one stage
  have hst : ∀ δ g, δ ∈ κ → IsFunc g δ Z → ∃ ξ, ξ ∈ κ ∧ IsFunc g δ (seqStage F A ξ) :=
    fun δ g hδ hg => by
      obtain ⟨f, hf, h3⟩ := exists_fn (R := fun i ξ => ξ ∈ κ ∧ app g i ∈ seqStage F A ξ) δ
        fun i hi => hZ'.1 (hg.app_mem hi)
      obtain ⟨β, hβ, h4⟩ := hreg.2 δ hδ f (hf.isFunc fun i hi => (h3 i hi).1)
      exact ⟨β, hβ, hg.isFn.isFunc fun i hi =>
        step_subset_stage (h4 i hi) _ (subset_seqStep _ (h3 i hi).2)⟩
  have hstep : ∀ ξ, ξ ∈ κ → seqStep F (seqStage F A ξ) ⊆ Z := fun ξ hξ z hz =>
    hZ'.2 ⟨succ ξ, hreg.1.2.2 _ hξ, step_subset_stage (mem_succ.2 (.inr rfl)) z hz⟩
  refine ⟨Z, fun z hz => hZ'.2 ⟨omega, hω, ?_⟩, fun z hz => ?_, fun s hs => ?_, fun f hf => ?_, ?_⟩
  · rw [seqStage_eq]; exact mem_union.2 (.inl hz)
  · obtain ⟨ξ, -, h3⟩ := hZ'.1 hz; exact seqStage_subset hF hX hAX ξ z h3
  · obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    obtain ⟨ξ, hξ, h3⟩ := hst k s (hreg.1.1.trans hk hω) hs
    exact hstep ξ hξ _ (mem_union.2 (.inr (mem_union.2 (.inl ((mem_repl (by prove_def)).2
      ⟨s, mem_FinSeq.2 ⟨k, hk, h3⟩, rfl⟩)))))
  · obtain ⟨ξ, hξ, h3⟩ := hst omega f hω hf
    exact hstep ξ hξ _ (mem_union.2 (.inr (mem_union.2 (.inr (mem_funcs.2 h3)))))
  · rw [hZ]
    exact bigU_leC_ord hν hων (leC_of_subset h1) (by prove_def)
      (seqStage_leC hν hων h2 hA hreg.1.1 h1)

/-- The cardinal `ν = 2^m` satisfies `ν^ω = ν`, for infinite `m`. -/
theorem funcs_omega_power_leC {m : V} (h : omega ≼ᶜ m) :
    funcs omega (power m) ≼ᶜ power m := by
  refine LeC.trans (y := power (prod omega m)) (leC_of (F := fun f => sep (prod omega m) fun w =>
    psnd w ∈ app f (pfst w)) (fun f _ => mem_power.2 fun w hw => ((mem_sep (by prove_def)).1 hw).1)
    fun f g hf hg hfg => ?_) (power_leC ((prod_leC h (.refl m)).trans (square_leC h)))
  have hf := mem_funcs.1 hf
  have hg := mem_funcs.1 hg
  have key : ∀ {f : V}, IsFunc f omega (power m) → ∀ i x, i ∈ (omega : V) →
      (opair i x ∈ sep (prod omega m) (fun w => psnd w ∈ app f (pfst w)) ↔ x ∈ app f i) :=
    fun {f} hf i x hi => by
      rw [mem_sep (by prove_def), pfst_opair, psnd_opair, opair_mem_prod]
      exact and_iff_right_of_imp fun hx => ⟨hi, mem_power.1 (hf.app_mem hi) x hx⟩
  refine hf.isFn.ext hg.isFn fun i hi => ext fun x => ?_
  rw [← key hf i x hi, ← key hg i x hi]
  exact iff_of_eq (congrArg (opair i x ∈ ·) hfg)

/-- The level `V_μ` is countably closed for regular uncountable `μ`. -/
theorem seqClosed_Vs {μ : V} (hμ : IsReg μ) (hω : omega ∈ μ) : SeqClosed (Vs μ) := fun f hf => by
  have hl := hμ.1
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun i α => α = rk (app f i)) omega
    (fun i _ => ⟨_, rfl⟩) fun _ _ _ _ h h' => h.trans h'.symm
  obtain ⟨β, hβ, h2⟩ := hμ.2 _ hω g (hg.isFunc fun i hi => by
    rw [h1 i hi]; exact (mem_Vs hl.1).1 (hf.app_mem hi))
  have hβO := hl.1.mem hβ
  refine isTrans_mem_Vs hl (y := prod omega (Vs β)) (fun w hw => ?_)
    (prod_mem_Vs hl (ord_mem_Vs hl hω) (Vs_mem_Vs hl hβ))
  obtain ⟨i, hi, rfl⟩ := hf.isFn.mem_iff.1 hw
  exact opair_mem_prod.2 ⟨hi, (mem_Vs hβO).2 (h1 i hi ▸ h2 i hi)⟩

end SetModel
