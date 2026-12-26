module

public import SetModel.SetTheory.Club
public import Larson2012.Basic.SetTheory.CardinalArithmetic

/-!
# Stationary sets of ordinals of a given cofinality

Let `μ < l` be regular cardinals, `l` uncountable and such that sets of size less than `l` are
closed under products.

* `statO_cof_eq`: the ordinals below `l` of cofinality `μ` form a stationary set.
* `exists_statO_split`: this set is the union of two disjoint stationary sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- An ordinal above `x` and the values of `f` at the ordinals up to `x`. -/
noncomputable def closStep (f x : V) : V := x ∪ bigU (succ x) fun y => succ (app f y)

@[defn] protected theorem DT.closStep {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => closStep (f c) (g c) := by unfold SetModel.closStep; prove_def

/-- The increasing sequence of ordinals in which `closStep f` of each entry is below the next one. -/
noncomputable def closSeq (f ξ : V) : V :=
  recV (fun ξ g => bigU ξ fun η => succ (closStep f (app g η))) ξ

@[defn] protected theorem DT.closSeq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => closSeq (f c) (g c) := by unfold SetModel.closSeq; prove_def

theorem closSeq_eq (f ξ : V) : closSeq f ξ = bigU ξ fun η => succ (closStep f (closSeq f η)) := by
  rw [closSeq, recV_eq]
  exact bigU_congr fun η hη => by rw [app_lam hη]; rfl

theorem mem_closSeq {f ξ z : V} :
    z ∈ closSeq f ξ ↔ ∃ η, η ∈ ξ ∧ z ∈ succ (closStep f (closSeq f η)) := by
  rw [closSeq_eq, mem_bigU (by prove_def)]

theorem subset_closStep (f x : V) : x ⊆ closStep f x := fun _ hz => mem_union.2 (.inl hz)

theorem app_mem_closStep {f x y : V} (h : y ∈ succ x) : app f y ∈ closStep f x :=
  mem_union.2 (.inr ((mem_bigU (by prove_def)).2 ⟨y, h, by simp⟩))

theorem closStep_mem_closSeq {f ξ η : V} (h : η ∈ ξ) : closStep f (closSeq f η) ∈ closSeq f ξ :=
  mem_closSeq.2 ⟨η, h, by simp⟩

end ZF

section ZFC

variable [IsZFC V] {l μ : V}

theorem closStep_mem (hl : SmallCard l) {f x : V} (hf : IsFunc f l l) (hx : x ∈ l) :
    closStep f x ∈ l :=
  hl.isOrd.union_mem hx (hl.sup_mem ⟨_, hl.succ_mem hx, .refl _⟩ (F := app f) (by prove_def)
    fun y hy => hf.app_mem (hl.isOrd.1 _ (hl.succ_mem hx) y hy))

theorem closSeq_mem (hl : SmallCard l) {f ξ : V} (hf : IsFunc f l l) (hξ : ξ ∈ l) :
    closSeq f ξ ∈ l := by
  refine IsOrd.induction (P := fun ξ => ξ ∈ l → closSeq f ξ ∈ l) (fun ξ _ ih hξ => ?_)
    (hl.isOrd.mem hξ) (by prove_def) hξ
  rw [closSeq_eq]
  exact hl.sup_mem ⟨ξ, hξ, .refl _⟩ (F := fun η => closStep f (closSeq f η)) (by prove_def)
    fun η hη => closStep_mem hl hf (ih η hη (hl.isOrd.trans hη hξ))

/-- **The ordinals of cofinality `μ` below `l` are stationary**, for regular cardinals `μ < l`. -/
theorem statO_cof_eq (hl : SmallCard l) (hμ : IsReg μ) (hμl : μ ∈ l) :
    StatO l (sep l fun β => cof β = μ) := fun f hf => by
  have hlo := hl.isOrd
  have hc : ∀ ξ, ξ ∈ l → closSeq f ξ ∈ l := fun ξ hξ => closSeq_mem hl hf hξ
  have hμ' : ∀ ξ, ξ ∈ μ → ξ ∈ l := fun ξ hξ => hlo.trans hξ hμl
  have hβ := hc μ hμl
  have hβo := hlo.mem hβ
  -- the sequence is strictly increasing
  have hlt : ∀ η ξ, η ∈ ξ → ξ ∈ l → closSeq f η ∈ closSeq f ξ := fun η ξ hη hξ =>
    (hlo.mem (hc η (hlo.trans hη hξ))).mem_of_subset_of_mem (hlo.mem (hc ξ hξ))
      (subset_closStep f _) (closStep_mem_closSeq hη)
  have hcof : ∀ y, y ∈ closSeq f μ → ∃ η, η ∈ μ ∧ y ∈ closSeq f η := fun y hy => by
    obtain ⟨η, hη, h1⟩ := mem_closSeq.1 hy
    have h2 := hc _ (hμ' _ (hμ.1.2.2 η hη))
    have h3 := closStep_mem hl hf (hc η (hμ' η hη))
    refine ⟨succ η, hμ.1.2.2 η hη, ?_⟩
    exact (hβo.mem hy).mem_of_subset_of_mem (hlo.mem h2)
      (((hβo.mem hy).mem_succ_iff (hlo.mem h3)).1 h1) (closStep_mem_closSeq (by simp))
  refine ⟨closSeq f μ, (mem_sep).2 ⟨hβ, Subset.antisymm ?_ ?_⟩, hβ, ?_, fun y hy => ?_⟩
  · refine cof_subset_of_cofinal (f := lam μ (closSeq f)) hμ.1.1
      ((isFn_lam _).isFunc fun η hη => by rw [app_lam hη]; exact hlt η μ hη hμl) fun y hy => ?_
    obtain ⟨η, hη, h1⟩ := hcof y hy
    exact ⟨η, hη, by rw [app_lam hη]; exact (hlo.mem (hc η (hμ' η hη))).1 y h1⟩
  · refine ((isOrd_cof _).mem_or_subset hμ.1.1).resolve_left fun h1 => ?_
    obtain ⟨g, hg, h2⟩ := exists_cofinal hβo
    let e : V → V := fun ξ => lst fun η => app g ξ ∈ closSeq f η
    have he : ∀ ξ, ξ ∈ cof (closSeq f μ) → e ξ ∈ μ ∧ app g ξ ∈ closSeq f (e ξ) := fun ξ hξ => by
      obtain ⟨η, hη, h3⟩ := hcof _ (hg.app_mem hξ)
      have h4 := lst_spec (hμ.1.1.mem hη) (P := fun η => app g ξ ∈ closSeq f η) h3
      exact ⟨h4.1.mem_of_subset_of_mem hμ.1.1 (lst_subset (hμ.1.1.mem hη)
        (P := fun η => app g ξ ∈ closSeq f η) h3) hη, h4.2.1⟩
    obtain ⟨ν, hν, h3⟩ := hμ.2 _ h1 (lam (cof (closSeq f μ)) e)
      ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact (he ξ hξ).1)
    obtain ⟨ξ, hξ, h4⟩ := h2 _ (hlt ν μ hν hμl)
    have h5 := h3 ξ hξ
    rw [app_lam hξ] at h5
    exact mem_irrefl _ (h4 _ ((hlo.mem (hc ν (hμ' ν hν))).trans (he ξ hξ).2
      (hlt _ ν h5 (hμ' ν hν))))
  · obtain ⟨η, hη⟩ := hμ.1.2.1
    exact ⟨_, hlt η μ hη hμl⟩
  · obtain ⟨η, hη, h1⟩ := hcof y hy
    exact hβo.trans (app_mem_closStep (mem_succ.2 (.inl h1))) (closStep_mem_closSeq hη)

/-- **Splitting the ordinals of cofinality `μ`** below `l` in two stationary sets, for regular
cardinals `μ < l`. Fix a cofinal map from `μ` to each such ordinal `β`. For some `ξ < μ` its value
at `ξ` is unbounded in `l` on each club, and by Fodor's lemma it has two values on stationary
sets. -/
theorem exists_statO_split (hl : SmallCard l) (hμ : IsReg μ) (hμl : μ ∈ l) :
    ∃ T, T ⊆ (sep l fun β => cof β = μ) ∧ StatO l T ∧
      StatO l (sep l fun β => cof β = μ ∧ β ∉ T) := by
  have hlo := hl.isOrd
  have hE := statO_cof_eq hl hμ hμl
  have hmE : ∀ β, β ∈ (sep l fun β => cof β = μ) ↔ β ∈ l ∧ cof β = μ := fun β => mem_sep
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun β f => IsFunc f μ β ∧
    ∀ γ, γ ∈ β → ∃ ξ, ξ ∈ μ ∧ γ ⊆ app f ξ) (sep l fun β => cof β = μ) (fun β hβ => by
      obtain ⟨h1, h2⟩ := (hmE β).1 hβ
      obtain ⟨f, hf⟩ := exists_cofinal (hlo.mem h1)
      rw [h2] at hf
      exact ⟨f, hf⟩) (by prove_def)
  -- a coordinate that is unbounded on each club
  obtain ⟨ξ, hξ, h1⟩ : ∃ ξ, ξ ∈ μ ∧ ∀ η, η ∈ l →
      StatO l (sep (sep l fun β => cof β = μ) fun β => η ⊆ app (app Φ β) ξ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, -, he⟩ := exists_fn (R := fun ξ p => ∃ η, ∃ k, p = opair η k ∧ η ∈ l ∧
      IsFunc k l l ∧ ∀ β, β ∈ l → cof β = μ → η ⊆ app (app Φ β) ξ → (∃ ζ, ζ ∈ β) →
        ∃ ζ, ζ ∈ β ∧ app k ζ ∉ β) μ (fun ξ hξ => by
      obtain ⟨η, hη, h2⟩ := hcon ξ hξ
      simp only [StatO, not_forall] at h2
      obtain ⟨k, hk, h2⟩ := h2
      push Not at h2
      exact ⟨opair η k, η, k, rfl, hη, hk, fun β hβ h3 h4 h5 =>
        h2 β ((mem_sep).2 ⟨(hmE β).2 ⟨hβ, h3⟩, h4⟩) hβ h5⟩) (by prove_def)
    have hμs : SizeLt μ l := ⟨μ, hμl, .refl μ⟩
    have he1 : ∀ ξ, ξ ∈ μ → pfst (app e ξ) ∈ l ∧ IsFunc (psnd (app e ξ)) l l ∧
        ∀ β, β ∈ l → cof β = μ → pfst (app e ξ) ⊆ app (app Φ β) ξ → (∃ ζ, ζ ∈ β) →
          ∃ ζ, ζ ∈ β ∧ app (psnd (app e ξ)) ζ ∉ β := fun ξ hξ => by
      obtain ⟨η, k, h2, h3⟩ := he ξ hξ
      rw [h2, pfst_opair, psnd_opair]; exact h3
    have h2 := hl.sup_mem hμs (F := fun ξ => pfst (app e ξ)) (by prove_def)
      fun ξ hξ => (he1 ξ hξ).1
    -- an ordinal in `E` that is closed under all the functions
    obtain ⟨β, hβE, hβ, h0, h3⟩ := hE.tail hl h2
      (lam l fun x => bigU μ fun ξ => succ (app (psnd (app e ξ)) x))
      ((isFn_lam _).isFunc fun x hx => by
        rw [app_lam hx]
        exact hl.sup_mem hμs (F := fun ξ => app (psnd (app e ξ)) x) (by prove_def)
          fun ξ hξ => (he1 ξ hξ).2.1.app_mem hx)
    obtain ⟨hβE, h4⟩ := (mem_sep).1 hβE
    have hβo := hlo.mem hβ
    obtain ⟨hf, hfc⟩ := hΦ β hβE
    obtain ⟨ξ, hξ, h5⟩ := hfc _ h4
    obtain ⟨ζ, hζ, h6⟩ := (he1 ξ hξ).2.2 β hβ ((hmE β).1 hβE).2 (fun z hz => h5 z
      ((mem_bigU (by prove_def)).2 ⟨ξ, hξ, mem_succ.2 (.inl hz)⟩)) h0
    have h7 := h3 ζ hζ
    rw [app_lam (hlo.trans hζ hβ)] at h7
    exact h6 (hβo.trans ((mem_bigU (by prove_def)).2 ⟨ξ, hξ, by simp⟩) h7)
  -- arbitrarily large values on stationary sets
  have h2 : ∀ η, η ∈ l → ∃ γ, η ⊆ γ ∧
      StatO l (sep (sep l fun β => cof β = μ) fun β => app (app Φ β) ξ = γ) := fun η hη => by
    obtain ⟨γ, -, h2⟩ := (h1 η hη).fodor hl (empty_mem_lim hl.1.1)
      (h := fun β => app (app Φ β) ξ) (by prove_def) fun β hβ =>
        .inl ((hΦ β ((mem_sep).1 hβ).1).1.app_mem hξ)
    obtain ⟨β, hβ, -⟩ := h2 (lam l fun x => x) ((isFn_lam _).isFunc fun x hx => by
      rwa [app_lam hx])
    obtain ⟨hβ, h3⟩ := (mem_sep).1 hβ
    refine ⟨γ, h3 ▸ ((mem_sep).1 hβ).2, h2.mono fun β hβ => ?_⟩
    obtain ⟨hβ, h3⟩ := (mem_sep).1 hβ
    exact (mem_sep).2 ⟨((mem_sep).1 hβ).1, h3⟩
  obtain ⟨γ₀, -, h3⟩ := h2 ∅ (empty_mem_lim hl.1.1)
  have hγ₀ : γ₀ ∈ l := by
    obtain ⟨β, hβ, hβl, -⟩ := h3 (lam l fun x => x) ((isFn_lam _).isFunc fun x hx => by
      rwa [app_lam hx])
    obtain ⟨hβE, h4⟩ := (mem_sep).1 hβ
    exact h4 ▸ hlo.trans ((hΦ β hβE).1.app_mem hξ) hβl
  obtain ⟨γ₁, h4, h5⟩ := h2 _ (hl.succ_mem hγ₀)
  refine ⟨_, fun β hβ => ((mem_sep).1 hβ).1, h3, h5.mono fun β hβ => ?_⟩
  obtain ⟨hβE, h6⟩ := (mem_sep).1 hβ
  refine (mem_sep).2 ⟨((hmE β).1 hβE).1, ((hmE β).1 hβE).2, fun h7 => ?_⟩
  have h8 := ((mem_sep).1 h7).2
  rw [h6] at h8
  exact mem_irrefl γ₀ (h8 ▸ h4 γ₀ (by simp))

end ZFC

end SetModel
