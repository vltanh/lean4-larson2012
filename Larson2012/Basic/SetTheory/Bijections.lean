module

public import Larson2012.Basic.SetTheory.CardinalArithmetic

/-!
# Bijections and maximal families

* `exists_bij`: two sets that inject into each other have a bijection.
* `exists_maximal_family`: a set `A₀` whose elements are pairwise related by a definable symmetric
  relation `R` is contained in a maximal subset of `E` with this property. With "incompatible" for
  `R`, this extends an antichain to a maximal one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- `f` is a bijection from `x` to `y`. -/
def IsBij [IsZ V] (f x y : V) : Prop :=
  IsInj f x y ∧ ∀ b, b ∈ y → ∃ a, a ∈ x ∧ app f a = b

@[defn] protected theorem DP.isBij [IsZ V] {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) (hh : DT h) : DP fun c => IsBij (f c) (g c) (h c) := by
  unfold SetModel.IsBij; prove_def

section ZF

variable [IsZF V]

/-- The inverse of a bijection. -/
theorem IsBij.exists_inv {f x y : V} (h : IsBij f x y) :
    ∃ g, IsBij g y x ∧ (∀ a, a ∈ x → app g (app f a) = a) ∧ ∀ b, b ∈ y → app f (app g b) = b := by
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique (R := fun b a => a ∈ x ∧ app f a = b) y h.2
    (fun b _ a a' h1 h2 => h.1.2 a a' h1.1 h2.1 (h1.2.trans h2.2.symm)) (by prove_def)
  have h1 : ∀ a, a ∈ x → app g (app f a) = a := fun a ha => by
    obtain ⟨h2, h3⟩ := hg' _ (h.1.1.app_mem ha)
    exact h.1.2 _ _ h2 ha h3
  exact ⟨g, ⟨⟨hg.isFunc fun b hb => (hg' b hb).1, fun b b' hb hb' e => by
    rw [← (hg' b hb).2, ← (hg' b' hb').2, e]⟩, fun a ha => ⟨_, h.1.1.app_mem ha, h1 a ha⟩⟩, h1,
    fun b hb => (hg' b hb).2⟩

theorem IsBij.trans {f g x y z : V} (h : IsBij f x y) (h' : IsBij g y z) :
    IsBij (lam x fun a => app g (app f a)) x z := by
  have h1 : ∀ a, a ∈ x → app (lam x fun a => app g (app f a)) a = app g (app f a) :=
    fun a ha => app_lam ha
  refine ⟨⟨(isFn_lam _).isFunc fun a ha => ?_, fun a b ha hb e => ?_⟩, fun c hc => ?_⟩
  · rw [h1 a ha]; exact h'.1.1.app_mem (h.1.1.app_mem ha)
  · rw [h1 a ha, h1 b hb] at e
    exact h.1.2 a b ha hb (h'.1.2 _ _ (h.1.1.app_mem ha) (h.1.1.app_mem hb) e)
  · obtain ⟨b, hb, rfl⟩ := h'.2 c hc
    obtain ⟨a, ha, rfl⟩ := h.2 b hb
    exact ⟨a, ha, h1 a ha⟩

end ZF

variable [IsZFC V]

/-- A set has a bijection with its cardinality. -/
theorem exists_bij_card (x : V) : ∃ f, IsBij f x (card x) := by
  obtain ⟨hκ, ⟨g, hg, hg'⟩, h1⟩ := card_spec x
  let S := repl x (app g)
  have hS : ∀ a, a ∈ x → app g a ∈ S := fun a ha => mem_repl_of_mem ha
  have hS' : S ⊆ card x := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hz
    exact hg.app_mem ha
  have hO : ∀ a, a ∈ S → IsOrd a := fun a ha => hκ.1.mem (hS' a ha)
  have h2 : ot S = card x := by
    refine Subset.antisymm (ot_subset_ord hκ.1 hS') (hκ.subset_of_leC (isOrd_ot hO) ?_)
    exact h1.trans ((leC_of (F := app g) hS fun a b ha hb => hg' a b ha hb).trans (leC_ot hO))
  have h3 : ∀ a, a ∈ x → app (lam x fun a => col S (app g a)) a = col S (app g a) :=
    fun a ha => app_lam ha
  refine ⟨lam x fun a => col S (app g a), ⟨(isFn_lam _).isFunc fun a ha => ?_,
    fun a b ha hb e => ?_⟩, fun c hc => ?_⟩
  · rw [h3 a ha, ← h2]; exact col_mem_ot (hS a ha)
  · rw [h3 a ha, h3 b hb] at e
    exact hg' a b ha hb (col_inj_ot hO (hS a ha) (hS b hb) e)
  · obtain ⟨b, hb, rfl⟩ := mem_ot.1 (h2.symm ▸ hc)
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hb
    exact ⟨a, ha, h3 a ha⟩

/-- Two sets that inject into each other have a bijection. -/
theorem exists_bij {x y : V} (h : x ≼ᶜ y) (h' : y ≼ᶜ x) : ∃ f, IsBij f x y := by
  obtain ⟨f, hf⟩ := exists_bij_card x
  obtain ⟨g, hg⟩ := exists_bij_card y
  rw [← card_eq_iff.2 ⟨h, h'⟩] at hg
  obtain ⟨g', hg', -⟩ := hg.exists_inv
  exact ⟨_, hf.trans hg'⟩

/-- A family `A₀ ⊆ E` of pairwise related elements is contained in a maximal one: every element of
`E` belongs to it, or is not related to some element of it. -/
theorem exists_maximal_family {E A₀ : V} {R : V → V → Prop} (h0 : A₀ ⊆ E)
    (h1 : ∀ a b, a ∈ A₀ → b ∈ A₀ → a ≠ b → R a b) (hs : ∀ a b, R a b → R b a)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ A, A₀ ⊆ A ∧ A ⊆ E ∧ (∀ a b, a ∈ A → b ∈ A → a ≠ b → R a b) ∧
      ∀ e, e ∈ E → e ∈ A ∨ ∃ a, a ∈ A ∧ ¬ R a e := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨α, e, hα, he, hr, he'⟩ := exists_ordinal_enum E
  -- `T ξ` is the set of the elements chosen before the stage `ξ`
  let H : V → V → V := fun ξ g => bigU ξ fun η => app g η ∪ sep (upair (app e η) (app e η))
    fun z => (∀ a, a ∈ app g η → R a z) ∧ ∀ a, a ∈ A₀ → R a z
  let T : V → V := recV H
  have hTd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) := fun hf => by prove_def
  have hT : ∀ ξ z, z ∈ T ξ ↔ ∃ η, η ∈ ξ ∧ (z ∈ T η ∨ z = app e η ∧ (∀ a, a ∈ T η → R a z) ∧
      ∀ a, a ∈ A₀ → R a z) := fun ξ z => by
    change z ∈ recV H ξ ↔ _
    rw [recV_eq]
    change z ∈ bigU ξ _ ↔ _
    rw [mem_bigU]
    refine exists_congr fun η => and_congr_right fun hη => ?_
    rw [app_lam hη, mem_union, mem_sep, mem_upair, or_self]
  have h2 : ∀ ξ, IsOrd ξ → (∀ a b, a ∈ T ξ → b ∈ T ξ → a ≠ b → R a b) ∧
      ∀ a b, a ∈ A₀ → b ∈ T ξ → R a b := fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => (∀ a b, a ∈ T ξ → b ∈ T ξ → a ≠ b → R a b) ∧
      ∀ a b, a ∈ A₀ → b ∈ T ξ → R a b) (fun ξ hξ ih => ⟨?_, fun a b ha hb => ?_⟩) hξ
    · have key : ∀ a b η, η ∈ ξ → (a ∈ T η ∨ a = app e η ∧ (∀ c, c ∈ T η → R c a) ∧
          ∀ c, c ∈ A₀ → R c a) → (b ∈ T η ∨ b = app e η ∧ (∀ c, c ∈ T η → R c b) ∧
          ∀ c, c ∈ A₀ → R c b) → a ≠ b → R a b := by
        rintro a b η hη (ha | ⟨ha, ha', -⟩) (hb | ⟨hb, hb', -⟩) hab
        · exact (ih η hη).1 a b ha hb hab
        · exact hb' a ha
        · exact hs _ _ (ha' b hb)
        · exact (hab (ha.trans hb.symm)).elim
      intro a b ha hb hab
      obtain ⟨η, hη, ha'⟩ := (hT ξ a).1 ha
      obtain ⟨η', hη', hb'⟩ := (hT ξ b).1 hb
      rcases (hξ.mem hη).trichotomy (hξ.mem hη') with h | rfl | h
      · exact key a b η' hη' (.inl ((hT η' a).2 ⟨η, h, ha'⟩)) hb' hab
      · exact key a b η hη ha' hb' hab
      · exact key a b η hη ha' (.inl ((hT η b).2 ⟨η', h, hb'⟩)) hab
    · obtain ⟨η, hη, hb' | ⟨-, -, hb'⟩⟩ := (hT ξ b).1 hb
      · exact (ih η hη).2 a b ha hb'
      · exact hb' a ha
  obtain ⟨h3, h4⟩ := h2 α hα
  refine ⟨A₀ ∪ T α, fun a ha => mem_union.2 (.inl ha), fun a ha => ?_, fun a b ha hb hab => ?_,
    fun c hc => ?_⟩
  · rcases mem_union.1 ha with ha | ha
    · exact h0 a ha
    · have h5 : ∀ ξ, IsOrd ξ → ξ ⊆ α → T ξ ⊆ E := fun ξ hξ => by
        refine IsOrd.induction (P := fun ξ => ξ ⊆ α → T ξ ⊆ E) (fun ξ hξ ih h5 z hz => ?_) hξ
        obtain ⟨η, hη, hz | ⟨rfl, -⟩⟩ := (hT ξ z).1 hz
        · exact ih η hη (Subset.trans (hξ.1 η hη) h5) z hz
        · exact hr ▸ IsFunc.app_mem he (h5 η hη)
      exact h5 α hα (Subset.refl α) a ha
  · rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact h1 a b ha hb hab
    · exact h4 a b ha hb
    · exact hs _ _ (h4 b a hb ha)
    · exact h3 a b ha hb hab
  · obtain ⟨ξ, hξ⟩ := mem_ran.1 (hr.symm ▸ hc)
    have hξ' : ξ ∈ α := (opair_mem_prod.1 (he.1 _ hξ)).1
    obtain rfl := (he.opair_mem_iff hξ').1 hξ
    by_cases h5 : (∀ a, a ∈ T ξ → R a (app e ξ)) ∧ ∀ a, a ∈ A₀ → R a (app e ξ)
    · exact .inl (mem_union.2 (.inr ((hT α _).2 ⟨ξ, hξ', .inr ⟨rfl, h5⟩⟩)))
    · refine .inr ?_
      by_contra h6
      push Not at h6
      exact h5 ⟨fun a ha => h6 a (mem_union.2 (.inr ((hT α a).2 ⟨ξ, hξ', .inl ha⟩))),
        fun a ha => h6 a (mem_union.2 (.inl ha))⟩

end SetModel
