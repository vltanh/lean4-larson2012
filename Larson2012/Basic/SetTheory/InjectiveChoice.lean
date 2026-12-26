module

public import Larson2012.Basic.SetTheory.CardinalArithmetic

/-!
# Choosing different elements from large sets

If `|C_p| ≥ |P|` for each `p ∈ P`, then there is an injective choice function for the sets `C_p`
(`exists_injective_choice`). This is the recursion in the construction of Bernstein sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **An injective choice function** for sets `C_p`, `p ∈ P`, that have at least as many elements as
`P`. By recursion on the cardinal `|P|`: fewer than `|P|` elements are chosen before each step. -/
theorem exists_injective_choice {P : V} {C : V → V} (h : ∀ p, p ∈ P → P ≼ᶜ C p)
    (hC : DT fun c : Fin 1 → V => C (c 0) := by prove_def) :
    ∃ g, IsFn g P ∧ (∀ p, p ∈ P → app g p ∈ C p) ∧
      ∀ p q, p ∈ P → q ∈ P → app g p = app g q → p = q := by
  have hC' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf =>
    hC.subst (t := fun _ => _) fun _ => hf
  obtain ⟨κ, hκ, ⟨i, hi, hinj⟩, h2⟩ := exists_card P
  -- the sets are indexed by the elements of `κ`
  obtain ⟨B, -, hB⟩ := exists_fn
    (R := fun ξ y => P ≼ᶜ y ∧ ∀ p, p ∈ P → app i p = ξ → y = C p) κ fun ξ _ => by
      by_cases hξ : ∃ p, p ∈ P ∧ app i p = ξ
      · obtain ⟨p, hp, rfl⟩ := hξ
        exact ⟨C p, h p hp, fun q hq he => by rw [hinj q p hq hp he]⟩
      · exact ⟨P, .refl P, fun p hp he => (hξ ⟨p, hp, he⟩).elim⟩
  obtain ⟨c, hc⟩ := exists_choice (bigU κ (app B))
  obtain ⟨G, hG, hGe⟩ : ∃ G : V → V, (∀ {n : ℕ} {f : (Fin n → V) → V}, DT f →
      DT fun k => G (f k)) ∧ ∀ ξ, G ξ = app c (app B ξ \ repl ξ G) := by
    refine ⟨recV fun ξ u => app c (app B ξ \ repl ξ (app u)), fun hf => by prove_def, fun ξ => ?_⟩
    rw [recV_eq]
    refine congrArg (fun z => app c (app B ξ \ z)) (ext fun z => ?_)
    rw [mem_repl, mem_repl]
    exact exists_congr fun η => and_congr_right fun hη => by rw [app_lam hη]
  have key : ∀ ξ, ξ ∈ κ → G ξ ∈ app B ξ ∧ ∀ η, η ∈ ξ → G ξ ≠ G η := fun ξ hξ => by
    have h3 : G ξ ∈ app B ξ \ repl ξ G := by
      rw [hGe ξ]
      refine hc _ (fun z hz => (mem_bigU).2 ⟨ξ, hξ, (mem_sdiff.1 hz).1⟩) fun h3 => ?_
      have h4 : app B ξ ⊆ repl ξ G := fun z hz => by
        by_contra h5
        exact notMem_empty z (h3 ▸ mem_sdiff.2 ⟨hz, h5⟩)
      exact hκ.2 ξ hξ (((h2.trans (hB ξ hξ).1).trans (leC_of_subset h4)).trans (repl_leC ξ))
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h3
    exact ⟨h4, fun η hη he => h5 (he ▸ mem_repl_of_mem hη)⟩
  refine ⟨lam P fun p => G (app i p), isFn_lam P, fun p hp => ?_, fun p q hp hq he => ?_⟩
  · rw [app_lam hp, ← (hB _ (hi.app_mem hp)).2 p hp rfl]
    exact (key _ (hi.app_mem hp)).1
  · rw [app_lam hp, app_lam hq] at he
    have h3 := hi.app_mem hp
    have h4 := hi.app_mem hq
    rcases (hκ.1.mem h3).trichotomy (hκ.1.mem h4) with h5 | h5 | h5
    · exact ((key _ h4).2 _ h5 he.symm).elim
    · exact hinj p q hp hq h5
    · exact ((key _ h3).2 _ h5 he).elim

end SetModel
