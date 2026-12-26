module

public import Larson2012.CompletelyJonsson.EmbeddingBound
public import Larson2012.Sharps.InnerModels
public import Larson2012.Sharps.Height

/-!
# The theory of the indiscernibles and inaccessible cardinals

For a set `A` of reals with a theory `B` of indiscernibles, the inaccessible cardinals are
indiscernibles of the models `Γ(B, α)`, and `Γ(B, κ)` has the height `κ` for an inaccessible `κ`.

* `IsInaccSeq`: a finite increasing sequence of inaccessible cardinals below an inaccessible
  cardinal `κ`.
* `IsEM.mem_iff_of_isInaccSeq`: a sentence with `N` constants for indiscernibles belongs to `B` if
  and only if it is true in `L_κ(A)` for such a sequence of length `N`.
* `EndEmb.image_eq_of_isInaccSeq`: two transitive models in which `A` has a theory of
  indiscernibles have the same theory if they have finite sequences of this kind of each length in
  common.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `t` is an increasing sequence of length `N` of inaccessible cardinals below the inaccessible
cardinal `κ`. -/
def IsInaccSeq (t N κ : V) : Prop := IsInacc κ ∧ IsIncr t N κ ∧ ∀ i, i ∈ N → IsInacc (app t i)

end Defs

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {A B β κ I N t c p D : V}

theorem _root_.SetModel.IsInacc.mem_Vs_of_subset_Rl (hκ : IsInacc κ) (hA : A ⊆ Rl V) :
    A ∈ Vs κ := by
  have h1 := ord_mem_Vs hκ.1.1 hκ.2.1
  exact isTrans_mem_Vs hκ.1.1 (fun x hx => mem_power.2 (mem_Rl.1 (hA x hx)).1)
    (power_mem_Vs hκ.1.1 (prod_mem_Vs hκ.1.1 h1 h1))

/-- **The theory at inaccessible cardinals.** Let `A` be a set of reals and `Γ(B, κ) = L_β(A)` for
an inaccessible cardinal `κ`. Then `β = κ`, and the inaccessible cardinals below `κ` are
indiscernibles of this model, so that they decide the sentences of `B`. -/
theorem IsEM.mem_iff_of_isInaccSeq (h : IsEM A B β I) (hA : A ⊆ Rl V) (hI : ot I = κ)
    (hN : N ∈ (omega : V)) (ht : IsInaccSeq t N κ) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ N)) : opair c p ∈ B ↔ interp t p ∈ Sat (Lv A κ) c := by
  have hAω : ∀ a, a ∈ A → a ∉ (omega : V) := fun a ha => notMem_omega_of_mem_Rl (hA a ha)
  have hsz : ∀ {μ : V}, IsInacc μ → SizeLt A μ := fun hμ =>
    hμ.sizeLt_of_mem (hμ.mem_Vs_of_subset_Rl hA)
  obtain ⟨h1, h2, h3⟩ := ht
  obtain rfl := h.height_eq hAω h1.1.isCard (hsz h1) h1.2.1 hI
  refine h.theory N t c p hN ⟨h2.1.isFn.isFunc fun i hi => ?_, h2.2⟩ hc hp
  have h4 := h3 i hi
  exact h.card_mem hAω h4.1.isCard (hsz h4) h4.2.1 (hI ▸ h2.1.app_mem hi)

/-- The models `Γ(B, κ)` for inaccessible cardinals `κ` have the height `κ`. -/
theorem IsEMTheory.exists_isEM_inacc (h : IsEMTheory A B) (hA : A ⊆ Rl V) (hκ : IsInacc κ) :
    ∃ I, IsEM A B κ I ∧ ot I = κ := by
  obtain ⟨β, I, h1, h2⟩ := h.2 κ hκ.1.1.1
  obtain rfl := h1.height_eq (fun a ha => notMem_omega_of_mem_Rl (hA a ha)) hκ.1.isCard
    (hκ.sizeLt_of_mem (hκ.mem_Vs_of_subset_Rl hA)) hκ.2.1 h2
  exact ⟨I, h1, h2⟩

omit [IsZFC V] in
/-- The restrictions of an increasing sequence of inaccessible cardinals of length `ω`. -/
theorem isInaccSeq_lam [IsZF V] (hD : ∀ i, i ∈ (omega : V) → IsInacc (app D i))
    (hD' : ∀ i, i ∈ (omega : V) → app D i ∈ app D (succ i)) (hN : N ∈ (omega : V)) :
    IsInaccSeq (lam N (app D)) N (app D N) := by
  have h1 : ∀ j, j ∈ (omega : V) → ∀ i, i ∈ j → app D i ∈ app D j := fun j hj =>
    omega_induction (P := fun j => ∀ i, i ∈ j → app D i ∈ app D j) (by prove_def)
      (fun i hi => (notMem_empty _ hi).elim) (fun j hj ih i hi => by
        have h2 := hD' j hj
        rcases mem_succ.1 hi with h3 | rfl
        · exact (hD _ (succ_mem_omega hj)).1.1.1.trans (ih i h3) h2
        · exact h2) hj
  have h2 : ∀ i, i ∈ N → i ∈ (omega : V) := mem_omega_subset hN
  refine ⟨hD N hN, ⟨(isFn_lam _).isFunc fun i hi => ?_, fun i j hj hi => ?_⟩, fun i hi => ?_⟩
  · rw [app_lam hi]; exact h1 N hN i hi
  · rw [app_lam hj, app_lam ((isOrd_of_mem_omega hN).trans hi hj)]
    exact h1 j (h2 j hj) i hi
  · rw [app_lam hi]; exact hD i (h2 i hi)

end ZFC

end Larson2012

namespace SetModel.EndEmb

open Larson2012

universe u

variable {W P U : Type u} [L.Structure W] [L.Structure P] [L.Structure U] [IsZFC W] [IsZFC P]
  [IsZF U] (e : EndEmb W U) (σ : EndEmb P U)

/-- A sequence of inaccessible cardinals of a larger model is one in the smaller model. -/
theorem isInaccSeq_of_map {t N κ : W} (h : IsInaccSeq (e t) (e N) (e κ)) : IsInaccSeq t N κ :=
  ⟨e.isInacc_of_map h.1, e.isIncr_iff.1 h.2.1, fun i hi =>
    e.isInacc_of_map (e.map_app t i ▸ h.2.2 _ (e.mem_iff.2 hi))⟩

omit [IsZFC W] in
/-- For a full embedding the two models have the same sequences of inaccessible cardinals. -/
theorem Full.isInaccSeq_map [IsZF W] {e : EndEmb W U} (he : e.Full) {t N κ : W}
    (h : IsInaccSeq t N κ) : IsInaccSeq (e t) (e N) (e κ) :=
  ⟨he.isInacc_iff.2 h.1, e.isIncr_iff.2 h.2.1, e.forall_mem.2 fun i hi => by
    rw [← e.map_app]; exact he.isInacc_iff.2 (h.2.2 i hi)⟩

/-- One inclusion for `image_eq_of_isInaccSeq`. -/
theorem subset_of_isInaccSeq {A B : W} {A' B' : P} (hA : A ⊆ Rl W) (hA' : A' ⊆ Rl P)
    (hAA : e A = σ A') (hB : B ⊆ sentences A)
    (h : ∀ κ, IsInacc κ → ∃ I, IsEM A B κ I ∧ ot I = κ)
    (h' : ∀ κ, IsInacc κ → ∃ I, IsEM A' B' κ I ∧ ot I = κ)
    (hs : ∀ n, n ∈ (omega : W) → ∃ (t κ : W) (t' n' κ' : P), n' ∈ (omega : P) ∧ e n = σ n' ∧
      e t = σ t' ∧ e κ = σ κ' ∧ IsInaccSeq t n κ ∧ IsInaccSeq t' n' κ') : e B ⊆ σ B' := by
  refine e.forall_mem.2 fun z hz => ?_
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (hB z hz)
  obtain ⟨n, hn, hp⟩ := exists_mem_FinSeq_union hp
  obtain ⟨t, κ, t', n', κ', hn', h1, h2, h3, h4, h5⟩ := hs n hn
  -- the same sentence in the other model
  obtain ⟨c', hc', h6⟩ : ∃ c', c' ∈ Vs (omega : P) ∧ e c = σ c' := by
    have h6 := e.mem_iff.2 hc
    rw [e.map_Vs_omega, ← σ.map_Vs_omega] at h6
    exact σ.mem_map.1 h6
  obtain ⟨p', hp', h7⟩ : ∃ p', p' ∈ FinSeq (A' ∪ n') ∧ e p = σ p' := by
    have h7 := e.mem_iff.2 hp
    rw [e.map_FinSeq, e.map_union, hAA, h1, ← σ.map_union, ← σ.map_FinSeq] at h7
    exact σ.mem_map.1 h7
  obtain ⟨I, h8, h9⟩ := h κ h4.1
  obtain ⟨I', h8', h9'⟩ := h' κ' h5.1
  have h10 := (h8.mem_iff_of_isInaccSeq hA h9 hn h4 hc hp).1 hz
  have h11 : interp t' p' ∈ Sat (Lv A' κ') c' := by
    rw [← σ.mem_iff, σ.map_interp, σ.map_Sat, σ.map_Lv, ← h2, ← h7, ← h6, ← h3, ← hAA,
      ← e.map_interp, ← e.map_Lv, ← e.map_Sat]
    exact e.mem_iff.2 h10
  rw [e.map_opair, h6, h7, ← σ.map_opair]
  exact σ.mem_iff.2 ((h8'.mem_iff_of_isInaccSeq hA' h9' hn' h5 hc' hp').2 h11)

/-- **Comparison of two theories of indiscernibles.** Let `W` and `P` be models of ZFC that are
transitive parts of `U`, and let `A` be a set of reals in both models, with a theory `B` in `W` and
a theory `B'` in `P` that have models `Γ(B, κ)` and `Γ(B', κ)` for the inaccessible cardinals `κ` of
the two models. If for every `n < ω` the two models have an increasing sequence of `n + 1`
inaccessible cardinals in common, then `B = B'`. -/
theorem image_eq_of_isInaccSeq {A B : W} {A' B' : P} (hA : A ⊆ Rl W) (hA' : A' ⊆ Rl P)
    (hAA : e A = σ A') (hB : B ⊆ sentences A) (hB' : B' ⊆ sentences A')
    (h : ∀ κ, IsInacc κ → ∃ I, IsEM A B κ I ∧ ot I = κ)
    (h' : ∀ κ, IsInacc κ → ∃ I, IsEM A' B' κ I ∧ ot I = κ)
    (hs : ∀ u, u ∈ (omega : U) → ∃ (t n κ : W) (t' n' κ' : P), e n = u ∧ σ n' = u ∧
      e t = σ t' ∧ e κ = σ κ' ∧ IsInaccSeq t n κ ∧ IsInaccSeq t' n' κ') : e B = σ B' := by
  have h1 : ∀ {n : W}, e n ∈ (omega : U) ↔ n ∈ (omega : W) := by
    intro n; rw [← e.map_omega, e.mem_iff]
  have h2 : ∀ {n : P}, σ n ∈ (omega : U) ↔ n ∈ (omega : P) := by
    intro n; rw [← σ.map_omega, σ.mem_iff]
  refine Subset.antisymm (e.subset_of_isInaccSeq σ hA hA' hAA hB h h' fun n hn => ?_)
    (σ.subset_of_isInaccSeq e hA' hA hAA.symm hB' h' h fun n' hn' => ?_)
  · obtain ⟨t, m, κ, t', n', κ', h3, h4, h5, h6, h7, h8⟩ := hs _ (h1.2 hn)
    obtain rfl := e.inj h3
    exact ⟨t, κ, t', n', κ', h2.1 (h4 ▸ h1.2 hn), h4.symm, h5, h6, h7, h8⟩
  · obtain ⟨t, n, κ, t', m, κ', h3, h4, h5, h6, h7, h8⟩ := hs _ (h2.2 hn')
    obtain rfl := σ.inj h4
    exact ⟨t', κ', t, n, κ, h1.1 (h3 ▸ h2.2 hn'), h3.symm, h5.symm, h6.symm, h8, h7⟩

end SetModel.EndEmb
