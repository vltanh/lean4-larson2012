module

public import Larson2012.Sharps.FiniteStretching

/-!
# A theory with the conditions of the sharp and well-founded models is the sharp (Section 7)

Let `A` be the set of the reals of `L(A)`, and let the set `B` of sentences satisfy the conditions
`IsThy`. If the relation `∈` between the terms of `Γ(B, α)` that the sentences in `B` give
(`SntMem`) is well-founded for every countable ordinal `α`, then `B = A^#` (`isSharp_of_isThy`).

The conditions give a term model for the constants in `A ∪ ω`. It is a level `L_γ(A)` in which the
values of the constants `i_n` are remarkable indiscernibles with the theory `B`
(`IsThy.exists_isRem`). These indiscernibles are stretched along a countable limit ordinal
(`IsRem.exists_stretch`), and the hull of an initial segment is the model `Γ(B, α)`, for every
countable ordinal `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A B δ : V}

/-- Every countable ordinal is a subset of a countable limit ordinal. -/
theorem exists_countable_isLim (hδ : IsOrd δ) (hc : δ ≼ᶜ omega) :
    ∃ α, IsLim α ∧ δ ⊆ α ∧ α ≼ᶜ omega := by
  obtain ⟨F, hF⟩ : ∃ F : V → V, F = natRec δ fun _ r => succ r := ⟨_, rfl⟩
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by subst hF; prove_def
  have h0 : F ∅ = δ := by subst hF; exact natRec_empty (by prove_def)
  have h1 : ∀ n, n ∈ (omega : V) → F (succ n) = succ (F n) := fun n hn => by
    subst hF; exact natRec_succ (H := fun _ r => succ r) (by prove_def) hn
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hFd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨R, hR⟩ : ∃ R, ∀ z, z ∈ R ↔ ∃ n, n ∈ (omega : V) ∧ z = F n :=
    ⟨repl omega F, fun z => mem_repl (by prove_def)⟩
  have h2 : ∀ n, n ∈ (omega : V) → IsOrd (F n) ∧ ∀ z, z ∈ F n → z ∈ δ ∪ R := fun n hn => by
    refine omega_induction (P := fun n => IsOrd (F n) ∧ ∀ z, z ∈ F n → z ∈ δ ∪ R) (by prove_def)
      ⟨h0.symm ▸ hδ, fun z hz => mem_union.2 (.inl (h0 ▸ hz))⟩ (fun k hk ih => ?_) hn
    rw [h1 k hk]
    refine ⟨ih.1.succ, fun z hz => ?_⟩
    rcases mem_succ.1 hz with hz | rfl
    · exact ih.2 z hz
    · exact mem_union.2 (.inr ((hR _).2 ⟨k, hk, rfl⟩))
  refine ⟨δ ∪ R, ⟨⟨fun z hz w hw => ?_, fun z hz => ?_⟩, ⟨δ, mem_union.2 (.inr ((hR _).2
    ⟨∅, empty_mem_omega, h0.symm⟩))⟩, fun z hz => ?_⟩, fun z hz => mem_union.2 (.inl hz),
    union_leC_omega hc (leC_of_surj_ord isOrd_omega (F := F) fun z hz => ?_)⟩
  · rcases mem_union.1 hz with hz | hz
    · exact mem_union.2 (.inl (hδ.1 z hz w hw))
    · obtain ⟨n, hn, rfl⟩ := (hR z).1 hz
      exact (h2 n hn).2 w hw
  · rcases mem_union.1 hz with hz | hz
    · exact (hδ.mem hz).1
    · obtain ⟨n, hn, rfl⟩ := (hR z).1 hz
      exact (h2 n hn).1.1
  · rcases mem_union.1 hz with hz | hz
    · have h3 : succ z ⊆ δ := fun w hw => (mem_succ.1 hw).elim (hδ.1 z hz w) (· ▸ hz)
      rcases ((hδ.mem hz).succ.subset_iff hδ).1 h3 with h4 | h4
      · exact mem_union.2 (.inl h4)
      · exact mem_union.2 (.inr ((hR _).2 ⟨∅, empty_mem_omega, h4.trans h0.symm⟩))
    · obtain ⟨n, hn, rfl⟩ := (hR z).1 hz
      exact mem_union.2 (.inr ((hR _).2 ⟨_, succ_mem_omega hn, (h1 n hn).symm⟩))
  · obtain ⟨n, hn, rfl⟩ := (hR z).1 hz
    exact ⟨n, hn, rfl⟩

/-- **The indiscernibles of the term model.** If `B` satisfies the conditions of the sharp and the
relation `∈` between the terms of `Γ(B, ω)` is well-founded, then `B` is the theory of a set of
remarkable indiscernibles of order type `ω` for a model `L_γ(A)` of ZF. -/
theorem IsThy.exists_isRem (h : IsThy (FinSeq (A ∪ omega)) B) (hA : IsRealsOf A)
    (hB : B ⊆ sentences A) (hwf : ∀ T, T ⊆ sharpTerms A omega → (∃ t, t ∈ T) →
      ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ SntMem A B omega t' t) :
    ∃ γ I, IsOrd γ ∧ IsZFs (Lv A γ) ∧ IsRem A γ I ∧ emTh A γ I = B ∧ ot I = omega := by
  obtain ⟨M, σ, hM⟩ := h.exists_isTermMod fun T hT hne => by
    obtain ⟨t, ht, h1⟩ := hwf T hT hne
    refine ⟨t, ht, fun t' ht' h2 => h1 t' ht' ?_⟩
    obtain ⟨c, s, hc, hs, rfl⟩ := mem_prod.1 (hT t ht)
    obtain ⟨c', s', hc', hs', rfl⟩ := mem_prod.1 (hT t' ht')
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair] at h2
    exact h2.sntMem hA hc' hs' hc hs
  obtain ⟨hγ, h1⟩ := hM.eq_Lv h hA
  obtain ⟨I, hI⟩ : ∃ I, ∀ x, x ∈ I ↔ ∃ k, k ∈ (omega : V) ∧ x = app σ k :=
    ⟨repl omega (app σ), fun x => mem_repl (by prove_def)⟩
  have hR := hM.isRem h hA hI hγ h1
  refine ⟨_, I, hγ, h1 ▸ hM.isZFs h, hR, hM.emTh_eq h hA hI hγ h1 hB, ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = lam omega fun n => app σ n := ⟨_, rfl⟩
  have h2 : ∀ n, n ∈ (omega : V) → app φ n = app σ n := fun n hn => hφ ▸ app_lam hn
  rw [← ot_of_isOrd (isOrd_omega (V := V))]
  refine (ot_eq_ot (φ := φ) (fun a ha => isOrd_of_mem_omega ha) (hR.isOrd_mem hγ)
    ((hφ ▸ isFn_lam _ : IsFn φ omega).isFunc fun n hn => (hI _).2 ⟨n, hn, h2 n hn⟩)
    (fun m n hm hn => ?_) fun ι hι => ?_).symm
  · rw [h2 m hm, h2 n hn]; exact hM.app_mem_app h hm hn
  · obtain ⟨n, hn, rfl⟩ := (hI ι).1 hι
    exact ⟨n, hn, h2 n hn⟩

/-- **A theory with the conditions of the sharp is the sharp** if the relation `∈` between the terms
of `Γ(B, α)` is well-founded for all countable ordinals `α`. -/
theorem isSharp_of_isThy (hDC : DC V) (hA : IsRealsOf A) (hB : B ⊆ sentences A)
    (h : IsThy (FinSeq (A ∪ omega)) B) (hwf : ∀ α, IsOrd α → α ≼ᶜ omega →
      ∀ T, T ⊆ sharpTerms A α → (∃ t, t ∈ T) → ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ SntMem A B α t' t) :
    IsSharp A B := by
  refine ⟨hA, (isEMTheory_iff_countable hDC hA.isBase hB).2 fun δ hδ hδc => ?_⟩
  obtain ⟨γ, J, hγ, hZ, hR, rfl, hJ⟩ := h.exists_isRem hA hB (hwf omega isOrd_omega (.refl _))
  obtain ⟨α, hα, hδα, hαc⟩ := exists_countable_isLim hδ hδc
  obtain ⟨β, I, hβ, hZ', hR', hT, hI⟩ := hR.exists_stretch hγ hA.isBase hZ (hJ ▸ Subset.refl _) hα
    (fun a ha h' => not_isOrd_of_mem_Rl (hA.1 a ha) (hα.1.mem h')) (hwf α hα.1 hαc)
  obtain ⟨X, hXI, hX⟩ := exists_subset_ot (hR'.isOrd_mem hβ) hδ (hI ▸ hδα)
  exact hX ▸ hT ▸ hR'.exists_isEM hβ hA.isBase hZ' hXI

end Larson2012
