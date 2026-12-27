module

public import Larson2012.Sharps.HomogeneousSets
public import Larson2012.External.Presat.NormalMeasure
public import Larson2012.CompletelyJonsson.ElementaryTraces

/-!
# Indiscernibles from a normal measure (Section 7)

Let `U` be a normal measure on `κ`. For a relation `R_0` between the elements of a set `E` of
cardinality less than `κ` and the finite sequences from `κ`, let `R_{k+1}(x, s)` say that
`R_k(x, s ⌢ ξ)` holds for almost all `ξ`. By the normality of `U` there is a set `X ∈ U` that is
homogeneous for this sequence (`IsMeasOn.exists_homog`). If `A ∈ V_κ` and `R_0` is the satisfaction
relation of `L_κ(A)`, then `X` consists of remarkable indiscernibles for `L_κ(A)`
(`IsMeasOn.exists_isRem`). If `A` has the properties `IsBase`, then their theory has models
`Γ(B, α)` for all ordinals `α` (`IsMeasOn.exists_isEMTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Unbounded subsets of a regular cardinal -/

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A E R R₀ U X γ κ s x δ : V}

/-- The order type of an unbounded subset of a regular cardinal `κ` is `κ`. -/
theorem ot_eq_of_isReg (hκ : IsReg κ) (hX : X ⊆ κ) (hu : ∀ ξ, ξ ∈ κ → ∃ ι, ι ∈ X ∧ ξ ∈ ι) :
    ot X = κ := by
  have hκO := hκ.1.1
  have hXO : ∀ a, a ∈ X → IsOrd a := fun a ha => hκO.mem (hX a ha)
  have hO : IsOrd (ot X) := isOrd_ot hXO
  rcases (hO.subset_iff hκO).1 (ot_subset_ord hκO hX) with h | h
  · obtain ⟨e, he, h1⟩ := exists_isIncr hXO hO (Subset.refl _)
    obtain ⟨β, hβ, h2⟩ := hκ.2 _ h e (he.mono hX).1
    obtain ⟨ι, hι, h3⟩ := hu β hβ
    have h4 := col_mem_ot hι
    have h5 : app e (col X ι) = ι := col_inj_ot hXO (he.1.app_mem h4) hι (h1 _ h4)
    exact (mem_asymm h3 (h5 ▸ h2 _ h4)).elim
  · exact h

/-- Every countable ordinal is below every uncountable cardinal. -/
theorem subset_of_leC_omega (hκ : IsCard κ) (hω : omega ∈ κ) (hδ : IsOrd δ) (h : δ ≼ᶜ omega) :
    δ ⊆ κ := by
  rcases hκ.1.mem_or_subset hδ with h1 | h1
  · exact (hκ.2 _ hω ((leC_of_subset (hδ.1 _ h1)).trans h)).elim
  · exact h1

/-! ### The relations `R_k` -/

/-- The relation that holds of `x` and `s` if `R` holds of `x` and `s ⌢ ξ` for almost all `ξ`. -/
noncomputable def aeRel (E U κ R : V) : V := sep (prod E (FinSeq κ)) fun w =>
  sep κ (fun ξ => opair (pfst w) (snoc (psnd w) ξ) ∈ R) ∈ U

@[defn] protected theorem DT.aeRel {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => aeRel (f c) (g c) (h c) (k c) := by
  unfold Larson2012.aeRel; prove_def

theorem opair_mem_aeRel (hx : x ∈ E) (hs : s ∈ FinSeq κ) :
    opair x s ∈ aeRel E U κ R ↔ sep κ (fun ξ => opair x (snoc s ξ) ∈ R) ∈ U := by
  rw [aeRel, mem_sep (by prove_def), pfst_opair, psnd_opair,
    and_iff_right (opair_mem_prod.2 ⟨hx, hs⟩)]

/-- A cardinal with a nonprincipal ultrafilter for which every regressive function is constant on a
set of the ultrafilter is uncountable. If the elements of `κ` are natural numbers, then the function
with `ξ + 1 ↦ ξ` and `0 ↦ κ` is regressive on `κ ∖ {0}`, and it takes each value at most once. -/
theorem IsComplUF.omega_mem_of_regressive (hU : IsComplUF U κ κ) (hκ : IsCard κ)
    (hu : ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U)
    (hn : ∀ f, IsFn f κ → (sep κ fun ξ => app f ξ ∈ ξ) ∈ U →
      ∃ γ, (sep κ fun ξ => app f ξ = γ) ∈ U) : omega ∈ κ := by
  have h0 : ∀ T, T ∈ U → ¬ ∀ ξ η, ξ ∈ T → η ∈ T → ξ = η := fun T hT h => by
    by_cases h1 : ∃ ξ, ξ ∈ T
    · obtain ⟨ξ, hξ⟩ := h1
      refine hu ξ (hU.subset _ hT _ hξ) ?_
      rwa [show upair ξ ξ = T from ext fun η => by
        rw [mem_upair, or_self]; exact ⟨fun h2 => h2 ▸ hξ, fun h2 => h η ξ h2 hξ⟩]
    · push Not at h1
      exact hU.empty_notMem ((eq_empty_iff.2 h1) ▸ hT)
  refine (isOrd_omega.mem_or_subset hκ.1).resolve_right fun hκω => ?_
  obtain ⟨f, hf, h1⟩ := exists_fn_of_unique (R := fun ξ y => ξ = succ y ∨ ξ = ∅ ∧ y = κ) κ
    (fun ξ hξ => (omega_cases (hκω ξ hξ)).elim (fun h => ⟨κ, .inr ⟨h, rfl⟩⟩)
      fun ⟨j, _, h⟩ => ⟨j, .inl h⟩) fun ξ _ y z hy hz => by
      have h : ∀ a, (∅ : V) ≠ succ a := fun a ha => notMem_empty a (ha ▸ mem_succ.2 (.inr rfl))
      rcases hy with rfl | ⟨rfl, rfl⟩ <;> rcases hz with hz | ⟨hz, rfl⟩
      exacts [succ_inj hz, (h _ hz.symm).elim, (h _ hz).elim, rfl]
  have h2 : (sep κ fun ξ => app f ξ ∈ ξ) ∈ U := by
    refine (hU.ultra _ fun ξ hξ => ((mem_sep (by prove_def)).1 hξ).1).resolve_right fun h =>
      h0 _ h ?_
    have h3 : ∀ ξ, ξ ∈ κ \ sep κ (fun ξ => app f ξ ∈ ξ) → ξ = ∅ := fun ξ hξ => by
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hξ
      refine ((h1 ξ h4).resolve_left fun h6 => h5 ((mem_sep (by prove_def)).2 ⟨h4, ?_⟩)).1
      exact (congrArg (app f ξ ∈ ·) h6).mpr (mem_succ.2 (.inr rfl))
    exact fun ξ η hξ hη => (h3 ξ hξ).trans (h3 η hη).symm
  obtain ⟨γ, h3⟩ := hn f hf h2
  refine h0 _ h3 fun ξ η hξ hη => ?_
  obtain ⟨h4, h5⟩ := (mem_sep (by prove_def)).1 hξ
  obtain ⟨h6, h7⟩ := (mem_sep (by prove_def)).1 hη
  have h8 : succ κ ∉ κ := fun h => mem_irrefl κ (hκ.1.1 _ h _ (mem_succ.2 (.inr rfl)))
  rcases h1 ξ h4 with h | ⟨h, h'⟩ <;> rcases h1 η h6 with h9 | ⟨h9, h9'⟩
  · exact h.trans (by rw [h9, h5, h7])
  · exact (h8 (h.trans (by rw [h5, ← h7, h9']) ▸ h4)).elim
  · exact (h8 (h9.trans (by rw [h7, ← h5, h']) ▸ h6)).elim
  · rw [h, h9]

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {A E R R₀ U X γ κ s x δ : V}

/-- **Homogeneous sets for a normal measure.** For each relation `R_0` between elements of a set `E`
of cardinality less than `κ` and finite sequences from `κ`, there is a sequence `R` of relations
that begins with `R_0` and has a homogeneous set `X ∈ U`. For each `x ∈ E` and each finite sequence
`s`, almost all `ξ` have the property that `R_k(x, s ⌢ ξ)` holds if and only if `R_{k+1}(x, s)`
holds, and the diagonal intersection of these sets belongs to `U`. -/
theorem IsMeasOn.exists_homog (hU : IsMeasOn U κ) (hN : IsNormalOn U κ) (hE : SizeLt E κ) (R₀ : V) :
    ∃ R X, X ∈ U ∧ X ⊆ κ ∧ app R ∅ = R₀ ∧ IsHomog E R X := by
  have hκO := hU.card.1
  obtain ⟨R, hR0, hRs⟩ : ∃ R, app R ∅ = R₀ ∧ ∀ k, k ∈ (omega : V) →
      app R (succ k) = aeRel E U κ (app R k) := by
    refine ⟨lam omega fun k => natRec R₀ (fun _ r => aeRel E U κ r) k, ?_, fun k hk => ?_⟩
    · rw [app_lam empty_mem_omega (.natRec (by prove_def) (by prove_def) (by prove_def)),
        natRec_empty (by prove_def)]
    · rw [app_lam (succ_mem_omega hk) (.natRec (by prove_def) (by prove_def) (by prove_def)),
        app_lam hk (.natRec (by prove_def) (by prove_def) (by prove_def)),
        natRec_succ (H := fun _ r => aeRel E U κ r) (by prove_def) hk]
  -- the sets for one number `k`
  have h1 : ∀ k, k ∈ (omega : V) → sep κ (fun ξ => ∀ s x, s ∈ FinSeq ξ → x ∈ E →
      (opair x (snoc s ξ) ∈ app R k ↔ opair x s ∈ app R (succ k))) ∈ U := fun k hk => by
    have h2 := hU.ae_diag hN (R := fun s ξ => s ∈ FinSeq κ → ∀ x, x ∈ E →
      (opair x (snoc s ξ) ∈ app R k ↔ opair x s ∈ app R (succ k))) fun s _ => by
        by_cases hs : s ∈ FinSeq κ
        · refine hU.compl.ae_mono (hU.compl.ball hE (R := fun x ξ =>
            (opair x (snoc s ξ) ∈ app R k ↔ opair x s ∈ app R (succ k))) fun x hx => ?_)
              fun ξ _ h _ => h
          rw [hRs k hk]
          by_cases h3 : opair x s ∈ aeRel E U κ (app R k)
          · exact hU.compl.ae_mono ((opair_mem_aeRel hx hs).1 h3) fun ξ _ h => iff_of_true h h3
          · refine hU.compl.ae_mono ((hU.compl.ae_or_not
              (fun ξ => opair x (snoc s ξ) ∈ app R k)).resolve_left
              fun h => h3 ((opair_mem_aeRel hx hs).2 h)) fun ξ _ h => iff_of_false h h3
        · exact hU.compl.ae_of_forall fun ξ _ h => (hs h).elim
    refine hU.compl.ae_mono (hU.compl.ae_and hU.omega_subset h2 (hU.ae_isInacc hN))
      fun ξ hξ h s x hs hx => h.1 s ?_ (FinSeq_mono (hκO.1 _ hξ) _ hs) x hx
    exact FinSeq_subset_Vs h.2.1.1 _ (FinSeq_mono (fun z hz => ord_mem_Vs h.2.1.1 hz) _ hs)
  have h2 := hU.compl.ball (I := omega) ⟨omega, hU.omega_mem, .refl _⟩ h1
  exact ⟨R, _, h2, fun ξ hξ => ((mem_sep (by prove_def)).1 hξ).1, hR0, fun k ξ s x hk hξ =>
    ((mem_sep (by prove_def)).1 hξ).2 k hk s x⟩

/-- **Remarkable indiscernibles from a normal measure.** If `U` is a normal measure on `κ` and
`A ∈ V_κ`, then a set in `U` consists of remarkable indiscernibles for `L_κ(A)`. -/
theorem IsMeasOn.exists_isRem (hU : IsMeasOn U κ) (hN : IsNormalOn U κ) (hA : A ∈ Vs κ)
    (hAω : ∀ a, a ∈ A → a ∉ (omega : V)) : ∃ X, X ∈ U ∧ IsRem A κ X ∧ ot X = κ := by
  have hκO := hU.card.1
  have hE : SizeLt (sentences A) κ := hU.isInacc.sizeLt_of_mem (prod_mem_Vs hU.isLim
    (Vs_mem_Vs hU.isLim hU.omega_mem) (FinSeq_mem_Vs hU.isLim hU.omega_mem
      (union_mem_Vs hU.isLim hA (ord_mem_Vs hU.isLim hU.omega_mem))))
  obtain ⟨R, X, hX, hXκ, hR0, hR⟩ := hU.exists_homog hN hE (satRel A κ)
  have hu : ∀ ξ, ξ ∈ κ → ∃ ι, ι ∈ X ∧ ξ ∈ ι := fun ξ hξ => by
    have h1 : sep κ (fun ι => ι ∈ X) ∈ U := by
      rwa [show sep κ (fun ι => ι ∈ X) = X from ext fun ι => by
        rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨hXκ _ h, h⟩⟩]
    obtain ⟨ι, -, h2⟩ := hU.compl.exists_of_ae (hU.compl.ae_and hU.omega_subset h1 (hU.ae_gt hξ))
    exact ⟨ι, h2⟩
  exact ⟨X, hX, isRem_of_homog hAω hκO hXκ hu hR hR0, ot_eq_of_isReg hU.isReg hXκ hu⟩

/-- **Existence from a normal measure.** If `U` is a normal measure on `κ`, then for each set
`A ∈ V_κ` with the properties `IsBase`, the theory of the increasing sequences from a set `X ∈ U` of
remarkable indiscernibles for `L_κ(A)` has models `Γ(B, α)` for all ordinals `α`. -/
theorem IsMeasOn.exists_isEMTheory (hU : IsMeasOn U κ) (hN : IsNormalOn U κ) (hA : A ∈ Vs κ)
    (hB : IsBase A) : ∃ X, X ∈ U ∧ IsRem A κ X ∧ IsEMTheory A (emTh A κ X) := by
  obtain ⟨X, h1, h2, h3⟩ := hU.exists_isRem hN hA hB.notMem
  refine ⟨X, h1, h2, h2.isEMTheory hU.card.1 (dc_of_choice V) hB (hU.isInacc.isZFs_Lv hA)
    fun δ hδ hδ' => ?_⟩
  exact h3 ▸ subset_of_leC_omega hU.card hU.omega_mem hδ hδ'

end Larson2012
