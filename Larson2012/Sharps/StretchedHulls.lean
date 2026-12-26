module

public import Larson2012.Basic.SetTheory.CorrespondenceClosure
public import Larson2012.Sharps.HullCollapse
public import Larson2012.Sharps.RemarkableModels

/-!
# Hulls with few constants in the models `Γ(S, α)` (Section 7)

Let `x` be a set that is an elementary submodel for the model `L_β(A) = Γ(S, ω)`: the set
`x ∩ L_β(A)` is an elementary submodel of `L_β(A)`, and its elements are those that are definable
from finitely many elements of `A ∩ x` and indiscernibles (`IsTrace`). For another model
`L_{β'}(A) = Γ(S, α)`, let `D` be the hull of the set of the elements of `A ∩ x` and of all
indiscernibles of `L_{β'}(A)` (`traceHull`). A finite sequence of indiscernibles of `L_{β'}(A)`
corresponds to the first indiscernibles of `L_β(A)`. Hence `D` is an elementary submodel of
`L_{β'}(A)` (`IsTrace.mem_Sat_traceHull_iff`), and it has only the elements of `A ∩ x` in common
with `A` (`IsTrace.mem_of_mem_traceHull`).

The transitive collapse of `D` is a level of `L(A')`, where `A'` is the image of `A` under the
collapse of `x` (`IsTrace.exists_collapse`). So the collapse of a countable elementary submodel that
contains `A` and `S` maps `S` to a theory with transitive models `Γ(S', α)` for all `α`, although it
contains only countably many ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A S a c e e' x y β β' I I' φ N N' s ι : V}

/-- The set `x` is an elementary submodel for the model `L_β(A) = Γ(S, ω)` with the increasing
enumeration `φ` of its indiscernibles. -/
structure IsTrace (x A S β I φ : V) : Prop where
  frame : IsFrame A S omega β I φ
  elem : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (x ∩ Lv A β) →
    (s ∈ Sat (x ∩ Lv A β) c ↔ s ∈ Sat (Lv A β) c)
  eq : x ∩ Lv A β = dhull (Lv A β) ((A ∩ x) ∪ I)
  self_mem : A ∈ x

/-- The hull in `L_β(A)` of the elements of `A ∩ x` and of the indiscernibles. -/
noncomputable def traceHull (x A β I : V) : V := dhull (Lv A β) ((A ∩ x) ∪ I)

/-- The identity on `a`, and the pairs of the first `N` indiscernibles in the enumeration `φ` and of
the values of `e`. -/
noncomputable def extR (a N φ e : V) : V := idR a ∪ seqPairs N φ e

theorem extR_mono (h : N ⊆ N') (he : ∀ i, i ∈ N → app e' i = app e i) :
    extR a N φ e ⊆ extR a N' φ e' := fun w hw => by
  rcases mem_union.1 hw with hw | hw
  · exact mem_union.2 (.inl hw)
  · obtain ⟨k, hk, rfl⟩ := mem_seqPairs.1 hw
    exact mem_union.2 (.inr (mem_seqPairs.2 ⟨k, h k hk, by rw [he k hk]⟩))

namespace IsFrame

variable (h : IsFrame A S omega β I φ)
include h

theorem isIncr (hN : N ∈ (omega : V)) : IsIncr (rst φ N) N I ∧
    ∀ i, i ∈ N → app (rst φ N) i = app φ i :=
  IsIncr.rst_of isOrd_omega ⟨h.2.1, fun i j hj hij =>
    (h.2.2.1 i j (isOrd_omega.1 _ hj _ hij) hj).1 hij⟩ (.inl hN)

theorem isLim_ot : IsLim (ot I) := by
  rw [h.ot_eq fun _ ha => isOrd_of_mem_omega ha, ot_of_isOrd isOrd_omega]; exact isLim_omega

end IsFrame

/-- The generators of the hull are elements of the model. -/
theorem IsEM.gens_subset (h : IsEM A S β I) : (A ∩ x) ∪ I ⊆ Lv A β := fun z hz =>
  (mem_union.1 hz).elim (fun hz => isTrans_Lv A β _ (self_mem_Lv A β) z (mem_inter.1 hz).1)
    fun hz => ord_subset_Lv A h.isOrd z (h.subset z hz)

theorem IsFrame.extR_subset (h : IsFrame A S omega β I φ) (hN : N ∈ (omega : V))
    (he : IsIncr e N I') : extR a N φ e ⊆ prod (a ∪ I) (a ∪ I') := fun w hw => by
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨u, v, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨hu, rfl⟩ := opair_mem_idR.1 hw
    exact opair_mem_prod.2 ⟨mem_union.2 (.inl hu), mem_union.2 (.inl hu)⟩
  · obtain ⟨k, hk, rfl⟩ := mem_seqPairs.1 hw
    exact opair_mem_prod.2 ⟨mem_union.2 (.inr (h.2.1.app_mem (mem_omega_subset hN _ hk))),
      mem_union.2 (.inr (he.1.app_mem hk))⟩

/-- The correspondence of two models that is given by the first indiscernibles of the first one and
the values of `e`. -/
theorem IsFrame.cor_extR (h : IsFrame A S omega β I φ) (h' : IsEM A S β' I')
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V))
    (he : IsIncr e N I') : Cor (Lv A β) (Lv A β') (extR (A ∩ x) N φ e) := by
  obtain ⟨h1, h2⟩ := h.isIncr hN
  have h3 := h.1.cor h' hA (seqPairs_subset h1 he)
    (presMem_seqPairs (isOrd_of_mem_omega hN) h1 he)
  refine h3.mono fun w hw => ?_
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨u, v, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨hu, rfl⟩ := opair_mem_idR.1 hw
    exact mem_union.2 (.inl (opair_mem_idR.2 ⟨(mem_inter.1 hu).1, rfl⟩))
  · obtain ⟨k, hk, rfl⟩ := mem_seqPairs.1 hw
    exact mem_union.2 (.inr (mem_seqPairs.2 ⟨k, hk, by rw [h2 k hk]⟩))

/-- The entries of a finite sequence of the hull belong to the hull. -/
theorem mem_FinSeq_dhull {M T : V} (hZ : IsZFs M) (hT : T ⊆ M) (hs : s ∈ FinSeq M)
    (h : s ∈ dhull M T) : s ∈ FinSeq (dhull M T) := by
  have := hZ.isZF
  obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
  refine mem_FinSeq_of_isFunc hd (hs'.isFn.isFunc fun i hi => ?_)
  have h1 := omega_subset_dhull hZ hT _ (mem_omega_subset hd _ hi)
  let s' : setSub M := ⟨s, dhull_subset _ h⟩
  let i' : setSub M := ⟨i, dhull_subset _ h1⟩
  have h2 := mem_dhull_of_up hT (P := fun _ v => v 2 = app (v 0) (v 1)) (by prove_up)
    (v := ![s', i']) (fun j => by fin_cases j <;> [exact h; exact h1]) (x := app s' i')
    fun z => Iff.rfl
  rwa [show ((app s' i' : setSub M) : V) = app s i from (setEmb hZ.1).map_app s' i'] at h2

/-- An empty sequence is increasing. -/
theorem isIncr_empty (X : V) : IsIncr (∅ : V) ∅ X :=
  ⟨⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩,
    fun _ j hj => (notMem_empty j hj).elim⟩

namespace IsTrace

variable (h : IsTrace x A S β I φ) (h' : IsEM A S β' I') (hA : ∀ a, a ∈ A → a ∉ (omega : V))
include h h' hA

/-- Every element of the hull in the second model corresponds to an element of `x`. -/
theorem exists_left (hy : y ∈ traceHull x A β' I') : ∃ N e y₁, N ∈ (omega : V) ∧ IsIncr e N I' ∧
    y₁ ∈ x ∧ opair y₁ y ∈ corCl (Lv A β) (Lv A β') (extR (A ∩ x) N φ e) := by
  obtain ⟨d, s, hd, hs, hy⟩ := mem_dhull.1 hy
  have hax : ∀ a, a ∈ A ∩ x → a ∉ (omega : V) := fun a ha => hA a (mem_inter.1 ha).1
  obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hax h'.isOrd_mem hs
  obtain ⟨h1, h2⟩ := h.frame.isIncr hN
  have hC := h.frame.cor_extR (x := x) h' hA hN he
  obtain ⟨q, hq, h3, h4⟩ := exists_interp_eq (ρ := extR (A ∩ x) N φ e) (e := φ) (e' := e) hax
    (fun w hw => mem_union.2 (.inl hw)) hN
    (fun n hn => mem_union.2 (.inr (opair_mem_seqPairs hn))) hp
  obtain ⟨y₁, h5, h6⟩ := exists_preimage_of_defBy hC hd hq (h4.symm ▸ hy)
  refine ⟨N, e, y₁, hN, he, ?_, h6⟩
  have h7 : y₁ ∈ x ∩ Lv A β := h.eq ▸ mem_dhull.2 ⟨d, _, hd,
    fsq_mem_FinSeq (h.frame.extR_subset hN he) hq, h5⟩
  exact (mem_inter.1 h7).1

/-- Every element of `x` in the first model corresponds to an element of the hull in the second
model, for a sequence of indiscernibles that extends a given one. -/
theorem exists_right (hl : IsLim (ot I')) (hy : y ∈ x ∩ Lv A β) (hN : N ∈ (omega : V))
    (he : IsIncr e N I') : ∃ N' e' y', N' ∈ (omega : V) ∧ IsIncr e' N' I' ∧
      extR (A ∩ x) N φ e ⊆ extR (A ∩ x) N' φ e' ∧ y' ∈ traceHull x A β' I' ∧
        opair y y' ∈ corCl (Lv A β) (Lv A β') (extR (A ∩ x) N' φ e') := by
  rw [h.eq] at hy
  obtain ⟨d, s, hd, hs, hy⟩ := mem_dhull.1 hy
  have hax : ∀ a, a ∈ A ∩ x → a ∉ (omega : V) := fun a ha => hA a (mem_inter.1 ha).1
  have hIO := h.frame.1.isOrd_mem
  obtain ⟨M, f, p, hM, hf, hp, rfl⟩ := exists_interp hax hIO hs
  -- the indiscernibles in the definition are among the first `k`
  obtain ⟨ι, hι, h1⟩ := hf.exists_above hIO h.frame.isLim_ot hM
  obtain ⟨k, hk, rfl⟩ := h.frame.2.2.2 ι hι
  have h2 : ∀ i, i ∈ M → ∃ j, j ∈ k ∧ app φ j = app f i := fun i hi => by
    obtain ⟨j, hj, h3⟩ := h.frame.2.2.2 _ (hf.1.app_mem hi)
    exact ⟨j, (h.frame.2.2.1 j k hj hk).2 (h3 ▸ h1 i hi), h3⟩
  obtain ⟨K, hK, hNK, hkK⟩ : ∃ K, K ∈ (omega : V) ∧ N ⊆ K ∧ k ⊆ K := by
    rcases (isOrd_of_mem_omega hN).mem_or_subset (isOrd_of_mem_omega hk) with h3 | h3
    · exact ⟨k, hk, (isOrd_of_mem_omega hk).1 _ h3, Subset.refl _⟩
    · exact ⟨N, hN, Subset.refl _, h3⟩
  obtain ⟨e', he', hee⟩ := he.exists_extend h'.isOrd_mem hl hN hK hNK
  have hC := h.frame.cor_extR (x := x) h' hA hK he'
  have hs' : interp f p ∈ FinSeq ((A ∩ x) ∪ repl k (app φ)) := by
    obtain ⟨hdp, hp'⟩ := mem_FinSeq_dom hp
    refine mem_FinSeq_of_isFunc hdp ((isFn_interp f p).isFunc fun i hi => ?_)
    rcases mem_union.1 (hp'.app_mem hi) with h3 | h3
    · rw [app_interp_real hi (hax _ h3)]; exact mem_union.2 (.inl h3)
    · rw [app_interp_omega hi (mem_omega_subset hM _ h3)]
      obtain ⟨j, hj, h4⟩ := h2 _ h3
      exact mem_union.2 (.inr ((mem_repl (by prove_def)).2 ⟨j, hj, h4.symm⟩))
  obtain ⟨q, hq, h3⟩ := exists_fsq_eq (ρ := extR (A ∩ x) K φ e') (fun a ha => by
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, mem_union.2 (.inl (opair_mem_idR.2 ⟨ha, rfl⟩))⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_repl (by prove_def)).1 ha
      exact ⟨_, mem_union.2 (.inr (opair_mem_seqPairs (hkK _ hj)))⟩) hs'
  obtain ⟨y', h4, h5⟩ := hC.exists_image hd hq (h3.symm ▸ hy)
  exact ⟨K, e', y', hK, he', extR_mono hNK hee,
    mem_dhull.2 ⟨d, _, hd, snq_mem_FinSeq (h.frame.extR_subset hK he') hq, h4⟩, h5⟩

/-- **The hull is an elementary submodel** of the second model. -/
theorem mem_Sat_traceHull_iff (hl : IsLim (ot I')) : ∀ c, c ∈ Vs (omega : V) →
    ∀ s, s ∈ FinSeq (traceHull x A β' I') →
      (s ∈ Sat (traceHull x A β' I') c ↔ s ∈ Sat (Lv A β') c) := by
  refine mem_Sat_iff_of_witness dhull_subset fun c hc s hs ⟨y, hy, hy'⟩ => ?_
  have hZ := h.frame.1.isZF
  have hZ' := h'.isZF
  have hsM := FinSeq_mono dhull_subset _ hs
  obtain ⟨N, e, s₁, hN, he, hs₁, h1⟩ := h.exists_left h' hA
    (FinSeq_subset_dhull hZ' h'.gens_subset _ hs)
  have hC := h.frame.cor_extR (x := x) h' hA hN he
  obtain ⟨q, hq, rfl, rfl⟩ := exists_pairs_of_mem_corCl hC hZ hZ' hsM h1
  have hC' := hC.corCl
  -- the first model has a solution for the corresponding sequence
  have h2 : fsq q ∉ Sat (Lv A β) (cAll c) := fun h2 => hy'
    ((mem_Sat_cAll hsM).1 ((hC'.2 _ (cAll_mem hc) q hq).1 h2) y hy)
  have hsx : fsq q ∈ FinSeq (x ∩ Lv A β) := by
    have hq1 := fsq_mem_FinSeq hC'.1 hq
    have h3 : fsq q ∈ x ∩ Lv A β := mem_inter.2 ⟨hs₁, hC'.fst_mem h1⟩
    rw [h.eq] at h3 ⊢
    exact mem_FinSeq_dhull hZ h.frame.1.gens_subset hq1 h3
  rw [← h.elem _ (cAll_mem hc) _ hsx, mem_Sat_cAll hsx] at h2
  push Not at h2
  obtain ⟨y₁, hy₁, h3⟩ := h2
  rw [h.elem _ hc _ (snoc_mem_FinSeq hsx hy₁)] at h3
  obtain ⟨N', e', y', hN', he', hee, hyD, h4⟩ := h.exists_right h' hA hl hy₁ hN he
  have hD := h.frame.cor_extR (x := x) h' hA hN' he'
  have h5 := (hD.corCl.2 c hc _ (snoc_mem_FinSeq (FinSeq_mono (corCl_mono_rel hee) _ hq) h4)).2
  rw [fsq_snoc_pair hD.corCl.1 (FinSeq_mono (corCl_mono_rel hee) _ hq) h4,
    snq_snoc_pair hD.corCl.1 (FinSeq_mono (corCl_mono_rel hee) _ hq) h4] at h5
  exact ⟨y', hyD, fun h6 => h3 (h5 h6)⟩

/-- The correspondence of the hulls is a part of a correspondence that is the identity on `A`. -/
theorem exists_cor (hN : N ∈ (omega : V)) (he : IsIncr e N I') : ∃ ρ,
    Cor (Lv A β) (Lv A β') ρ ∧ idR A ⊆ ρ ∧ extR (A ∩ x) N φ e ⊆ ρ := by
  obtain ⟨h3, h4⟩ := h.frame.isIncr hN
  refine ⟨_, h.frame.1.cor h' hA (seqPairs_subset h3 he)
    (presMem_seqPairs (isOrd_of_mem_omega hN) h3 he), fun w hw => mem_union.2 (.inl hw),
      fun w hw => ?_⟩
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨u, v, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨hu, rfl⟩ := opair_mem_idR.1 hw
    exact mem_union.2 (.inl (opair_mem_idR.2 ⟨(mem_inter.1 hu).1, rfl⟩))
  · obtain ⟨k, hk, rfl⟩ := mem_seqPairs.1 hw
    exact mem_union.2 (.inr (mem_seqPairs.2 ⟨k, hk, by rw [h4 k hk]⟩))

/-- **The hull has no new elements of `A`.** -/
theorem mem_of_mem_traceHull (hy : y ∈ traceHull x A β' I') (hyA : y ∈ A) : y ∈ x := by
  obtain ⟨N, e, y₁, hN, he, hy₁, h1⟩ := h.exists_left h' hA hy
  obtain ⟨ρ, hC, h2, h3⟩ := h.exists_cor h' hA hN he
  have h5 := hC.subset_corCl _ (h2 _ (opair_mem_idR.2 ⟨hyA, rfl⟩))
  rwa [(hC.corCl.eq_iff h5 (corCl_mono_rel h3 _ h1)).2 rfl]

/-- The set `A` belongs to the hull. -/
theorem self_mem_traceHull (hB : IsBase A) (hl : IsLim (ot I')) : A ∈ traceHull x A β' I' := by
  obtain ⟨N, e, y, hN, he, -, hy, h1⟩ := h.exists_right h' hA hl
    (mem_inter.2 ⟨h.self_mem, self_mem_Lv A β⟩) empty_mem_omega (isIncr_empty I')
  obtain ⟨ρ, hC, h2, h3⟩ := h.exists_cor h' hA hN he
  obtain ⟨c, p, hc, hp, h4⟩ := hB.defn
  obtain ⟨q, hq, h5, h6⟩ := exists_diag hp
  have h7 : opair A A ∈ corCl (Lv A β) (Lv A β') ρ := opair_mem_corCl.2 ⟨c, q, hc,
    FinSeq_mono h2 _ hq, h5.symm ▸ h4 β h.frame.1.isOrd h.frame.1.isZF,
      h6.symm ▸ h4 β' h'.isOrd h'.isZF⟩
  exact (hC.corCl.eq_iff h7 (corCl_mono_rel h3 _ h1)).1 rfl ▸ hy

/-- On the elements of `A`, the hereditarily finite sets and `A`, the collapse of the hull is the
collapse of `x`. -/
theorem col_traceHull (hB : IsBase A) (hl : IsLim (ot I'))
    (hy : y ∈ A ∨ y ∈ Vs (omega : V) ∨ y = A) (hyx : y ∈ x) :
    y ∈ traceHull x A β' I' ∧ col (traceHull x A β' I') y = col x y := by
  have hZ' := h'.isZF
  have hAH := h.self_mem_traceHull h' hA hB hl
  have h1 : ∀ z, z ∈ A ∨ z ∈ Vs (omega : V) ∨ z = A → (z ∈ traceHull x A β' I' ↔ z ∈ x) := by
    rintro z (hz | hz | rfl)
    · exact ⟨fun h1 => h.mem_of_mem_traceHull h' hA h1 hz, fun h1 =>
        subset_dhull h'.gens_subset _ (mem_union.2 (.inl (mem_inter.2 ⟨hz, h1⟩)))⟩
    · refine iff_of_true (Vs_omega_subset_dhull hZ' h'.gens_subset _ hz) (mem_inter.1
        (h.eq ▸ ?_ : z ∈ x ∩ Lv A β)).1
      exact Vs_omega_subset_dhull h.frame.1.isZF h.frame.1.gens_subset _ hz
    · exact iff_of_true hAH h.self_mem
  obtain ⟨T, hT⟩ : ∃ T : V, ∀ z, z ∈ T ↔ z ∈ A ∨ z ∈ Vs (omega : V) ∨ z = A :=
    ⟨A ∪ (Vs omega ∪ upair A A), fun z => by simp⟩
  have h2 : ∀ z, z ∈ T → ∀ w, w ∈ z → w ∈ T := fun z hz w hw => by
    rw [hT] at hz ⊢
    rcases hz with hz | hz | rfl
    · exact (hB.elem z hz w hw).imp_right .inl
    · exact .inr (.inl (isTrans_Vs isOrd_omega z hz w hw))
    · exact .inl hw
  exact ⟨(h1 y hy).2 hyx, col_congr (fun z hz _ w hw _ => h2 z hz w hw)
    (fun z hz => h1 z ((hT z).1 hz)) (fun z hz _ w hw _ => h2 z hz w hw) ((hT y).2 hy)
      ((h1 y hy).2 hyx)⟩

/-- **The collapse of the hull is a level of `L(A')`**, where `A'` is the image of `A` under the
collapse of `x`. There is an elementary correspondence `ρ` between the second model and this level
whose domain is the hull and whose range is the level. On the elements of `A` it is the collapse of
`x`. -/
theorem exists_collapse (hB : IsBase A) (hl : IsLim (ot I')) : ∃ γ ρ, IsOrd γ ∧
    IsZFs (Lv (col x A) γ) ∧ Cor (Lv A β') (Lv (col x A) γ) ρ ∧
      (∀ z, z ∈ traceHull x A β' I' → ∃ y, opair z y ∈ ρ) ∧
      (∀ y, y ∈ Lv (col x A) γ → ∃ z, z ∈ traceHull x A β' I' ∧ opair z y ∈ ρ) ∧
        ∀ z, z ∈ A ∨ z ∈ Vs (omega : V) ∨ z = A → z ∈ x → opair z (col x z) ∈ ρ := by
  have hZ := h'.isZF
  have hAH := h.self_mem_traceHull h' hA hB hl
  have hcol := fun z => h.col_traceHull h' hA hB hl (y := z)
  have hel := h.mem_Sat_traceHull_iff h' hA hl
  have hS := h'.gens_subset (x := x)
  obtain ⟨H, hH⟩ : ∃ H, H = traceHull x A β' I' := ⟨_, rfl⟩
  rw [← hH] at hAH hcol hel ⊢
  have hHM : H ⊆ Lv A β' := hH ▸ dhull_subset
  obtain ⟨hN, hC⟩ := cor_col (H := H) (isTrans_Lv A β') hHM (hH ▸ empty_mem_dhull hZ hS) hel
  have hρ : ∀ {x y : V}, opair x y ∈ repl H (fun x => opair x (col H x)) ↔ x ∈ H ∧ y = col H x :=
    fun {x y} => by
      rw [mem_repl (by prove_def)]
      constructor
      · rintro ⟨z, hz, h1⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact ⟨hz, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have honto : ∀ y, y ∈ repl H (col H) →
      ∃ x, x ∈ H ∧ opair x y ∈ repl H fun x => opair x (col H x) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
    exact ⟨x, hx, hρ.2 ⟨hx, rfl⟩⟩
  have hωH : Vs omega ⊆ H := hH ▸ Vs_omega_subset_dhull hZ hS
  -- the collapse is a model of ZF
  have hNZ : IsZFs (repl H (col H)) := by
    refine isZFs_of_local hN ?_ fun s hs => ?_
    · have h1 := mem_repl_of_mem (F := col H) (hH ▸ omega_mem_dhull hZ hS : omega ∈ H)
        (by prove_def)
      rwa [col_eq_self (isTrans_Vs isOrd_omega) hωH fun z hz => mem_Vs_omega_of_mem_omega hz] at h1
    · obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
      obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun i x =>
        opair x (app s i) ∈ repl H fun x => opair x (col H x)) hd fun i hi =>
          let ⟨x, _, hx⟩ := honto _ (hs'.app_mem hi); ⟨x, hx⟩
      obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s) fun i => opair (app g i) (app s i) := ⟨_, rfl⟩
      have h1 : dom q = dom s := hq ▸ (isFn_lam _).dom_eq
      have h2 : ∀ i, i ∈ dom s → app q i = opair (app g i) (app s i) := fun i hi =>
        hq ▸ app_lam hi
      refine ⟨Lv A β', _, q, hZ, hC, mem_FinSeq_of_isFunc hd
        ((hq ▸ isFn_lam _ : IsFn q (dom s)).isFunc fun i hi => h2 i hi ▸ hg i hi),
          (h1 ▸ isFn_snq q).ext hs'.isFn fun i hi => ?_⟩
      rw [app_snq_of_mem (h1.symm ▸ hi), h2 i hi, psnd_opair]
  -- the collapse satisfies `V = L(A')`
  have := hZ.isZF
  have := hNZ.isZF
  have hfA : opair A (col x A) ∈ repl H fun x => opair x (col H x) :=
    hρ.2 ⟨hAH, (hcol A (.inr (.inr rfl)) h.self_mem).2.symm⟩
  have hAN : col x A ∈ repl H (col H) := hC.snd_mem hfA
  obtain ⟨h1, h2⟩ := eq_Lv_of_forall_inL hNZ hAN fun y => by
    obtain ⟨w, -, hw⟩ := honto y y.2
    exact (hC.up_iff (n := 2) (P := fun _ c => InL (c 0) (c 1)) (by prove_up)
      (c := ![⟨A, self_mem_Lv A β'⟩, ⟨w, hC.fst_mem hw⟩]) (c' := ![⟨col x A, hAN⟩, y]) fun i => by
        fin_cases i <;> [exact hfA; exact hw]).1 (hZ.inL h'.isOrd (self_mem_Lv A β') _)
  exact ⟨_, _, h1, h2 ▸ hNZ, h2 ▸ hC, fun z hz => ⟨_, hρ.2 ⟨hz, rfl⟩⟩,
    fun y hy => honto y (h2.symm ▸ hy), fun z hz hzx =>
      hρ.2 ⟨(hcol z hz hzx).1, (hcol z hz hzx).2.symm⟩⟩

end IsTrace

end Larson2012
