module

public import Larson2012.Factoring.Factoring

/-!
# Increasing `ω`-sequences of Woodin cardinals

The basic properties of a sequence `d` with `IsWoodinSeq d` and of its supremum `λ = supSeq d`,
which is a strong limit cardinal of cofinality `ω`, and the existence of such sequences below a
limit of Woodin cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d i l α β δ : V}

theorem mem_supSeq_iff (hd : IsWoodinSeq d) :
    β ∈ supSeq d ↔ ∃ i, i ∈ (omega : V) ∧ β ∈ app d i := by
  rw [supSeq, mem_sUnion]
  refine ⟨fun ⟨y, hy, h1⟩ => ?_, fun ⟨i, hi, h1⟩ => ⟨_, hd.1.app_mem hi, h1⟩⟩
  obtain ⟨i, hi⟩ := mem_ran.1 hy
  obtain ⟨j, hj, h2⟩ := hd.1.mem_iff.1 hi
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
  exact ⟨i, hj, h1⟩

theorem isInacc_woodinSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) : IsInacc (app d i) :=
  (hd.2.1 i hi).1

theorem isLim_woodinSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) : IsLim (app d i) :=
  (isInacc_woodinSeq hd hi).1.1

theorem isOrd_woodinSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) : IsOrd (app d i) :=
  (isLim_woodinSeq hd hi).1

theorem isOrd_supSeq (hd : IsWoodinSeq d) : IsOrd (supSeq d) := by
  refine isOrd_sUnion fun x hx => ?_
  obtain ⟨i, hi⟩ := mem_ran.1 hx
  obtain ⟨j, hj, h2⟩ := hd.1.mem_iff.1 hi
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
  exact isOrd_woodinSeq hd hj

theorem woodinSeq_mem_supSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) : app d i ∈ supSeq d :=
  (mem_supSeq_iff hd).2 ⟨_, succ_mem_omega hi, hd.2.2 i hi⟩

theorem woodinSeq_subset_supSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) :
    app d i ⊆ supSeq d := fun _ hx => (mem_supSeq_iff hd).2 ⟨i, hi, hx⟩

/-- The sequence is increasing. -/
theorem woodinSeq_mono (hd : IsWoodinSeq d) (hl : l ∈ (omega : V)) :
    ∀ i, i ∈ l → app d i ∈ app d l := by
  refine omega_induction (P := fun l => ∀ i, i ∈ l → app d i ∈ app d l) (by prove_def)
    (fun i hi => (notMem_empty i hi).elim) (fun l hl ih i hi => ?_) hl
  rcases mem_succ.1 hi with h1 | rfl
  · exact (isOrd_woodinSeq hd (succ_mem_omega hl)).trans (ih i h1) (hd.2.2 l hl)
  · exact hd.2.2 i hl

theorem omega_mem_supSeq (hd : IsWoodinSeq d) : omega ∈ supSeq d :=
  (mem_supSeq_iff hd).2 ⟨∅, empty_mem_omega, (isInacc_woodinSeq hd empty_mem_omega).2.1⟩

theorem isLim_supSeq (hd : IsWoodinSeq d) : IsLim (supSeq d) := by
  refine ⟨isOrd_supSeq hd, ⟨_, omega_mem_supSeq hd⟩, fun β hβ => ?_⟩
  obtain ⟨i, hi, h1⟩ := (mem_supSeq_iff hd).1 hβ
  exact (mem_supSeq_iff hd).2 ⟨i, hi, (isLim_woodinSeq hd hi).2.2 β h1⟩

/-- The supremum `λ` of the sequence is a strong limit, in the form `|V_α| < λ` for `α < λ`. -/
theorem sizeLt_Vs_supSeq (hd : IsWoodinSeq d) (hα : α ∈ supSeq d) : SizeLt (Vs α) (supSeq d) := by
  obtain ⟨i, hi, h1⟩ := (mem_supSeq_iff hd).1 hα
  obtain ⟨β, hβ, h2⟩ := (isInacc_woodinSeq hd hi).sizeLt_Vs h1
  exact ⟨β, woodinSeq_subset_supSeq hd hi _ hβ, h2⟩

/-- The conditions on the parameters of the tower `ℚ_{<δ_i}` are met. -/
theorem suits_woodinSeq (hd : IsWoodinSeq d) (hi : i ∈ (omega : V)) :
    Suits (some omega) (app d i) where
  lim := isLim_woodinSeq hd hi
  omega_mem := (isInacc_woodinSeq hd hi).2.1
  size κ hκ := by
    obtain rfl := Option.some.inj hκ
    refine ⟨isReg_omega.isCard, Subset.refl _, fun h1 => ?_⟩
    have h2 := isInacc_woodinSeq hd hi
    refine h2.1.isCard.2 omega h2.2.1 ((leC_of_subset fun z hz => ?_).trans h1)
    exact ord_mem_Vs h2.1.1 hz

/-- Below a limit `δ` of Woodin cardinals there is an increasing `ω`-sequence of Woodin cardinals
above a given ordinal: each term is the least Woodin cardinal above the preceding one. -/
theorem exists_woodinSeq {δ β : V} (hδ : IsOrd δ)
    (hW : ∀ α, α ∈ δ → ∃ γ, α ∈ γ ∧ γ ∈ δ ∧ IsWoodin γ) (hβ : β ∈ δ) :
    ∃ d, IsWoodinSeq d ∧ β ∈ app d ∅ ∧ supSeq d ⊆ δ := by
  let P : V → V → Prop := fun a γ => a ∈ γ ∧ IsWoodin γ
  let N : V → V := fun a => lst (P a)
  have hN : ∀ a, a ∈ δ → a ∈ N a ∧ IsWoodin (N a) ∧ N a ∈ δ := fun a ha => by
    obtain ⟨γ, h1, h2, h3⟩ := hW a ha
    have hγ : IsOrd γ := hδ.mem h2
    have h4 : P a γ := ⟨h1, h3⟩
    obtain ⟨-, h5, -⟩ := lst_spec hγ h4 (by prove_def)
    refine ⟨h5.1, h5.2, ?_⟩
    have h6 : N a ⊆ γ := lst_subset hγ h4 (by prove_def)
    rcases (isOrd_lst (P a)).mem_or_subset hδ with h7 | h7
    · exact h7
    · exact (mem_irrefl γ (h6 _ (h7 _ h2))).elim
  have hNd : DT fun c : Fin 2 → V => (fun _ x : V => N x) (c 0) (c 1) := by prove_def
  let F : V → V := natRec (N β) fun _ x => N x
  have h0 : F ∅ = N β := natRec_empty hNd
  have hs : ∀ n, n ∈ (omega : V) → F (succ n) = N (F n) := fun n hn => natRec_succ hNd hn
  have hF : ∀ n, n ∈ (omega : V) → IsWoodin (F n) ∧ F n ∈ δ := fun n hn => by
    refine omega_induction (P := fun n => IsWoodin (F n) ∧ F n ∈ δ) (by prove_def) ?_ ?_ hn
    · rw [h0]; exact (hN β hβ).2
    · intro n hn ih
      rw [hs n hn]; exact (hN _ ih.2).2
  refine ⟨lam omega F, ⟨isFn_lam _, fun i hi => ?_, fun i hi => ?_⟩, ?_, fun x hx => ?_⟩
  · rw [app_lam hi]; exact (hF i hi).1
  · rw [app_lam hi, app_lam (succ_mem_omega hi), hs i hi]; exact (hN _ (hF i hi).2).1
  · rw [app_lam empty_mem_omega, h0]; exact (hN β hβ).1
  · obtain ⟨y, hy, hx⟩ := mem_sUnion.1 hx
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    obtain ⟨i, hi', h1⟩ := (mem_lam (by prove_def)).1 hi
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact hδ.1 _ (hF _ hi').2 _ hx

end Larson2012
