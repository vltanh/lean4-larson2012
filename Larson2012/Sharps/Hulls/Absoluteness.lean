module

public import Larson2012.Sharps.Absoluteness
public import Larson2012.Sharps.Hulls.SymmetricSharps

/-!
# Preservation of the sharp of the reals through countable elementary submodels

The modules of this directory prove the conclusion of `sec7_sharp`, that small forcing preserves the
elements of `ℝ^#`, from a weaker hypothesis on the cardinal `α` above the Woodin cardinals: `α` is
inaccessible, and the sets `V_{η+1} ∖ ω`, `η < α`, have theories of remarkable indiscernibles. This
is not the argument of the paper, which uses the generic embedding for the tower `ℙ_{<α}` and its
limit model (`Larson2012.Sharps.Absoluteness`). Here the sharps are compared in the transitive
collapses of countable elementary submodels, which contain only countably many ordinals:

* `GenericIndiscernibles`, `GenericSharps`, `MappedSharps`, `SharpsInExtensions`: a theory of remarkable indiscernibles for `V_{η+1} ∖ ω` gives theories for
  the sets of constants in small extensions.
* `CorrespondenceClosure`, `CorrespondingIndiscernibles`, `StretchedModels`, `CollapsedSharps`: the
  collapse of a countable elementary submodel maps a sharp to a sharp.
* `Reflection`, `SymmetricSharps`: the comparison of `ℝ^#` with the sharp of the symmetric reals.

This module contains the result, `sharp_ext_of_isEMTheory`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d α : V}

/-- If the sets `V_{η+1} ∖ ω`, `η < α`, have theories of remarkable indiscernibles, then `ℝ^#`
exists in the extensions by partial orders of `V_α`. -/
theorem exists_isSharp_Rl_ext (hI : IsInacc α)
    (hE : ∀ η, η ∈ α → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) {ℚ : ForcingNotion V}
    (hP : ℚ.P ∈ Vs α) (hR : ℚ.R ∈ Vs α) (G : Generic ℚ) : ∃ B, IsSharp (Rl G.Ext) B := by
  have hRl : IsRealsOf (Rl G.Ext) := ⟨Subset.refl _, fun _ hx _ => hx⟩
  obtain ⟨B, hB⟩ := exists_isEMTheory_ext hI hE hP hR G
    (mem_Vs_of_subset_Rl (G.isInacc_chk hI hP).1.1 (G.isInacc_chk hI hP).2.1 (Subset.refl _)) hRl.isBase
  exact ⟨B, isSharp_iff.2 ⟨hRl, hB⟩⟩

/-- If the sets `V_{η+1} ∖ ω`, `η < α`, have theories of remarkable indiscernibles, then `ℝ^#`
exists. This is `exists_isSharp_Rl_ext` for a partial order with one element, whose extension adds
no sets. -/
theorem exists_isSharp_Rl_of_isEMTheory [Countable V] (hI : IsInacc α)
    (hE : ∀ η, η ∈ α → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) :
    ∃ B, IsSharp (Rl V) B := by
  have h1 := levyCol_mem_Vs hI.1.1 hI.2.1 (empty_mem_lim hI.1.1)
  obtain ⟨G, hG⟩ := exists_generic (levyCol (∅ : V)) (p := ∅) (empty_mem_colP _)
  obtain ⟨B, hB⟩ := exists_isSharp_Rl_ext hI hE h1.1 h1.2 G
  have h2 : G.chkEmb (upair ∅ ∅) = G.gen := ext fun x => by
    rw [G.mem_gen, G.chkEmb.map_upair, mem_upair, or_self]
    refine ⟨fun hx => ?_, fun ⟨p, hp, hx⟩ => ?_⟩
    · exact ⟨∅, hG, hx⟩
    · obtain rfl : p = ∅ := eq_empty_iff.2 fun z hz => by
        obtain ⟨a, b, -, hb, -⟩ := mem_prod.1 ((mem_fins.1 (mem_colP.1 (G.mem_P hp)).1).1 z hz)
        simp at hb
      exact hx
  have h3 : Function.Surjective G.chkEmb := fun x => by
    obtain ⟨w, rfl⟩ := G.val_surjective x
    exact ⟨ev (upair ∅ ∅) w, by rw [G.chkEmb.map_ev, h2, G.ev_gen]⟩
  obtain ⟨F, hF, -⟩ := exists_inv_of_surjective G.chkEmb h3
  exact ⟨F B, F.isSharp_Rl_of_surjective (fun x => ⟨_, hF x⟩) hB⟩

/-- **The conclusion of `sec7_sharp` from theories of indiscernibles.** Let `α` be an inaccessible
cardinal above the limit `λ` of an increasing sequence of Woodin cardinals, such that the sets
`V_{η+1} ∖ ω`, `η < α`, have theories of remarkable indiscernibles. If `V[H]` is a generic extension
by a partial order of cardinality less than `λ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`.

This hypothesis is weaker than the one of `sec7_sharp` for a completely Jónsson cardinal `α`, which
gives such a theory for every suitable set of constants in `V_α`
(`IsComplJonsson.exists_isEMTheory`). The proof is not the one of the paper: the sharp of the reals
and the sharp of the symmetric reals are compared in the transitive collapses of two countable
elementary submodels `X ≺ Y` of a level of an elementary extension of `V`, where `X` captures the
predense sets of the towers `ℚ_{<δ_i}` (`symSharp_of_isEMTheory`). -/
theorem sharp_ext_of_isEMTheory [Countable V] (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) (hI : IsInacc α)
    (hE : ∀ η, η ∈ α → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P (supSeq d)) (H : Generic ℙ) :
    ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧ ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  have hαO := hI.1.1.1
  refine sharp_ext_of_symSharp hd (exists_isSharp_Rl_of_isEMTheory hI hE)
    (fun {d₁} hd₁ h1 ℚ hQ hR G => ?_) hP H
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hα₁ : supSeq d₁ ∈ α := hd₁.isLim_supSeq.1.1.mem_of_subset_of_mem hαO h1 hα
  have h2 : Vs (app d₁ ∅) ⊆ Vs α := Vs_mono (isOrd_woodinSeq hd₁ empty_mem_omega) hαO
    (Subset.trans (woodinSeq_subset_supSeq hd₁ empty_mem_omega) (hαO.1 _ hα₁))
  have hI' := G.isInacc_chk hI (h2 _ hQ)
  have hα' := G.chkEmb.mem_iff.2 hα₁
  refine ⟨symSharp_of_isEMTheory hd₁ hI hα₁ hE, ?_, exists_isSharp_Rl_ext hI hE (h2 _ hQ) (h2 _ hR)
    G⟩
  rw [chkEmb_supSeq] at hα' ⊢
  exact symSharp_of_isEMTheory (hd₁.chk G hQ hR) hI' hα' fun η hη hω =>
    exists_isEMTheory_ext hI hE (h2 _ hQ) (h2 _ hR) G (mem_Vs'.2 ⟨_, hI'.1.1.2.2 _ hη,
      fun z hz => (mem_sdiff.1 hz).1⟩) (isBase_Vs_succ (hI'.1.1.1.mem hη) hω)

end Larson2012
