module

public import SetModel.Determinacy.Elastic
public import SetModel.Forcing.SmallForcing
public import SetModel.HODWoodin.BoundedWoodin

/-!
# Woodin cardinals in small generic extensions

A cardinal `δ` with the strong embeddings of a Woodin cardinal is a Woodin cardinal
(`isWoodin_of_hasStrongEmb`): the extenders of the embeddings have ultrapowers that are given in
`V_δ`. Since strong embeddings lift to small generic extensions, a Woodin cardinal `δ` remains a
Woodin cardinal in the extension by a poset in `V_δ` (`isWoodin_chk`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A regular uncountable cardinal bounds the functions from `ω`. -/
theorem _root_.SetModel.IsReg.exists_bound_omega {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (f : V)
    (hf : IsFunc f omega κ) : ∃ β, β ∈ κ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β :=
  have h := hκ.smallCard hω
  h.bounded h.omega_lt (F := app f) (by prove_def) fun _ hi => hf.app_mem hi

/-- A cardinal with the strong embeddings of a Woodin cardinal is a Woodin cardinal. -/
theorem isWoodin_of_hasStrongEmb {δ : V} (hδ : HasStrongEmb δ) : IsWoodin δ := by
  have hl := hδ.1.1.1
  refine IsWoodinB.isWoodin ⟨hδ.1, fun A _ => ?_⟩
  obtain ⟨κ, hκ, hωκ, h⟩ := hδ.2 A omega hδ.1.2.1
  refine ⟨κ, hκ, fun l hl' => ?_⟩
  obtain ⟨Λ, hΛ, hmΛ, hΛr⟩ := hδ.exists_isReg (hl.1.union_mem hκ hl')
  have hΛO := hΛr.1.1
  have hκΛ : κ ∈ Λ := (hl.1.mem hκ).mem_of_subset_of_mem hΛO (fun z hz => mem_union.2 (.inl hz)) hmΛ
  have hlΛ : l ∈ Λ := (hl.1.mem hl').mem_of_subset_of_mem hΛO (fun z hz => mem_union.2 (.inr hz)) hmΛ
  have hωΛ := hΛO.trans hωκ hκΛ
  obtain ⟨μ, N, j, hj⟩ := h Λ hΛ
  exact isWoodinB_witness hδ.1 hj.lim hωκ (hj.isReg.exists_bound_omega hωκ) hΛr.1 hκΛ hΛ
    (hΛr.exists_bound_omega hωΛ)
    (hj.isExtender hΛr.1 (hΛr.omCl_Vs hωΛ) (power_mem_Vs hl (Vs_mem_Vs hl hΛ)))
    (fun a ha => (mem_app_extOf (mem_power.2 fun z hz => (mem_inter.1 hz).2) ha).trans
      ⟨fun h1 => (mem_inter.1 (hj.agree ▸ mem_inter.2 ⟨h1, ha⟩ : a ∈ A ∩ Vs Λ)).1,
        fun h1 => (mem_inter.1 (hj.agree.symm ▸ mem_inter.2 ⟨h1, ha⟩ :
          a ∈ app j (A ∩ Vs κ) ∩ Vs Λ)).1⟩) hlΛ

/-- **A Woodin cardinal `δ` remains a Woodin cardinal in the extension by a poset in `V_δ`.** -/
theorem isWoodin_chk {ℙ : ForcingNotion V} (G : Generic ℙ) {δ : V} (hδ : IsWoodin δ)
    (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) : IsWoodin (G.chkEmb δ) :=
  isWoodin_of_hasStrongEmb (G.hasStrongEmb_chk hδ.hasStrongEmb hP hR)

end Larson2012
