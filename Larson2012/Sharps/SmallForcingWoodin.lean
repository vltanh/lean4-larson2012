module

public import SetModel.Determinacy.Elastic
public import SetModel.Forcing.SmallForcing
public import SetModel.HODWoodin.BoundedWoodin
public import SetModel.StationaryTower.HullPair

/-!
# Woodin cardinals in small generic extensions

A cardinal `δ` with the strong embeddings of a Woodin cardinal is a Woodin cardinal
(`isWoodin_of_hasStrongEmb`): the extenders of the embeddings have ultrapowers that are given in
`V_δ`. Since strong embeddings lift to small generic extensions, a Woodin cardinal `δ` remains a
Woodin cardinal in the extension by a poset in `V_δ` (`isWoodin_chk`), and a limit `l` of Woodin
cardinals (`IsWoodinLim`) remains one in the extension by a poset in `V_l` (`IsWoodinLim.chk`).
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
  have hlΛ : l ∈ Λ :=
    (hl.1.mem hl').mem_of_subset_of_mem hΛO (fun z hz => mem_union.2 (.inr hz)) hmΛ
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

/-- The ordinal `l` is a limit of Woodin cardinals. -/
structure IsWoodinLim (l : V) : Prop where
  isLim : IsLim l
  woodin : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ

/-- The supremum of an increasing sequence of Woodin cardinals is a limit of Woodin cardinals. -/
theorem isWoodinLim_of_sup {δ l : V} (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) : IsWoodinLim l where
  isLim := isLim_of_sup (fun n hn => (hδ n hn).1.1.1) hinc hsup
  woodin α hα := let ⟨n, hn, h⟩ := (hsup α).1 hα
    ⟨app δ n, h, (hsup _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩, hδ n hn⟩

namespace IsWoodinLim

variable {l : V} (h : IsWoodinLim l)

include h

theorem omega_mem : omega ∈ l :=
  let ⟨_, _, hδ, h1⟩ := h.woodin _ (empty_mem_lim h.isLim); h.isLim.1.trans h1.1.2.1 hδ

/-- A limit of Woodin cardinals is a strong limit. -/
theorem sizeLt_Vs {α : V} (hα : α ∈ l) : SizeLt (Vs α) l :=
  let ⟨_, hαδ, hδ, h1⟩ := h.woodin α hα
  let ⟨β, hβ, h2⟩ := h1.1.sizeLt_Vs hαδ
  ⟨β, h.isLim.1.trans hβ hδ, h2⟩

theorem exists_isReg {α : V} (hα : α ∈ l) : ∃ μ, μ ∈ l ∧ α ∈ μ ∧ IsReg μ :=
  let ⟨δ, hαδ, hδ, h1⟩ := h.woodin α hα; ⟨δ, hδ, hαδ, h1.1.1⟩

/-- An element of `V_l` belongs to `V_δ` for a Woodin cardinal `δ < l` above a given ordinal. -/
theorem exists_mem_Vs {α x : V} (hα : α ∈ l) (hx : x ∈ Vs l) :
    ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ ∧ x ∈ Vs δ := by
  have hlO := h.isLim.1
  have hx' := (mem_Vs hlO).1 hx
  obtain ⟨δ, h1, h2, h3⟩ := h.woodin _ (hlO.union_mem hα hx')
  have hδO := hlO.mem h2
  exact ⟨δ, (hlO.mem hα).mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inl hz)) h1, h2, h3,
    (mem_Vs hδO).2 ((isOrd_rk x).mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inr hz)) h1)⟩

/-- **A limit `l` of Woodin cardinals remains one in the extension by a poset in `V_l`.** -/
theorem chk {ℙ : ForcingNotion V} (G : Generic ℙ) (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) :
    IsWoodinLim (G.chkEmb l) := by
  refine ⟨G.chkEmb.isLim_iff.2 h.isLim, fun α hα => ?_⟩
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  obtain ⟨δ, h1, h2, h3, h4⟩ := h.exists_mem_Vs hα' (opair_mem_Vs h.isLim hP hR)
  have hT := isTrans_Vs (h.isLim.1.mem h2)
  have h5 := hT _ h4 (upair ℙ.P ℙ.R) (by simp [opair])
  exact ⟨_, G.chkEmb.mem_iff.2 h1, G.chkEmb.mem_iff.2 h2,
    isWoodin_chk G h3 (hT _ h5 _ (by simp)) (hT _ h5 _ (by simp))⟩

end IsWoodinLim

end Larson2012
