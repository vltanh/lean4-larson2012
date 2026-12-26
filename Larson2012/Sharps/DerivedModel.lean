module

public import Larson2012.Sharps.DerivedTrees
public import Larson2012.HomogeneousSets.UniversallyBaire
public import Larson2012.HomogeneousSets.Determinacy

/-!
# Determinacy in the derived model
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ l : V}

/-! ### Limits of Woodin cardinals of cofinality `ω` -/

theorem colSeq_mem_Vs (hl : IsLim l) (hω : omega ∈ l) {κ : V} (hκ : κ ∈ l) :
    (colSeq κ).P ∈ Vs l ∧ (colSeq κ).R ∈ Vs l := by
  have h : FinSeq κ ∈ Vs l := FinSeq_mem_Vs hl hω (ord_mem_Vs hl hκ)
  refine ⟨h, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h h)⟩
  rw [show (colSeq κ).R = sep (prod (FinSeq κ) (FinSeq κ)) fun w => psnd w ⊆ pfst w from rfl,
    mem_sep] at hz
  exact hz.1

/-- The first uncountable cardinal is below every inaccessible cardinal. -/
theorem omega1_mem_of_isInacc {ω₁ δ : V} (h1 : IsOmega1 ω₁) (hδ : IsInacc δ) : ω₁ ∈ δ := by
  obtain ⟨α, hα, h2⟩ := hδ.2.2 omega hδ.2.1
  by_contra h
  have h3 : δ ⊆ ω₁ := (h1.1.not_mem_iff hδ.1.1.1).1 h
  exact not_power_leC (omega : V) (h2.trans ((h1.2 α).1 (h3 _ hα)).2)

/-- Trees that project to complements in the extensions by all posets in `V_l` witness that a set is
`<l`-universally Baire. -/
theorem isUBLt_of_isCompl [Countable V] (hl : IsLim l) (hω : omega ∈ l) {A S T γ : V}
    (h : ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs l → ℙ.R ∈ Vs l → IsCompl ℙ A S T γ) : IsUBLt l A := by
  have key : ∀ κ, κ ∈ l → IsCard κ → omega ⊆ κ → IsUBIn κ A := fun κ hκ hκc hωκ => by
    obtain ⟨h1, h2⟩ := colSeq_mem_Vs hl hω hκ
    have h3 := h _ h1 h2
    exact (remark8_12 hκc hωκ).2 ⟨γ, S, T, h3.isOrd, h3.tree₀, h3.tree₁, h3.proj₀.symm, h3.generic⟩
  intro κ hκ hκc
  rcases hκc.1.mem_or_subset isOrd_omega with h1 | h1
  · obtain ⟨γ, S, T, h2, h3, h4, h5, h6⟩ := key _ hω isCard_omega (Subset.refl _)
    exact ⟨γ, S, T, h2, h3, h4, h5, fun ℙ hℙ =>
      h6 ℙ (hℙ.trans (leC_of_subset (isOrd_omega.1 _ h1)))⟩
  · exact key κ hκ hκc h1

/-- **The reals of `V`.** Let `l` be the supremum of the Woodin cardinals `δ_0 < δ_1 < …`. Then no
tuple is bad for a real `x` of `V` and the reals of the symmetric extension by `Col(ω, <l)`. If there
is one, then the first bad tuple for `x` and the reals of `V` gives a set that has complementing
trees for the posets in `V_l`. This set is `<l`-homogeneously Suslin, hence determined. -/
theorem not_leastBad_of_sup [Countable V] (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) {x a α β n : V} (hx : x ∈ Rl V)
    (H : Generic (levyCol l)) : ¬ LeastBad (symReals H) (H.chkEmb x) (H.chkEmb a) (H.chkEmb α)
      (H.chkEmb β) (H.chkEmb n) := fun hb => by
  have hl := isLimWoodin_of_sup hδ hinc hsup
  obtain ⟨φ, hφ⟩ := exists_holdsAt UP.firstBad.{u}
  obtain ⟨S₁, S₀, γ, hS⟩ := exists_isCompl_holdsAt_sup (φ := φ) (c := x) hl.isLim
    (fun ξ hξ => let ⟨ρ, h1, h2, h3⟩ := hl.woodin ξ hξ; ⟨ρ, h2, h3.1.1.1, h1⟩)
    (fun ρ hρl hρ => not_isStat_missN_firstBad hδ hinc hsup hx H hb hρ hρl (.inl hφ))
    (fun ρ hρl hρ => not_isStat_missN_firstBad hδ hinc hsup hx H hb hρ hρl
      (.inr fun A y c => holdsAt_not.trans (not_congr (hφ A y c))))
  obtain ⟨a', -, α', β', n', h1⟩ := absProp_leastBad.transfer (r := x) hδ hinc hsup hx hx
    (H.chkEmb.isOrd_iff.1 hb.1) H ⟨_, _, _, hb⟩
  -- the set is determined
  have hUB := isUBLt_of_isCompl hl.isLim hl.omega_mem hS
  have h0 : l ≠ ∅ := fun h => notMem_empty _ (h ▸ hl.omega_mem)
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨κ, -, hκ, hκW⟩ := hl.woodin _ hl.omega_mem
  have hdet := theorem8_8 hω₁ ((remark8_6_limit hl.isLim.1 h0 hl.woodin).1
    ((remark8_12_limit hl.isLim.1 h0 hl.woodin).2 hUB) ω₁
      (hl.isLim.1.trans (omega1_mem_of_isInacc hω₁ hκW.1) hκ) hω₁.isCard)
  refine h1.2.1.2.2.2 ?_
  rw [show lvSet (Rl V) x a' α' β' n' = sep (Rl V) fun y => HoldsAt φ y x from
    SetModel.ext fun y => by
      rw [mem_sep, hφ ⟨V⟩, LeastBad.firstBad_iff h1]
      exact ⟨fun h => ⟨(mem_lvSet.1 h).1, h⟩, fun h => h.2⟩]
  exact rDet_of_isDet hdet

end Larson2012
