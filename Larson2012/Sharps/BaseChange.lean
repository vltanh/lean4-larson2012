module

public import Larson2012.Sharps.ChainExtensions
public import Larson2012.Sharps.SmallForcingWoodin

/-!
# The symmetric reals over an intermediate model

Let `l` be a limit of Woodin cardinals and `H` a generic filter for `Col(ω, <l)`. For `η < l` let
`G` be the restriction of `H` to `Col(ω, <η)`. Then the reals of the symmetric extension of `V` by
`H` are the reals of a symmetric extension of `V[G]` by a filter on `Col(ω, <l)`
(`exists_symReals_base`): the restrictions of `H` form a chain over `V[G]` in a model in which `l`
is countable.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- Every set is countable in some generic extension. -/
theorem exists_ext_leC_omega {W : Type u} [L.Structure W] [IsZFC W] [Countable W] (x : W) :
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (_ : Countable U) (E : EndEmb W U),
      E x ≼ᶜ omega := by
  obtain ⟨κ, hκ, h1, -⟩ := exists_card x
  obtain ⟨K, -⟩ := exists_generic (levyCol (succ κ)) (p := ∅) (empty_mem_colP _)
  exact ⟨K.Ext, _, inferInstance, inferInstanceAs (Countable (Quotient _)), K.chkEmb,
    (K.chkEmb.leC h1).trans (levyCol_ctbl hκ.1.succ K (mem_succ.2 (.inr rfl)))⟩

/-- A countable limit ordinal has an increasing cofinal sequence of type `ω`. -/
theorem exists_cofinal_omega {U : Type u} [L.Structure U] [IsZFC U] {l : U} (hl : IsLim l)
    (hc : l ≼ᶜ omega) : ∃ d, IsFunc d omega l ∧
      (∀ n, n ∈ (omega : U) → app d n ⊆ app d (succ n)) ∧
      ∀ ξ, ξ ∈ l → ∃ n, n ∈ (omega : U) ∧ ξ ∈ app d n := by
  obtain ⟨F, -, hF, hF'⟩ := exists_enum_omega ∅ hc
  have hFl : ∀ k, k ∈ (omega : U) → app F k ∈ l := fun k hk =>
    (hF k hk).elim id fun h => h ▸ empty_mem_lim hl
  let D : U → U := fun n => bigU n fun i => succ (app F i)
  have hD : ∀ {n z}, z ∈ D n ↔ ∃ i, i ∈ n ∧ z ∈ succ (app F i) := fun {n z} =>
    mem_bigU (by prove_def)
  have h1 : ∀ n, n ∈ (omega : U) → D n ∈ l := fun n hn => by
    refine omega_induction (P := fun n => D n ∈ l) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [show D ∅ = ∅ from eq_empty_iff.2 fun z hz =>
        let ⟨i, hi, _⟩ := hD.1 hz; notMem_empty i hi]
      exact empty_mem_lim hl
    · rw [show D (succ n) = D n ∪ succ (app F n) from SetModel.ext fun z => by
        rw [hD, mem_union, hD]
        constructor
        · rintro ⟨i, hi, hz⟩
          rcases mem_succ.1 hi with hi | rfl
          · exact .inl ⟨i, hi, hz⟩
          · exact .inr hz
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, mem_succ.2 (.inl hi), hz⟩
          · exact ⟨n, mem_succ.2 (.inr rfl), hz⟩]
      exact hl.1.union_mem ih (hl.2.2 _ (hFl n hn))
  have h2 : ∀ n, n ∈ (omega : U) → app (lam omega D) n = D n := fun n hn => app_lam hn
  refine ⟨lam omega D, (isFn_lam _).isFunc fun n hn => h2 n hn ▸ h1 n hn, fun n hn z hz => ?_,
    fun ξ hξ => ?_⟩
  · rw [h2 n hn] at hz
    rw [h2 _ (succ_mem_omega hn)]
    obtain ⟨i, hi, hz⟩ := hD.1 hz
    exact hD.2 ⟨i, mem_succ.2 (.inl hi), hz⟩
  · obtain ⟨k, hk, rfl⟩ := hF' ξ hξ
    refine ⟨succ k, succ_mem_omega hk, ?_⟩
    rw [h2 _ (succ_mem_omega hk)]
    exact hD.2 ⟨k, mem_succ.2 (.inr rfl), mem_succ.2 (.inr rfl)⟩

/-- **The symmetric reals over an intermediate model.** Let `l` be a limit of Woodin cardinals, `H`
a generic filter for `Col(ω, <l)` and `G` its restriction to `Col(ω, <η)`. In a larger model, the
reals of the symmetric extension of `V` by `H` are the reals of a symmetric extension of `V[G]`. -/
theorem exists_symReals_base {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l η : V}
    (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hη : η ∈ l) :
    ∃ (G : Generic (levyCol η)) (U : Type u) (_ : L.Structure U) (_ : IsZFC U)
      (E : EndEmb H.Ext U) (H₂ : Generic (levyCol (G.chkEmb l))) (E₂ : EndEmb H₂.Ext U),
      (∀ a, E₂ (H₂.chkEmb (G.chkEmb a)) = E (H.chkEmb a)) ∧ E₂ (symReals H₂) = E (symReals H) ∧
      ∀ y, InExt H.chkEmb (H.gen ∩ H.chkEmb (colP η)) y → ∃ y', E₂ (H₂.chkEmb y') = E y := by
  have : Countable H.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨G, -, hG⟩ := exists_isImg_restrict hl.isLim.1 H.isImg_gen hη
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  let E₀ := hG.emb
  have hE₀ : ∀ a, E₀ (G.chkEmb a) = H.chkEmb a := hG.emb_chk
  obtain ⟨U, _, _, _, E, hc⟩ :=
    exists_ext_leC_omega (power (H.chkEmb (colP l)) ∪ H.chkEmb l)
  let e := E.comp H.chkEmb
  let E₁ := E.comp E₀
  have hlU : IsLim (e l) := e.isLim_iff.2 hl.isLim
  have hS : IsImg e H (E H.gen) := isImg_emb_gen fun _ => rfl
  have hE₁ : ∀ a, E₁ (G.chkEmb a) = e a := fun a => congrArg E (hE₀ a)
  -- a cofinal sequence, and the chain of the restrictions of `H`
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_cofinal_omega hlU
    ((leC_of_subset (E.subset_iff.2 fun z hz => mem_union.2 (.inr hz))).trans hc)
  have hg := isChain_restrict hl.isLim hl.omega_mem (fun _ => hl.sizeLt_Vs) hS hd hd₁ hd₂
  have hgn : ∀ n, n ∈ (omega : U) → ∃ β, β ∈ l ∧ app d n = e β ∧
      app (lam omega fun n => E H.gen ∩ colP (app d n)) n = E H.gen ∩ e (colP β) := fun n hn => by
    obtain ⟨β, hβ, h2⟩ := e.mem_map.1 (hd.app_mem hn)
    exact ⟨β, hβ, h2, by rw [app_lam hn, h2, e.map_colP]⟩
  have hgα : ∀ α, α ∈ l → ∃ n, n ∈ (omega : U) ∧ ∃ β, β ∈ l ∧ α ⊆ β ∧
      app (lam omega fun n => E H.gen ∩ colP (app d n)) n = E H.gen ∩ e (colP β) := fun α hα => by
    obtain ⟨n, hn, h1⟩ := hd₂ _ (e.mem_iff.2 hα)
    obtain ⟨β, hβ, h2, h3⟩ := hgn n hn
    exact ⟨n, hn, β, hβ, (hl.isLim.1.mem hβ).1 _ (e.mem_iff.1 (h2 ▸ h1)), h3⟩
  -- the chain over `V[G]`
  obtain ⟨m, hm, β, hβ, hηβ, h1⟩ := hgα η hη
  have hPη := levyCol_mem_Vs hl.isLim hl.omega_mem hη
  obtain ⟨g', hg', h2⟩ := isChain_extend hg hl.isLim (fun _ => hl.exists_isReg) hPη.1 G E₁ hE₁ hm
    (by
      rw [h1, show E₁ G.gen = E H.gen ∩ e (colP η) from by
        rw [show E₁ G.gen = E (E₀ G.gen) from rfl, hG.emb_gen, E.map_inter]; rfl]
      exact inExt_restrict hl.isLim.1 hS hβ hηβ)
  have hl' := hl.chk G hPη.1 hPη.2
  have hD : E₁ (power (colP (G.chkEmb l))) ≼ᶜ omega := by
    refine (leC_of_subset fun z hz => ?_).trans hc
    obtain ⟨z, hz', rfl⟩ := E₁.mem_map.1 hz
    refine E.mem_iff.2 (mem_union.2 (.inl (mem_power.2 ?_)))
    rw [← hE₀, G.chkEmb.map_colP]
    exact E₀.subset_iff.2 (mem_power.1 hz')
  obtain ⟨H₂, E₂, -, hE₂, h3⟩ := exists_symReals_of_isChain hg' hl'.isLim hl'.omega_mem
    (fun _ => hl'.sizeLt_Vs) hD (empty_mem_colP _)
  refine ⟨G, U, _, inferInstance, E, H₂, E₂, fun a => (hE₂ _).trans (hE₁ a),
    SetModel.ext fun y => ?_, fun y hy => ?_⟩
  · rw [h3, h2, mem_emb_symReals (e := e) hl.isLim.1 fun _ => rfl]
    refine and_congr_right fun _ => ⟨fun ⟨n, hn, h4⟩ => ?_, fun ⟨α, hα, h4⟩ => ?_⟩
    · obtain ⟨β, hβ, -, h5⟩ := hgn n hn
      exact ⟨β, hβ, h5 ▸ h4⟩
    · obtain ⟨n, hn, β, hβ, hαβ, h5⟩ := hgα α hα
      obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl.isLim.1 hS hβ
      exact ⟨n, hn, h5 ▸ IsImg.trans hk (inExt_restrict hl.isLim.1 hS hβ hαβ) h4⟩
  · obtain ⟨a, rfl⟩ := (IsImg.inExt_iff hG).1 hy
    exact ⟨a, hE₂ a⟩

end Larson2012
