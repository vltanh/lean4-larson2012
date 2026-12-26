module

public import Larson2012.Sharps.Absoluteness
public import Larson2012.Sharps.DerivedModel

/-!
# Determinacy in `L(ℝ)` and in the derived model (Section 7, first paragraph, and Section 8, last
paragraph)

* `sec7_ad`: infinitely many Woodin cardinals below a measurable cardinal imply that `L(ℝ)`
  satisfies the Axiom of Determinacy.
* `sec8_derived`: for a limit `λ` of Woodin cardinals, the model `L(ℝ*)` of the symmetric reals of
  the `Col(ω, <λ)`-extension satisfies the Axiom of Determinacy. The proof is in the module
  `Larson2012.Sharps.DerivedModel`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

omit [Countable V] in
/-- Sets of reals of `L(ℝ)` that are determined in `V` are determined in `L(ℝ)`, because strategies
are coded by reals. -/
theorem ad_inL_Rl (h : ∀ A, InL (Rl V) A → A ⊆ Rl V → IsDet omega evs A) :
    AD (classSub (InL (Rl V))) := fun A hA => by
  have hR : ∀ x, x ∈ Rl V → ∃ y, InL.emb (Rl V) y = x := fun x hx => ⟨⟨x, (inL_self _).mem hx⟩, rfl⟩
  refine ((InL.emb (Rl V)).isDet_iff hR).1 (h _ A.property ?_)
  have h1 := (InL.emb (Rl V)).subset_iff.2 hA
  rwa [(InL.emb (Rl V)).map_Rl_eq hR] at h1

/-- **Section 7, first paragraph** (`sec7:ad`, Woodin). The existence of infinitely many Woodin
cardinals below a measurable cardinal implies that the Axiom of Determinacy holds in `L(ℝ)`. The
sets of reals of `L(ℝ)` are homogeneously Suslin (`sec8_sets`), hence determined by Theorem 8.8. -/
theorem sec7_ad {d κ : V} (hd : IsWoodinSeq d) (hκ : supSeq d ∈ κ) (h : IsMeasurable κ) :
    AD (classSub (InL (Rl V))) := by
  obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
  have h2 : ω₁ ∈ supSeq d := by
    have h3 := hd.2.2 _ empty_mem_omega
    have h4 : app d (succ ∅) ∈ ran d :=
      mem_ran.2 ⟨_, hd.1.opair_app_mem (succ_mem_omega empty_mem_omega)⟩
    have h5 := omega1_mem_of_isInacc h1 (hd.2.1 _ (succ_mem_omega empty_mem_omega)).1
    exact mem_sUnion.2 ⟨_, h4, h5⟩
  exact ad_inL_Rl fun A hA hAR =>
    theorem8_8 h1 ((sec8_sets hd hκ (.inr h) hA hAR).2 ω₁ h2 h1.isCard)

omit [Countable V] in
/-- The set `symReals H` is the set of the symmetric reals of `H`, in the sense of nice names. -/
theorem isSymReals_symReals {l : V} (hl : IsOrd l) (H : Generic (levyCol l)) :
    IsSymReals H (symReals H) := fun x => by
  -- the value of a nice name
  have key : ∀ α t u, u ∈ ev (H.gen ∩ H.chkEmb (colP α)) (selN (H.chkEmb t)) ↔
      ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP α ∧ u = H.chkEmb v := fun α t u => by
    rw [mem_ev_selN]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨h1, h2⟩ := mem_inter.1 hp
      obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 h1
      obtain ⟨w, hw, h3⟩ := H.chkEmb.mem_map.1 h
      obtain ⟨v, q', rfl, rfl, h4⟩ := H.chkEmb.opair_eq h3.symm
      exact ⟨v, q, H.chkEmb.inj h4 ▸ hw, hq, H.chkEmb.mem_iff.1 h2, rfl⟩
    · rintro ⟨v, q, h1, h2, h3, rfl⟩
      exact ⟨H.chkEmb q, mem_inter.2 ⟨H.chk_mem_gen.2 h2, H.chkEmb.mem_iff.2 h3⟩, by
        rw [← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h1⟩
  rw [show x ∈ symReals H ↔ _ from H.isImg_gen.mem_symR hl]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨α, hα, a, ha⟩
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl H.isImg_gen hα
    obtain ⟨t, -, ht⟩ := hk.exists_selN (A := prod omega omega) ⟨a, ha⟩ (by
      rw [H.chkEmb.map_prod, H.chkEmb.map_omega]; exact (mem_Rl.1 hx).1)
    exact ⟨α, t, hα, fun u => by rw [ht]; exact key α t u⟩
  · rintro ⟨α, t, hα, h⟩
    refine ⟨α, hα, selN t, SetModel.ext fun u => ?_⟩
    rw [h, H.chkEmb.map_selN, key]

/-- **Section 8, last paragraph** (`sec8:derived`). If `λ` is a limit of Woodin cardinals, then the
`Col(ω, <λ)`-extension contains an inner model that satisfies determinacy: the model `L(ℝ*)`, for
the set `ℝ*` of the symmetric reals. The definition of the first undetermined set of `L(ℝ*)` has a
real parameter `x`. If `λ` has cofinality `ω` and `x` is in `V`, then this definition also gives an
undetermined set of reals in `V`. The Tree Production Lemma (Theorem 8.15), applied to the Woodin
cardinals below `λ`, gives trees that make this set of `V` `<λ`-universally Baire, hence
homogeneously Suslin and determined.

The paper gives no argument for the limits `λ` of uncountable cofinality. The proof reduces singular
limits to cofinality `ω` by a collapse below `λ`, whose extension also contains `x`, and regular
limits to singular ones by reflection to a smaller limit of Woodin cardinals. -/
theorem sec8_derived {l : V} (hl : IsOrd l) (h0 : l ≠ ∅)
    (hW : ∀ α, α ∈ l → ∃ δ, α ∈ δ ∧ δ ∈ l ∧ IsWoodin δ) (H : Generic (levyCol l)) :
    ∃ R : H.Ext, IsSymReals H R ∧ AD (classSub (InL R)) := by
  have hlim : IsLim l := by
    refine ⟨hl, by_contra fun h => h0 (eq_empty_iff.2 fun z hz => h ⟨z, hz⟩), fun α hα => ?_⟩
    obtain ⟨δ, h1, h2, h3⟩ := hW α hα
    exact hl.trans (h3.1.1.1.2.2 α h1) h2
  exact ⟨symReals H, isSymReals_symReals hl H, ad_inL_symReals ⟨hlim, hW⟩ H⟩

end Larson2012
