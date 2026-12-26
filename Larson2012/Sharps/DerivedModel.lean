module

public import Larson2012.Basic.SetTheory.DependentChoice
public import Larson2012.Sharps.DerivedTrees
public import Larson2012.Sharps.SymmetricReflection
public import Larson2012.HomogeneousSets.UniversallyBaire
public import Larson2012.HomogeneousSets.Determinacy

/-!
# Determinacy in the derived model

Let `l` be a limit of Woodin cardinals, `H` a generic filter for `Col(ω, <l)` and `ℝ*` the set of
the reals of the symmetric extension. Then `L(ℝ*)` satisfies the Axiom of Determinacy
(`ad_inL_symReals`). By `ad_inL_of_not_bad` it is enough that no level of `L(ℝ*)` contains a real
outside `ℝ*` and that no tuple is bad for a real `x` in `ℝ*`.

* Let `l` be the supremum of an `ω`-sequence of Woodin cardinals and let `x` be in `V`
  (`not_leastBad_of_sup`). If there is a bad tuple, then there is one for the reals of `V`, and the
  set that is given by the first one has complementing trees for the posets in `V_l`. Such a set is
  homogeneously Suslin, hence determined.
* Let `l` be singular (`not_fails_of_singular`). In the extension by some `Col(ω, <η)`, `η < l`,
  that contains `x`, the cofinality of `l` is `ω`, and `ℝ*` is the set of the symmetric reals over
  this extension.
* Let `l` be regular. A failure for `l` reflects to a smaller limit of Woodin cardinals
  (`AbsProp.not_of_singular`).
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
tuple is bad for a real `x` of `V` and the reals of the symmetric extension by `Col(ω, <l)`. If
there is one, then the first bad tuple for `x` and the reals of `V` gives a set that has
complementing trees for the posets in `V_l`. This set is `<l`-homogeneously Suslin, hence
determined. -/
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

/-- A limit `l` of Woodin cardinals with an unbounded `ω`-sequence is the supremum of an increasing
`ω`-sequence of Woodin cardinals. -/
theorem IsLimWoodin.exists_seq (hl : IsLimWoodin l) {F : V}
    (hF : ∀ n, n ∈ (omega : V) → app F n ∈ l)
    (hF' : ∀ ξ, ξ ∈ l → ∃ n, n ∈ (omega : V) ∧ ξ ⊆ app F n) :
    ∃ δ, (∀ n, n ∈ (omega : V) → IsWoodin (app δ n)) ∧
      (∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) ∧
      ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n := by
  have hlO := hl.isLim.1
  obtain ⟨δ₀, -, h1, h2⟩ := hl.woodin _ (empty_mem_lim hl.isLim)
  obtain ⟨δ, -, -, h⟩ := exists_dependent_seq (P := fun _ x => IsWoodin x)
    (R := fun n x y => x ∈ y ∧ app F n ∈ y) h1 h2 fun n x hn hx _ => by
      obtain ⟨δ, h3, h4, h5⟩ := hl.woodin _ (hlO.union_mem hx (hF n hn))
      have hδ := hlO.mem h4
      exact ⟨δ, h4, h5, (hlO.mem hx).mem_of_subset_of_mem hδ (fun z hz => mem_union.2 (.inl hz)) h3,
        (hlO.mem (hF n hn)).mem_of_subset_of_mem hδ (fun z hz => mem_union.2 (.inr hz)) h3⟩
  refine ⟨δ, fun n hn => (h n hn).2.1, fun n hn => (h n hn).2.2.1, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩
  · obtain ⟨n, hn, h3⟩ := hF' ξ hξ
    exact ⟨succ n, succ_mem_omega hn, (hlO.mem hξ).mem_of_subset_of_mem
      (hlO.mem (h _ (succ_mem_omega hn)).1) h3 (h n hn).2.2.2⟩
  · rintro ⟨n, hn, h3⟩; exact hlO.trans h3 (h n hn).1

/-! ### Failures of determinacy in the derived model -/

/-- The level `γ` of `L(R)` contains a real that is not in `R`. -/
theorem absProp_newReal : AbsProp.{u} fun B R _ _ γ => ∃ z, z ∈ Lv R γ ∧ z ∈ Rl B ∧ z ∉ R where
  up := by prove_up
  iff e R x r γ := by
    rw [← e.map_Lv]
    refine ⟨fun ⟨z, h1, h2, h3⟩ => ?_, fun ⟨z, h1, h2, h3⟩ => ⟨e z, e.mem_iff.2 h1,
      e.mem_Rl_iff.2 h2, fun h => h3 (e.mem_iff.1 h)⟩⟩
    obtain ⟨z, h4, rfl⟩ := e.mem_map.1 h1
    exact ⟨z, h4, e.mem_Rl_iff.1 h2, fun h => h3 (e.mem_iff.2 h)⟩

/-- The level `γ` of `L(R)` contains a real that is not in `R`, or it is the level of the first bad
tuple for some real in `R`. -/
theorem absProp_fails : AbsProp.{u} fun B R _ _ γ => (∃ z, z ∈ Lv R γ ∧ z ∈ Rl B ∧ z ∉ R) ∨
    ∃ x, x ∈ R ∧ ∃ α β n, LeastBad R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine or_congr (absProp_newReal.iff e R x r γ) (e.exists_mem.trans ?_)
    exact exists_congr fun x => and_congr_right fun _ => absProp_leastBad.iff e R x r γ

/-- **Singular limits.** Let `l` be a singular limit of Woodin cardinals. Then no level of
`L(ℝ*)` contains a real outside the set `ℝ*` of the symmetric reals or has a bad tuple for a real
in `ℝ*`. The cofinality of `l` is countable in the extension by some `Col(ω, <η)`, `η < l`, that
contains the given real, and `ℝ*` is the set of the symmetric reals over this extension. -/
theorem not_fails_of_singular [Countable V] (hl : IsLimWoodin l) (hreg : ¬ IsReg l) {γ : V}
    (hγ : IsOrd γ) (H : Generic (levyCol l)) :
    ¬ ((∃ z, z ∈ Lv (symReals H) (H.chkEmb γ) ∧ z ∈ Rl H.Ext ∧ z ∉ symReals H) ∨
      ∃ x, x ∈ symReals H ∧ ∃ α β n, LeastBad (symReals H) x (H.chkEmb γ) α β n) := by
  have hlO := hl.isLim.1
  obtain ⟨μ, hμ, f, hf, hfu⟩ : ∃ μ, μ ∈ l ∧ ∃ f, IsFunc f μ l ∧
      ∀ β, β ∈ l → ∃ ξ, ξ ∈ μ ∧ app f ξ ∉ β := by
    by_contra hcon
    push Not at hcon
    exact hreg ⟨hl.isLim, fun α hα f hf => hcon α hα f hf⟩
  -- the statement over an intermediate extension in which `l` has countable cofinality
  have key : ∀ {α : V}, α ∈ l → ∃ (W U : Type u) (_ : L.Structure W) (_ : L.Structure U)
      (_ : IsZFC W) (_ : IsZFC U) (_ : Countable W) (c : EndEmb V W) (δ : W)
      (E : EndEmb H.Ext U) (H₂ : Generic (levyCol (c l))) (E₂ : EndEmb H₂.Ext U),
      ((∀ n, n ∈ (omega : W) → IsWoodin (app δ n)) ∧
        (∀ n, n ∈ (omega : W) → app δ n ∈ app δ (succ n)) ∧
        ∀ ξ, ξ ∈ c l ↔ ∃ n, n ∈ (omega : W) ∧ ξ ∈ app δ n) ∧
      (∀ a, E₂ (H₂.chkEmb (c a)) = E (H.chkEmb a)) ∧ E₂ (symReals H₂) = E (symReals H) ∧
      ∀ y, InExt H.chkEmb (H.gen ∩ H.chkEmb (colP α)) y → ∃ y', E₂ (H₂.chkEmb y') = E y := by
    intro α hα
    have hη := hl.isLim.2.2 _ (hlO.union_mem hα hμ)
    have hμη : μ ∈ succ (α ∪ μ) := ((hlO.mem hμ).mem_succ_iff
      (hlO.mem (hlO.union_mem hα hμ))).2 fun z hz => mem_union.2 (.inr hz)
    have hαη : α ⊆ succ (α ∪ μ) := fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz)))
    obtain ⟨G, U, _, _, E, H₂, E₂, h1, h2, h3⟩ := exists_symReals_base hl H hη
    have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
    have hP := levyCol_mem_Vs hl.isLim hl.omega_mem hη
    obtain ⟨ξ₀, hξ₀, -⟩ := hfu _ (empty_mem_lim hl.isLim)
    obtain ⟨k, -, hk, hk'⟩ := exists_enum_omega (G.chkEmb ξ₀) (levyCol_ctbl (hlO.mem hη) G hμη)
    have hkμ : ∀ n, n ∈ (omega : G.Ext) → app k n ∈ G.chkEmb μ := fun n hn =>
      (hk n hn).elim id fun h => h ▸ G.chkEmb.mem_iff.2 hξ₀
    obtain ⟨δ, hδ⟩ := (hl.chk G hP.1 hP.2).exists_seq
      (F := lam omega fun n => app (G.chkEmb f) (app k n)) (fun n hn => by
        rw [app_lam hn]; exact (G.chkEmb.isFunc_iff.2 hf).app_mem (hkμ n hn)) fun ξ hξ => by
        obtain ⟨ξ, hξ', rfl⟩ := G.chkEmb.mem_map.1 hξ
        obtain ⟨ζ, hζ, h4⟩ := hfu ξ hξ'
        obtain ⟨n, hn, h5⟩ := hk' _ (G.chkEmb.mem_iff.2 hζ)
        refine ⟨n, hn, ?_⟩
        rw [app_lam hn, h5, ← G.chkEmb.map_app, G.chkEmb.subset_iff]
        exact ((hlO.mem (hf.app_mem hζ)).not_mem_iff (hlO.mem hξ')).1 h4
    refine ⟨G.Ext, U, _, _, inferInstance, inferInstance, inferInstance, G.chkEmb, δ, E, H₂, E₂, hδ,
      h1, h2, fun y hy => h3 y ?_⟩
    obtain ⟨k', -, hk'⟩ := exists_isImg_restrict hlO H.isImg_gen hη
    exact IsImg.trans hk' (inExt_restrict hlO H.isImg_gen hη hαη) hy
  rintro (h | ⟨x, hx, h⟩)
  · obtain ⟨W, U, _, _, _, _, _, c, δ, E, H₂, E₂, ⟨hδ, hinc, hsup⟩, h1, h2, -⟩ := key hμ
    obtain ⟨r, h0⟩ : ∃ r, r ∈ Rl W := ⟨lam omega fun n => n,
      mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hn)⟩
    have h3 := (absProp_newReal.iff E _ ∅ ∅ _).2 h
    rw [← h1, ← h2] at h3
    obtain ⟨γ', -, z, -, h4, h5⟩ := absProp_newReal.transfer hδ hinc hsup h0 h0
      (c.isOrd_iff.2 hγ) H₂ ((absProp_newReal.iff E₂ _ (H₂.chkEmb r) (H₂.chkEmb r) _).1 h3)
    exact h5 h4
  · obtain ⟨-, α, hα, h0⟩ := (H.isImg_gen.mem_symR hlO).1 hx
    obtain ⟨W, U, _, _, _, _, _, c, δ, E, H₂, E₂, ⟨hδ, hinc, hsup⟩, h1, h2, h3⟩ := key hα
    obtain ⟨y, hy⟩ := h3 x h0
    have h4 := (absProp_leastBad.iff E _ x ∅ _).2 h
    rw [← h1, ← h2, ← hy] at h4
    obtain ⟨α', β', n', hb⟩ := (absProp_leastBad.iff E₂ _ _ ∅ _).1 h4
    obtain ⟨α', -, rfl⟩ := H₂.chkEmb.mem_map.1 hb.2.1.1
    obtain ⟨β', -, rfl⟩ := H₂.chkEmb.mem_map.1 hb.2.1.2.1
    obtain ⟨n', -, rfl⟩ := H₂.chkEmb.exists_omega hb.2.1.2.2.1
    refine not_leastBad_of_sup hδ hinc hsup ?_ H₂ hb
    rw [← H₂.chkEmb.mem_Rl_iff, ← E₂.mem_Rl_iff, hy, E.mem_Rl_iff]
    exact symReals_subset H x hx

/-- **The derived model.** Let `l` be a limit of Woodin cardinals and `H` a generic filter for
`Col(ω, <l)`. Then `L(ℝ*)` satisfies the Axiom of Determinacy for the set `ℝ*` of the reals of the
symmetric extension. -/
theorem ad_inL_symReals [Countable V] (hl : IsLimWoodin l) (H : Generic (levyCol l)) :
    AD (classSub (InL (symReals H))) := by
  have key : ∀ γ : H.Ext, IsOrd γ → ¬ ((∃ z, z ∈ Lv (symReals H) γ ∧ z ∈ Rl H.Ext ∧
      z ∉ symReals H) ∨ ∃ x, x ∈ symReals H ∧ ∃ α β n, LeastBad (symReals H) x γ α β n) :=
    fun γ hγ => by
      obtain ⟨γ, rfl⟩ := H.exists_eq_chk_of_isOrd hγ
      exact absProp_fails.not_of_singular (fun _ _ h1 h2 h3 H' => not_fails_of_singular h1 h2 h3 H')
        hl (H.chkEmb.isOrd_iff.1 hγ) H
  refine ad_inL_of_not_bad (symReals_subset H) (fun z hz hzR => ?_) fun x a α β n hx ha hb => ?_
  · by_contra h
    obtain ⟨a, ha, hz⟩ := hz
    exact key a ha (.inl ⟨z, hz, hzR, h⟩)
  · obtain ⟨a, α, β, n, h⟩ := hb.exists_leastBad ha
    exact key a h.1 (.inr ⟨x, hx, α, β, n, h⟩)

end Larson2012
