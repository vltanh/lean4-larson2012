module

public import Larson2012.Sharps.TheoryOfReals
public import Larson2012.Sharps.SymmetricReals
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.GroundSymmetric
public import Larson2012.HomogeneousSets.ContinuousPreimages
public import Larson2012.HomogeneousSets.Determinacy
public import Larson2012.HomogeneousSets.TreeProduction

/-!
# Generic absoluteness of `ℝ^#` (Section 7, and the last paragraphs of Section 8)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- **Section 7** (`sec7:woodin-limit`). If `δ` is a Woodin limit of Woodin cardinals and `V[H]` is
a generic extension by a partial order of cardinality less than `δ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`.
-/
theorem sec7_woodinLimit {δ : V} (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ)
    (H : Generic ℙ) : ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧
      ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  sorry

section Limit

variable {d α : V}

omit [Countable V] in
/-- **Section 7** (`sec7:condition`). Let `λ` be the limit of an increasing sequence of Woodin
cardinals `⟨δ_i : i < ω⟩`, and let `α > λ` be a limit ordinal. The set `a` of the countable
`X ≺ V_{λ+1}` that are generic for all `ℚ_{<δ_i}` is a condition of `ℙ_{<α}`, and it forces that
`G ∩ ℚ_{<δ_i}` is `V`-generic for each `i < ω`. -/
theorem sec7_condition (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) {h : Suits none α} :
    ctblGenSeq d ∈ tow none α ∧ ∀ G : Generic (towF none α h), ctblGenSeq d ∈ G →
      ∀ i, i ∈ (omega : V) → IsGen (tow (some omega) (app d i))
        (towerRel (tow (some omega) (app d i))) {b | b ∈ G ∧ b ∈ tow (some omega) (app d i)} := by
  have h1 := isLim_supSeq hd
  have hZ : Vs (succ (supSeq d)) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
  obtain ⟨h2, h3⟩ := mem_tow_of_isStatIn h.lim hZ (fun X hX => (mem_inter.1 hX).2)
    (exercise5_3_countable hd)
  have h4 : ctblGenSeq d ∈ tow none α := tow_some_subset_none α _ h2
  refine ⟨h4, fun G hG i hi => ?_⟩
  have h5 := woodinSeq_mem_supSeq hd hi
  have h6 : app d i ∈ α := h.lim.1.1 _ hα _ h5
  have h7 : tow (some omega) (app d i) ⊆ tow none α := fun b hb =>
    tow_some_subset_none α _ (tow_subset_tow h.lim.1 h6 _ hb)
  have h8 : Vs (app d i) ⊆ Vs (succ (supSeq d)) :=
    Vs_mono (isOrd_woodinSeq hd hi) h1.1.succ fun z hz => mem_succ.2 (.inl (h1.1.1 _ h5 _ hz))
  have h9 : ∀ D, Predense (tow (some omega) (app d i)) D → D ⊆ Vs (app d i) := fun D hD b hb =>
    (mem_tow.1 (hD.1 b hb)).1
  refine (isGen_restrict_iff G (suits_woodinSeq hd hi) h7).2 fun D hD => ?_
  refine (mem_gen_iff_meets G h4 hG h3 h3
    (fun X => ⟨fun hX => ⟨hX, fun D hD h10 => ?_⟩, fun h => h.1⟩)
    fun D _ hD b hb => ⟨h7 b (hD.1 b hb), h8 b (h9 D hD b hb), Subset.trans
      (isTrans_Vs (isOrd_woodinSeq hd hi) _ (sUnion_mem_Vs_of_mem_tow (isLim_woodinSeq hd hi)
        (hD.1 b hb))) h8⟩).1 hG D ?_ hD
  · exact ((mem_sep).1 (mem_inter.1 hX).1).2.2.2 i hi D hD h10
  · rw [Vs_succ h1.1, mem_power]
    exact Subset.trans (h9 D hD) (Vs_mono (isOrd_woodinSeq hd hi) h1.1 (h1.1.1 _ h5))

omit [Countable V] in
/-- **Section 7** (`sec7:limit`). The generic filter `G` gives a sequence of embeddings `j_i : V →
M_i`, each induced by `G ∩ ℚ_{<δ_i}`, with factor embeddings and a limit model `N`, and `N` embeds
in the generic ultrapower of `V` by `G`. -/
theorem sec7_limit (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) {h : Suits none α}
    (G : Generic (towF none α h)) (hG : ctblGenSeq d ∈ G) :
    ∃ (h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i))
      (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi)))
      (N : Type u) (_ : L.Structure N) (jN : V ↪ₑ[L] N)
      (k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N), IsLimModel G h' G' N jN k ∧
      ∃ m : N ↪ₑ[L] (uf G).Ult, ∀ i hi f b, b ∈ G' i hi → IsFn f b →
        m (k i hi (cl (G' i hi) f)) = cl G f := by
  have h1 := (sec7_condition hd hα).2 G hG
  let G' : ∀ i hi, Generic (towF (some omega) (app d i) (suits_woodinSeq hd hi)) := fun i hi =>
    IsGen.generic (h1 i hi)
  obtain ⟨N, _, jN, k, h2, h3⟩ := exists_limModel hd G G' fun i hi b => Iff.rfl
  exact ⟨_, G', N, _, jN, k, h2, h3⟩

/-- **Section 7** (`sec7:symmetric`). One can force over `V[G]` to find a `V`-generic filter
`H ⊆ Col(ω, <λ)` such that the reals of `N` are the reals of the models `V[H ∩ Col(ω, <γ)]` for
`γ < λ`. The paper prints `Col(ω, λ)`. As in the proof of Theorem 6.2, the conditions are the
`V`-generic filters for `Col(ω, <γ)`, `γ < λ`, that belong to some `V[G_i]`, ordered by
extension. -/
theorem sec7_symmetric (hd : IsWoodinSeq d) (_hα : supSeq d ∈ α) {h : Suits none α}
    (G : Generic (towF none α h)) (_hG : ctblGenSeq d ∈ G)
    {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) : ∃ ℚ : ForcingNotion G.Ext, ∀ K : Generic ℚ,
      ∃ (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) (R : H.Ext),
        (∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x)) ∧ IsSymReals H R ∧
        (∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') ∧
        ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r' := by
  obtain ⟨ℚ, hℚ⟩ := hN.exists_symmetric hd (empty_mem_colP _)
  refine ⟨ℚ, fun K => ?_⟩
  obtain ⟨H, e, R, -, h1⟩ := hℚ K
  exact ⟨H, e, R, h1⟩

omit [Countable V] in
/-- **Section 7** (`sec7:limit-wf`). If `α` is a Woodin cardinal, then the limit model `N` is
wellfounded: it embeds in `Ult(V, G)`, which is wellfounded by Corollary 3.11. In terms of `V[G]`,
the model `N` is isomorphic to a transitive class. -/
theorem sec7_limit_wf (hW : IsWoodin α) (hd : IsWoodinSeq d) {h : Suits none α}
    (G : Generic (towF none α h)) {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) :
    ∃ π : N → G.Ext, (∀ x y, π x ∈ π y ↔ x ∈ y) ∧ ∀ x z, z ∈ π x → ∃ y, z = π y := by
  obtain ⟨-, π, hπ, -⟩ := corollary3_11 hW G
  obtain ⟨σ, -⟩ := hN.exists_collapse hd hπ
  exact ⟨σ, σ.mem_iff', σ.exists_eq'⟩

omit [Countable V] in
/-- **Section 7** (`sec7:limit-sharp`). If `α` is a Woodin cardinal, then `(ℝ^#)^N = (ℝ^N)^#`: the
sharp of the reals in the sense of the limit model `N` is the sharp, in `V[H]`, of the set `R` of
the reals of `N`. Here `V[H]` and `V[G]` are transitive classes of `V[G][K]`, and `R` is a set of
`V[H]` with the same reals as `N`, such as the set of the symmetric reals in `sec7_symmetric`. The
two sharps are given as sets of reals. Both `N` and `V[H]` contain all ordinals, so both sharps are
`R^#` in `V[G][K]`. -/
theorem sec7_limit_sharp (hW : IsWoodin α) (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    {h : Suits none α} (G : Generic (towF none α h))
    {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}
    (hN : IsLimModel G h' G' N jN k) {u : V} (hu : IsEnumHF u) {ℚ : ForcingNotion G.Ext}
    (K : Generic ℚ) (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) (R : H.Ext)
    (he : ∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x))
    (h1 : ∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r')
    (h2 : ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') :
    ∃ (B : H.Ext) (B' : N), IsSharp R B ∧ IsSharp (Rl N) B' ∧
      ∀ r r', r ∈ R → SameReal (fun x => K.chkEmb (G.chkEmb x)) jN (e r) r' →
        (r ∈ codeSet (H.chkEmb u) B ↔ r' ∈ codeSet (jN u) B') := by
  obtain ⟨σ, B, hσ, hB, hB'⟩ := hN.exists_sharps hW hd hα K H e he h1 h2
  obtain ⟨κ, -, -, hκ⟩ := hW.exists_isMeasurable hα
  obtain ⟨B₀, hB₀⟩ := sec7_jonsson (theorem2_4 hκ).1
  exact ⟨B, jN B₀, hB, (UP.map_iff (P := fun A c => IsSharp (Rl A) (c 0)) (by prove_up) jN
    ![B₀]).2 hB₀, fun r r' _ hr => codeSet_iff_of_sameReal (i := K.chkEmb.comp G.chkEmb) hσ
      (hB' B₀ hB₀) hu (he u) hr⟩

/-- **In the proof of `sec7_sharp`** for a Woodin cardinal `α`. For every `V`-generic filter `H` for
`Col(ω, <λ)` the sharp of the symmetric reals of `V[H]` contains the same sentences of `V` as `ℝ^#`.
For a given condition `q`, the filter `H` of `sec7_symmetric` can be chosen with `q ∈ H`. The
embedding `j : V → N` fixes the sentences of `V`, so by `sec7_limit_sharp` they belong to `ℝ^#` if
and only if they belong to the sharp of the symmetric reals. -/
theorem symSharp_of_isWoodin (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) (hW : IsWoodin α) :
    SymSharp (supSeq d) := fun B hB => symSharp_of_dense fun q hq => by
  have h : Suits none α := ⟨hW.1.isLim, hW.1.2.1, fun _ h => by cases h⟩
  obtain ⟨G, hG⟩ := exists_generic (towF none α h) (sec7_condition hd hα (h := h)).1
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨h', G', N, _, jN, k, hN, m, -⟩ := sec7_limit hd hα G hG
  have : IsZF N := by
    have : N ⊨ ZF := (jN.theory_model_iff ZF).1 models_ZF
    infer_instance
  obtain ⟨ℚ, hℚ⟩ := hN.exists_symmetric hd hq
  obtain ⟨p, hp⟩ := ℚ.isPoset.1
  obtain ⟨K, -⟩ := exists_generic ℚ hp
  obtain ⟨H, e, R, h1, h2, h3, h4, h5⟩ := hℚ K
  obtain rfl := h3.eq_symR (isLim_supSeq hd).1
  obtain ⟨σ, B', h6, h7, h8⟩ := hN.exists_sharps hW hd hα K H e h2 h4 h5
  refine ⟨H, h1, B', h7, fun z hz => ?_⟩
  have h9 : σ (jN z) = K.chkEmb (G.chkEmb z) :=
    map_sentence_eq (i := K.chkEmb.comp G.chkEmb) h6 hz
  rw [← e.mem_iff, h2, h8 B hB, ← h9, σ.mem_iff]
  exact (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) jN ![z, B]).symm

omit [Countable V] in
/-- `ℝ^#` exists if there is a Woodin cardinal or a completely Jónsson cardinal. -/
theorem exists_isSharp_Rl {β : V} (h : IsWoodin α ∨ IsComplJonsson α) (hβ : β ∈ α) :
    ∃ B, IsSharp (Rl V) B := by
  rcases h with h | h
  · obtain ⟨κ, -, -, hκ⟩ := h.exists_isMeasurable hβ
    exact sec7_jonsson (theorem2_4 hκ).1
  · exact sec7_jonsson h

/-- The comparison of `ℝ^#` with the sharp of the symmetric reals, for a completely Jónsson cardinal
`α`, in `V` and in small extensions of `V`. -/
theorem symSharp_of_isComplJonsson (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsComplJonsson α) {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs (app d ∅))
    (hR : ℚ.R ∈ Vs (app d ∅)) (G : Generic ℚ) : SymSharp (supSeq d) ∧
      SymSharp (supSeq (G.chkEmb d)) ∧ ∃ B, IsSharp (Rl G.Ext) B := by
  sorry

/-- **Section 7** (`sec7:sharp`). If `α` is a Woodin cardinal or a completely Jónsson cardinal, so
that `N` is wellfounded enough, and `V[H]` is a generic extension by a partial order of cardinality
less than `λ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`. -/
theorem sec7_sharp (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) (h : IsWoodin α ∨ IsComplJonsson α)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P (supSeq d)) (H : Generic ℙ) :
    ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧ ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  have hl := hd.isLimWoodin
  have hαO : IsOrd α := h.elim (fun h => h.1.isLim.1) fun h => h.1.isLim.1
  -- a copy of the partial order in `V_λ`, and the Woodin cardinals above it
  obtain ⟨ℚ, hPQ, hQ, hR⟩ := exists_small_copy hl.isLim hP
  obtain ⟨G, E, hE, hE'⟩ := hPQ.exists_ext H
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have h1 := (mem_Vs hl.isLim.1).1 (opair_mem_Vs hl.isLim hQ hR)
  obtain ⟨d₁, hd₁, h2, h3⟩ := exists_woodinSeq hl.isLim.1 hl.woodin h1
  have hT := isTrans_Vs (isOrd_woodinSeq hd₁ empty_mem_omega)
  have h4 : upair ℚ.P ℚ.R ∈ Vs (app d₁ ∅) :=
    hT _ ((mem_Vs (isOrd_woodinSeq hd₁ empty_mem_omega)).2 h2) _ (by simp [opair])
  have hQ₁ : ℚ.P ∈ Vs (app d₁ ∅) := hT _ h4 _ (by simp)
  have hR₁ : ℚ.R ∈ Vs (app d₁ ∅) := hT _ h4 _ (by simp)
  have hα₁ : supSeq d₁ ∈ α := (isOrd_supSeq hd₁).mem_of_subset_of_mem hαO h3 hα
  have hd₂ := hd₁.chk G hQ₁ hR₁
  have h5 : SymSharp (supSeq d₁) ∧ SymSharp (G.chkEmb (supSeq d₁)) ∧
      (∃ B, IsSharp (Rl V) B) ∧ ∃ B', IsSharp (Rl G.Ext) B' := by
    have h6 : Vs (app d₁ ∅) ⊆ Vs α := Vs_mono (isOrd_woodinSeq hd₁ empty_mem_omega) hαO
      (Subset.trans (woodinSeq_subset_supSeq hd₁ empty_mem_omega) (hαO.1 _ hα₁))
    rw [chkEmb_supSeq]
    rcases h with hW | hJ
    · have hW' := isWoodin_chk G hW (h6 _ hQ₁) (h6 _ hR₁)
      obtain ⟨κ, -, -, hκ⟩ := hW.exists_isMeasurable hα
      obtain ⟨κ', -, -, hκ'⟩ := hW'.exists_isMeasurable (G.chkEmb.mem_iff.2 hα)
      exact ⟨symSharp_of_isWoodin hd₁ hα₁ hW, symSharp_of_isWoodin hd₂
        (by rw [← chkEmb_supSeq]; exact G.chkEmb.mem_iff.2 hα₁) hW',
        sec7_jonsson (theorem2_4 hκ).1, sec7_jonsson (theorem2_4 hκ').1⟩
    · obtain ⟨h7, h8, h9⟩ := symSharp_of_isComplJonsson hd₁ hα₁ hJ hQ₁ hR₁ G
      exact ⟨h7, h8, sec7_jonsson hJ, h9⟩
  obtain ⟨h6, h7, ⟨B, hB⟩, B₁, hB₁⟩ := h5
  obtain ⟨F, hF, hF'⟩ := exists_inv_of_surjective E hE'
  have hF₁ : Function.Surjective F := fun x => ⟨E x, hF x⟩
  have h8 : F (Rl G.Ext) = Rl H.Ext := F.map_Rl_eq fun x _ => hF₁ x
  refine ⟨B, hB, F B₁, h8 ▸ F.isSharp_map (fun x _ => hF₁ x) hB₁, fun z hz => ?_⟩
  have h9 : F (G.chkEmb z) = H.chkEmb z := by rw [← hE, hF]
  rw [← h9, F.mem_iff]
  have h10 := Vs_mono (isOrd_woodinSeq hd₁ empty_mem_omega) (isOrd_supSeq hd₁)
    (woodinSeq_subset_supSeq hd₁ empty_mem_omega)
  exact (mem_sharp_chk_iff hd₁.isLimWoodin (h10 _ hQ₁) (h10 _ hR₁) G h6 h7 hB hB₁
    (hB.2.1 _ hz)).1 hz

end Limit

/-- **Remark 6.4** (`rem:6.4-reals`), last sentences, for `L(ℝ)`. If `δ` is a limit of Woodin
cardinals and there is a measurable cardinal above `δ`, then no forcing of cardinality less than `δ`
can change the theory of `L(ℝ)`: the first `ω` Woodin cardinals above the cardinality of the forcing
have a supremum `λ ≤ δ`, and `sec7_sharp` applies to them. The paper claims this for the Chang
model, without a proof. -/
theorem remark6_4_reals {δ κ : V} (hδ : IsOrd δ)
    (hW : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) (hκ : δ ∈ κ) (hm : IsMeasurable κ)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ) (H : Generic ℙ) :
    classSub (InL (Rl V)) ≅[L] classSub (InL (Rl H.Ext)) := by
  obtain ⟨β, hβ, h1⟩ := hP
  obtain ⟨d, h2, h3, h4⟩ := exists_woodinSeq hδ hW hβ
  have h5 : β ∈ supSeq d := (mem_supSeq_iff h2).2 ⟨∅, empty_mem_omega, h3⟩
  have h6 : supSeq d ∈ κ := (isOrd_supSeq h2).mem_of_subset_of_mem hm.1.1 h4 hκ
  obtain ⟨B, h7, B', h8, h9⟩ := sec7_sharp h2 h6 (.inr (theorem2_4 hm).1) ⟨β, h5, h1⟩ H
  exact elementarilyEquivalent_of_isSharp h7 h8 H.chkEmb h9

/-! ### Consequences for the sets of reals of `L(ℝ)` -/

/-- **Section 8, last paragraphs** (`sec8:sharp-ub`). Suppose that `⟨δ_i : i < ω⟩` is an increasing
sequence of Woodin cardinals with the supremum `λ`, and that there is a Woodin cardinal or a
measurable cardinal above `λ`. Then `ℝ^#`, coded as a set of reals, is `<λ`-universally Baire. The
paper prints "`<δ`-universally Baire" for this conclusion, where `δ` is the first of the
cardinals. -/
theorem sec8_sharp_ub {d α B u : V} (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsMeasurable α) (hB : IsSharp (Rl V) B) (hu : IsEnumHF u) :
    IsUBLt (supSeq d) (codeSet u B) := by
  sorry

/-- **Section 8, last paragraphs** (`sec8:sets`). Under the hypotheses of `sec8_sharp_ub`, every set
of reals in `L(ℝ)` is `<λ`-universally Baire, and thus `<λ`-homogeneously Suslin. -/
theorem sec8_sets {d α A : V} (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsMeasurable α) (hA : InL (Rl V) A) (hAR : A ⊆ Rl V) :
    IsUBLt (supSeq d) A ∧ IsHomSuslinLt (supSeq d) A := by
  obtain ⟨B, hB⟩ := exists_isSharp_Rl (h.imp_right fun h => (theorem2_4 h).1) hα
  obtain ⟨u, hu⟩ := exists_isEnumHF (V := V)
  obtain ⟨F, hF, rfl⟩ := sec8_preimage hB hu hA hAR
  have h1 := IsUBLt.pre (sec8_sharp_ub hd hα h hB hu) hF
  have hl := hd.isLimWoodin
  have h0 : supSeq d ≠ ∅ := nonempty_iff.2 ⟨_, hl.omega_mem⟩
  exact ⟨h1, (remark8_6_limit hl.isLim.1 h0 hl.woodin).1
    ((remark8_12_limit hl.isLim.1 h0 hl.woodin).2 h1)⟩

end Larson2012
