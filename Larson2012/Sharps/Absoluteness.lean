module

public import Larson2012.Sharps.TheoryOfReals
public import Larson2012.Sharps.SymmetricReals
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.SymmetricSharps
public import Larson2012.Sharps.ChangSharp
public import Larson2012.Sharps.GroundSymmetric
public import Larson2012.Sharps.IntermediateSharps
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

omit [Countable V] in
/-- `ℝ^#` exists if there is a Woodin cardinal or a completely Jónsson cardinal. -/
theorem exists_isSharp_Rl {α β : V} (h : IsWoodin α ∨ IsComplJonsson α) (hβ : β ∈ α) :
    ∃ B, IsSharp (Rl V) B := by
  rcases h with h | h
  · obtain ⟨κ, -, -, hκ⟩ := h.exists_isMeasurable hβ
    obtain ⟨_, -, -, hB⟩ := sec7_jonsson (theorem2_4 hκ).1
    exact ⟨_, hB⟩
  · obtain ⟨_, -, -, hB⟩ := sec7_jonsson h
    exact ⟨_, hB⟩

/-- **Section 7** (`sec7:woodin-limit`). If `δ` is a Woodin limit of Woodin cardinals and `V[H]` is
a generic extension by a partial order of cardinality less than `δ`, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`.
Since `ℝ^#` is a definable element of the Chang model (`sec7_chang`), that a sentence belongs to it
is a statement about the Chang model, with the sentence as a parameter. The argument of Remark 6.4
applies to these statements, because the generic embedding fixes the sentences of the language. -/
theorem sec7_woodinLimit {δ : V} (hδ : IsWoodinLim δ) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ)
    (H : Generic ℙ) : ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧
      ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  obtain ⟨ℚ, G, F, hQ, hR, hF, hF'⟩ := exists_small_ext hδ.1.1.isLim hP H
  obtain ⟨B, hB⟩ := exists_isSharp_Rl (.inl hδ.1) hδ.1.1.2.1
  obtain ⟨B₁, hB₁⟩ := exists_isSharp_Rl (.inl (hδ.chk hQ hR G).1) (G.chkEmb.mem_iff.2 hδ.1.1.2.1)
  refine ⟨B, hB, F B₁, F.isSharp_Rl_of_surjective hF' hB₁, fun z hz => ?_⟩
  rw [← hF, F.mem_iff, ← relP_chang_sharp_iff hB₁]
  exact (relP_chang_sentence_iff_of_mem_Vs (by prove_up) hδ hQ hR G (hB.2.1 z hz)).1
    ((relP_chang_sharp_iff hB).2 hz)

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
  have h1 := hd.isLim_supSeq.1
  have hZ : Vs (succ (supSeq d)) ∈ Vs α := Vs_mem_Vs h.lim (h.lim.2.2 _ hα)
  obtain ⟨h2, h3⟩ := mem_tow_of_isStatIn h.lim hZ (fun X hX => (mem_inter.1 hX).2)
    (exercise5_3_countable hd)
  have h4 : ctblGenSeq d ∈ tow none α := tow_some_subset_none α _ h2
  refine ⟨h4, fun G hG i hi => ?_⟩
  have h5 := hd.isLim_supSeq.2 _ hi
  have h6 : app d i ∈ α := h.lim.1.1 _ hα _ h5
  have h7 : tow (some omega) (app d i) ⊆ tow none α := fun b hb =>
    tow_some_subset_none α _ (tow_subset_tow h.lim.1 h6 _ hb)
  have h8 : Vs (app d i) ⊆ Vs (succ (supSeq d)) :=
    Vs_mono (isOrd_woodinSeq hd hi) h1.1.succ fun z hz => mem_succ.2 (.inl (h1.1.1 _ h5 _ hz))
  have h9 : ∀ D, Predense (tow (some omega) (app d i)) D → D ⊆ Vs (app d i) := fun D hD b hb =>
    (mem_tow.1 (hD.1 b hb)).1
  refine (isGen_restrict_iff G (hd.2.1 i hi).suits h7).2 fun D hD => ?_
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
  let G' : ∀ i hi, Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits) := fun i hi =>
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
  obtain ⟨B₀, hB₀⟩ := exists_isSharp_Rl (.inl hW) hα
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
  obtain rfl := h3.eq_symReals hd.isLim_supSeq.1.1
  obtain ⟨σ, B', h6, h7, h8⟩ := hN.exists_sharps hW hd hα K H e h2 h4 h5
  refine ⟨H, h1, B', h7, fun z hz => ?_⟩
  have h9 : σ (jN z) = K.chkEmb (G.chkEmb z) :=
    map_sentence_eq (i := K.chkEmb.comp G.chkEmb) h6 hz
  rw [← e.mem_iff, h2, h8 B hB, ← h9, σ.mem_iff]
  exact (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) jN ![z, B]).symm

/-- **In the proof of `sec7_sharp`** for a completely Jónsson cardinal `α`: the comparison of `ℝ^#`
with the sharp of the symmetric reals, in `V` and in small extensions of `V`. The sets
`V_{η+1} ∖ ω`, `η < α`, have theories of remarkable indiscernibles, and these give the theories for
the sets of constants of the extension. -/
theorem symSharp_of_isComplJonsson (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsComplJonsson α) {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs (app d ∅))
    (hR : ℚ.R ∈ Vs (app d ∅)) (G : Generic ℚ) : SymSharp (supSeq d) ∧
      SymSharp (supSeq (G.chkEmb d)) ∧ ∃ B, IsSharp (Rl G.Ext) B := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hκ := h.1
  have hL := hκ.1.1
  have hE : ∀ η, η ∈ α → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S := fun η hη hωη =>
    h.exists_isEMTheory (mem_Vs'.2 ⟨_, hL.2.2 _ hη, fun z hz => (mem_sdiff.1 hz).1⟩)
      (isBase_Vs_succ (hL.1.mem hη) hωη)
  have h1 : Vs (app d ∅) ⊆ Vs α := Vs_mono (isOrd_woodinSeq hd empty_mem_omega) hL.1
    (Subset.trans (woodinSeq_subset_supSeq hd empty_mem_omega) (hL.1.1 _ hα))
  have hκ' := G.isInacc_chk hκ (h1 _ hP)
  have hE' := fun {A : G.Ext} => exists_isEMTheory_ext (A := A) hκ hE (h1 _ hP) (h1 _ hR) G
  refine ⟨symSharp_of_isEMTheory hd hκ hα hE, symSharp_of_isEMTheory (hd.chk G hP hR) hκ'
    (chkEmb_supSeq G d ▸ G.chkEmb.mem_iff.2 hα) fun η hη hωη => hE' (mem_Vs'.2 ⟨_,
      hκ'.1.1.2.2 _ hη, fun z hz => (mem_sdiff.1 hz).1⟩) (isBase_Vs_succ (hκ'.1.1.1.mem hη) hωη),
    ?_⟩
  have h2 := ord_mem_Vs hκ'.1.1 hκ'.2.1
  have hRl : IsRealsOf (Rl G.Ext) := ⟨Subset.refl _, fun _ hx _ => hx⟩
  obtain ⟨B, hB⟩ := hE' (isTrans_mem_Vs hκ'.1.1 (fun x hx => mem_power.2 (mem_Rl.1 hx).1)
    (power_mem_Vs hκ'.1.1 (prod_mem_Vs hκ'.1.1 h2 h2))) hRl.isBase
  exact ⟨B, isSharp_iff.2 ⟨hRl, hB⟩⟩

/-- In `V` and in the extensions by partial orders of `V_{δ_0}`, the sharp of the reals exists and
agrees with the sharp of the symmetric reals. -/
theorem symSharp_chk (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsComplJonsson α) {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs (app d ∅))
    (hR : ℚ.R ∈ Vs (app d ∅)) (G : Generic ℚ) : SymSharp (supSeq d) ∧
      SymSharp (G.chkEmb (supSeq d)) ∧ ∃ B, IsSharp (Rl G.Ext) B := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  rcases h with hW | hJ
  · have hαO : IsOrd α := hW.1.isLim.1
    have h1 : Vs (app d ∅) ⊆ Vs α := Vs_mono (isOrd_woodinSeq hd empty_mem_omega) hαO
      (Subset.trans (woodinSeq_subset_supSeq hd empty_mem_omega) (hαO.1 _ hα))
    have hW' := isWoodin_chk G hW (h1 _ hP) (h1 _ hR)
    have hα' := G.chkEmb.mem_iff.2 hα
    refine ⟨symSharp_of_isWoodin hd hα hW, ?_, exists_isSharp_Rl (.inl hW') hα'⟩
    rw [chkEmb_supSeq] at hα' ⊢
    exact symSharp_of_isWoodin (hd.chk G hP hR) hα' hW'
  · rw [chkEmb_supSeq]
    exact symSharp_of_isComplJonsson hd hα hJ hP hR G

/-- **Section 7** (`sec7:sharp`). If `α` is a Woodin cardinal or a completely Jónsson cardinal, and
`V[H]` is a generic extension by a partial order of cardinality less than `λ`, then
`(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`. For a Woodin cardinal `α` the limit model `N` is wellfounded enough, and
`(ℝ^#)^N = (ℝ^N)^#` (`symSharp_of_isWoodin`).

Departure from the paper: the paper gives no argument that `N` is wellfounded enough when `α` is
completely Jónsson. In this case the generic embedding is replaced by the collapses of two countable
elementary submodels `X ≺ Y` of a level of `V`, where `X` captures the predense sets of the towers
`ℚ_{<δ_i}` as in the condition of `sec7_condition` (`symSharp_of_isEMTheory`). -/
theorem sec7_sharp (hd : IsWoodinSeq d) (hα : supSeq d ∈ α) (h : IsWoodin α ∨ IsComplJonsson α)
    {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P (supSeq d)) (H : Generic ℙ) :
    ∃ B, IsSharp (Rl V) B ∧ ∃ B', IsSharp (Rl H.Ext) B' ∧ ∀ z, z ∈ B → H.chkEmb z ∈ B' := by
  have hl := hd.isLimWoodin
  have hαO : IsOrd α := h.elim (fun h => h.1.isLim.1) fun h => h.1.isLim.1
  -- a copy of the partial order in `V_λ`, and the Woodin cardinals above it
  obtain ⟨ℚ, G, F, hQ, hR, hF, hF'⟩ := exists_small_ext hl.isLim hP H
  have h1 := (mem_Vs hl.isLim.1).1 (opair_mem_Vs hl.isLim hQ hR)
  obtain ⟨d₁, hd₁, h2, h3⟩ := exists_woodinSeq hl.isLim.1 hl.woodin h1
  have hT := isTrans_Vs (isOrd_woodinSeq hd₁ empty_mem_omega)
  have h4 : upair ℚ.P ℚ.R ∈ Vs (app d₁ ∅) :=
    hT _ ((mem_Vs (isOrd_woodinSeq hd₁ empty_mem_omega)).2 h2) _ (by simp [opair])
  have hQ₁ : ℚ.P ∈ Vs (app d₁ ∅) := hT _ h4 _ (by simp)
  have hR₁ : ℚ.R ∈ Vs (app d₁ ∅) := hT _ h4 _ (by simp)
  have hα₁ : supSeq d₁ ∈ α := hd₁.isLim_supSeq.1.1.mem_of_subset_of_mem hαO h3 hα
  obtain ⟨h6, h7, B₁, hB₁⟩ := symSharp_chk hd₁ hα₁ h hQ₁ hR₁ G
  obtain ⟨B, hB⟩ := exists_isSharp_Rl h hα
  refine ⟨B, hB, F B₁, F.isSharp_Rl_of_surjective hF' hB₁, fun z hz => ?_⟩
  rw [← hF, F.mem_iff]
  have h10 := Vs_mono (isOrd_woodinSeq hd₁ empty_mem_omega) hd₁.isLim_supSeq.1.1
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
  have h5 : β ∈ supSeq d := h2.mem_supSeq.2 ⟨∅, empty_mem_omega, h3⟩
  have h6 : supSeq d ∈ κ := h2.isLim_supSeq.1.1.mem_of_subset_of_mem hm.1.1 h4 hκ
  obtain ⟨B, h7, B', h8, h9⟩ := sec7_sharp h2 h6 (.inr (theorem2_4 hm).1) ⟨β, h5, h1⟩ H
  exact elementarilyEquivalent_of_isSharp h7 h8 H.chkEmb h9

/-! ### Consequences for the sets of reals of `L(ℝ)` -/

/-- **Section 8, last paragraphs** (`sec8:hypotheses`). The hypotheses of the Tree Production Lemma
for a Woodin cardinal `δ` below the Woodin cardinals `δ_i`, `i < ω`, with the supremum `λ` below a
Woodin cardinal or a measurable cardinal. Let `φ(r, y)` be the formula "`r ∈ ℝ^#`", for the coding
of sentences by reals with the enumeration `y`, and `ψ(r, x)` the formula "`r ∈ (ℝ*)^#` after
forcing with `Col(ω, <λ)`", where `ℝ*` is the set of the symmetric reals. For each real `r` of an
extension `V[G]` by `ℚ_{<δ}`, `M ⊨ φ(r, j(y))` if and only if `V[r] ⊨ ψ(r, x)`. The model `M` has
the reals and the ordinals of `V[G]`, so that it computes the sharp of the reals of `V[G]`. This
sharp and the sharp of the reals of `V[r]` agree with the sharps of the symmetric reals of
extensions by `Col(ω, <λ)`, and these are the same for `V[r]` and `V[G]`. -/
theorem sec8_hypotheses {d α δ u : V} (hd : IsWoodinSeq d) (hδ : IsWoodin δ) (hδd : δ ∈ app d ∅)
    (hα : supSeq d ∈ α) (h : IsWoodin α ∨ IsMeasurable α) (hu : IsEnumHF u)
    {hs : Suits (some omega) δ} (G : Generic (towF (some omega) δ hs)) (r : G.Ext)
    (r' : (uf G).Ult) (hr : IsRealOf G r r') [IsZFC (Adj G r)] (r₀ l₀ u₀ : Adj G r)
    (h1 : r₀.val = r) (h2 : l₀.val = G.chkEmb (supSeq d)) (h3 : u₀.val = G.chkEmb u) :
    (∃ B, IsSharp (Rl (uf G).Ult) B ∧ r' ∈ codeSet ((uf G).j u) B) ↔
      ∀ H : Generic (levyCol l₀), ∃ R B, IsSymReals H R ∧ IsSharp R B ∧
        H.chkEmb r₀ ∈ codeSet (H.chkEmb u₀) B := by
  have hl := hd.isLimWoodin
  have h' : IsWoodin α ∨ IsComplJonsson α := h.imp_right fun h => (theorem2_4 h).1
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have : Countable (Adj G r) := Subtype.countable
  -- `V[r]` is a generic extension `V[K]`
  obtain ⟨τ, rfl⟩ := G.val_surjective r
  have hrX : G.val τ ⊆ G.chkEmb (prod omega omega) := by
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hr.1).1
  let K := subGen G τ
  have : Countable K.Ext := inferInstanceAs (Countable (Quotient _))
  let f : K.Ext ≃[L] Adj G (G.val τ) := adjEquiv hrX
  obtain ⟨r₁, h4⟩ := exists_subEmb_eq hrX
  have hr₀ : f r₁ = r₀ := Subtype.ext ((adjEquiv_val hrX r₁).trans (h4.trans h1.symm))
  have hx : ∀ (x : V) (x₀ : Adj G (G.val τ)), x₀.val = G.chkEmb x → f (K.chkEmb x) = x₀ :=
    fun x x₀ hx₀ => Subtype.ext ((adjEquiv_val hrX _).trans ((subEmb_chk G τ x).trans hx₀.symm))
  have hr₁ : r₁ ∈ Rl K.Ext := (subEmb G τ).mem_Rl_iff.1 (h4 ▸ hr.1)
  -- the sharps in `V[K]` and in `V[G]`
  obtain ⟨hP, hR⟩ := towF_mem_Vs (h := hs) (isLim_woodinSeq hd empty_mem_omega) hδd
  obtain ⟨hP', hR'⟩ := subF_mem_Vs (τ := τ) (isLim_woodinSeq hd empty_mem_omega) hP
  obtain ⟨B₀, hB₀⟩ := exists_isSharp_Rl h' hα
  obtain ⟨-, h5, B₁, hB₁⟩ := symSharp_chk hd hα h' hP hR G
  obtain ⟨-, h6, B₂, hB₂⟩ := symSharp_chk hd hα h' hP' hR' K
  have hu' := K.chkEmb.isEnumHF_map hu
  have h7 := Vs_mono (isOrd_woodinSeq hd empty_mem_omega) hd.isLim_supSeq.1.1
    (woodinSeq_subset_supSeq hd empty_mem_omega) _ hP
  obtain ⟨ψ, hψ⟩ := exists_forcedCode_formula.{u}
  have h8 : HoldsAt ψ r₁ (opair (K.chkEmb (supSeq d)) (K.chkEmb u)) ↔
      HoldsAt ψ r₀ (opair l₀ u₀) := by
    rw [← hr₀, ← hx _ _ h2, ← hx _ _ h3]
    exact (UP.map_iff (P := fun _ c => HoldsAt ψ (c 0) (opair (c 1) (c 2))) (by prove_up)
      f.toElementaryEmbedding ![r₁, K.chkEmb (supSeq d), K.chkEmb u]).symm
  have h9 : decode (G.chkEmb u) (G.val τ) = subEmb G τ (decode (K.chkEmb u) r₁) := by
    rw [EndEmb.map_decode, subEmb_chk, h4]
  refine (mem_codeSet_ult_iff hδ G hu hB₀ hB₁ hr).trans ?_
  rw [h9, ← mem_sharp_subEmb_iff hl h7 G h6 h5 hB₂ hB₁ (decode_mem_sentences hu' hr₁),
    ← forall_mem_codeSet_iff h6 hB₂ hu' hr₁, ← hψ, h8, hψ]
  refine forall_symReals_iff ((adjEmb G _).isOrd_iff.1 ?_)
  exact (iff_of_eq (congrArg IsOrd h2)).2 (G.chkEmb.isOrd_iff.2 hd.isLim_supSeq.1.1)

/-- **Section 8, last paragraphs** (`sec8:sharp-ub`). Suppose that `⟨δ_i : i < ω⟩` is an increasing
sequence of Woodin cardinals with the supremum `λ`, and that there is a Woodin cardinal or a
measurable cardinal above `λ`. Then `ℝ^#`, coded as a set of reals, is `<λ`-universally Baire. The
paper prints "`<δ`-universally Baire" for this conclusion, where `δ` is the first of the
cardinals. -/
theorem sec8_sharp_ub {d α B u : V} (hd : IsWoodinSeq d) (hα : supSeq d ∈ α)
    (h : IsWoodin α ∨ IsMeasurable α) (hB : IsSharp (Rl V) B) (hu : IsEnumHF u) :
    IsUBLt (supSeq d) (codeSet u B) := fun l hl hlc => by
  have hlW := hd.isLimWoodin
  have hαO : IsOrd α := h.elim (fun h => h.1.isLim.1) fun h => h.isInacc.isLim.1
  -- a Woodin cardinal `δ > l`, and the Woodin cardinals above it
  obtain ⟨δ, hlδ, hδl, hδ⟩ := hlW.woodin l hl
  obtain ⟨d₁, hd₁, h1, h2⟩ := exists_woodinSeq hlW.isLim.1 hlW.woodin hδl
  have hα₁ : supSeq d₁ ∈ α := hd₁.isLim_supSeq.1.1.mem_of_subset_of_mem hαO h2 hα
  have hs := suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1
  -- the formulas
  obtain ⟨φ, hφ⟩ := exists_holdsAt (Z := fun M (r y : M) => ∃ B, IsSharp (Rl M) B ∧
    r ∈ codeSet y B) (by prove_up)
  obtain ⟨ψ, hψ⟩ := exists_forcedCode_formula.{u}
  obtain ⟨γ, S, T, hγ, hS, hT, h3, h4⟩ := theorem8_15 hδ (h := hs) φ ψ (opair (supSeq d₁) u) u
    fun G r r' hr r₀ x₀ hr₀ hx₀ => by
      have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
      have : Countable (Adj G r) := Subtype.countable
      have : IsZFC (Adj G r) := (remark8_15_model G (X := prod omega omega) (by
        rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hr.1).1)).1
      let l₀ : Adj G r := ⟨_, inAdj_chk G r (supSeq d₁)⟩
      let u₀ : Adj G r := ⟨_, inAdj_chk G r u⟩
      have h5 : x₀ = opair l₀ u₀ := (adjEmb G r).inj <| by
        rw [(adjEmb G r).map_opair]; exact hx₀.trans (G.chkEmb.map_opair _ _)
      have h6 : IsOrd l₀ :=
        (adjEmb G r).isOrd_iff.1 (G.chkEmb.isOrd_iff.2 hd₁.isLim_supSeq.1.1 : IsOrd (l₀ : G.Ext))
      refine (hφ ⟨(uf G).Ult⟩ r' ((uf G).j u)).trans ((sec8_hypotheses hd₁ hδ h1 hα₁ h hu G r r' hr
        r₀ l₀ u₀ hr₀ rfl rfl).trans ?_)
      rw [← forall_symReals_iff h6, ← hψ, h5]
      rfl
  refine ⟨γ, S, T, hγ, hS, hT, ?_, fun ℙ hP => h4.of_extIn hγ hS hT
    (extIn_levyCol hδ.1.1.isCard ⟨l, hlδ, hP⟩)⟩
  rw [h3]
  refine SetModel.ext fun r => ?_
  refine Iff.trans ?_ (mem_sep (P := fun r => HoldsAt φ r u)).symm
  rw [hφ ⟨V⟩]
  exact ⟨fun hr => ⟨((mem_sep).1 hr).1, B, hB, hr⟩,
    fun ⟨_, B', hB', hr⟩ => sec7_unique hB' hB ▸ hr⟩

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
