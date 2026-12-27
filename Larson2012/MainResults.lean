module

public import Larson2012.Sharps.Determinacy
public import Larson2012.Basic.Forcing.Isomorphisms
public import Larson2012.Basic.SetTheory.CountableSubmodel
public import Larson2012.Wellfoundedness.CollapsedUltrapower
public import Larson2012.ForcingApplications.Examples

/-!
# The main results

The main results of the paper for an arbitrary generic extension `W = V[G]`, given by its defining
property `IsGenExt G W i`, and an arbitrary collapse `π` of the generic ultrapower, given by the
property `IsUltMap G i π`. The sections of the library prove them for the extension `G.Ext` that is
built from names and for the ultrapower `(uf G).Ult`.

* `main_exists_gen`, `main_exists_genExt`: the existence of generic filters and generic extensions.
* `main_sat_code`: satisfaction inside `V` is truth in Mathlib's first-order logic.
* `main_inL_least`, `main_chang_least`, `main_adjoin_least`: the classes `L(X)`, `L(Ord^ω)` and
  `V[r]` are the least transitive class models of ZF that contain the ordinals and `X`, the
  `ω`-sequences of ordinals, and `V` and `r`.
* `main_genExt_countable`: a generic extension of a countable model is countable.
* `main_countable_tower`: the generic ultrapower by `ℚ_{<δ}`, for a Woodin cardinal `δ`, has a
  collapse that contains the reals of `V[G]`.
* `main_theorem2_4`, `main_theorem3_10`, `main_corollary3_11`, `main_theorem4_5`, `main_lemma5_1`,
  `main_theorem6_2`, `main_remark6_4`, `main_theorem8_15`: the results with these numbers.
* `main_sec7_ad`: Woodin's theorem that infinitely many Woodin cardinals below a measurable cardinal
  imply the Axiom of Determinacy in `L(ℝ)`, from Section 7.

Remark 6.4 and the theorem on determinacy hold for all models `V` of ZFC. They are proved first for
countable models, where generic filters exist, and `V` has a countable elementary submodel that
contains the given cardinals and partial orders.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- The model `V[r]`, for an element `r` of a generic extension `W` of `V` with the embedding
`i : V → W`: the union of the classes `L(V_α, r)` for the ordinals `α` of `V`. If `r` is a subset of
`V`, then it is the least transitive class of `W` that contains `V` and `r` and satisfies ZFC. -/
def adjoin {V : Type u} [L.Structure V] [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (i : V → W)
    (r : W) : L.Substructure W :=
  classSub fun z => ∃ α, IsOrd α ∧ InL (opair (i (Vs α)) r) z

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The full tower `ℙ_{<α}` is defined for the limit ordinals `α > ω`. -/
theorem suits_none_of_isLim {α : V} (hα : IsLim α) (hω : omega ∈ α) : Suits none α :=
  ⟨hα, hω, fun _ h => by cases h⟩

/-- The countable tower `ℚ_{<δ}` is defined for an inaccessible cardinal `δ`. -/
theorem _root_.SetModel.IsInacc.suits_omega {δ : V} (hδ : IsInacc δ) : Suits (some omega) δ :=
  ⟨hδ.1.1, hδ.2.1, fun κ hκ => by
    cases hκ
    exact ⟨isCard_omega, Subset.refl _, fun h => not_power_leC omega ((leC_of_subset fun x hx =>
      isTrans_Vs hδ.1.1.1 _ (power_mem_Vs hδ.1.1 (ord_mem_Vs hδ.1.1 hδ.2.1)) x hx).trans h)⟩⟩

/-- If one collapse of the ultrapower by the filter of a tower exists, then the maps with the
property `IsUltMap` exist, and they are the collapse. -/
theorem IsCollOf.exists_isUltMap {o : Option V} {α : V} {h : Suits o α} {G : Generic (towF o α h)}
    {ρ : (uf G).Ult → G.Ext} (hρ : IsCollOf G ρ) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G.carrier W i) (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x) :
    (∃ π, IsUltMap G.carrier i π ∧
      ∀ π', IsUltMap G.carrier i π' → ∀ f, IsFnOn G.carrier f → π' f = π f) ∧
    ∀ π, IsUltMap G.carrier i π → ∀ f, IsFnOn G.carrier f → π f = e (ρ (cl G f)) := by
  have h1 : IsUltMap G.carrier i fun f => e (ρ (cl G f)) := hρ.isUltMap e he fun _ _ => rfl
  have h2 : ∀ π, IsUltMap G.carrier i π → ∀ f, IsFnOn G.carrier f → π f = e (ρ (cl G f)) :=
    fun π hπ f hf => IsUltMap.eq_of_isFnOn hW.emb (fun _ => rfl) (P := tow o α)
      (fun a ha => gen_mem_tow ha) (hW.minimal.imp fun _ h => h.1) h1 hπ hf
  exact ⟨⟨_, h1, h2⟩, h2⟩

/-- An isomorphism of models restricts to an isomorphism of their Chang models. -/
def changEquiv {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : W ≃[L] U) :
    Chang W ≃[L] Chang U :=
  classSubEquiv e fun x => up_equiv (P := fun _ c => ∃ β, IsOrd β ∧ InL (funcs omega β) (c 0))
    (by prove_up) e ![x]

/-- Over a countable model every condition `p` of a partial order belongs to a generic filter. -/
theorem main_exists_gen [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G :=
  let ⟨G, hG⟩ := exists_generic ⟨P, R, hP⟩ hp
  ⟨G.carrier, G.isGen, hG⟩

/-- Every generic filter `G` on a partial order has a generic extension `V[G]`. -/
theorem main_exists_genExt {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  exact ⟨hG'.generic.Ext, inferInstance, inferInstance, hG'.generic.chkEmb, hG'.generic.isGenExt⟩

/-- The sequence of the values of `a`, as a set of `V`. -/
theorem foldl_snoc_eq_sq {U : Type u} [L.Structure U] [IsZF U] {n : ℕ} (a : Fin n → U) :
    Fin.foldl n (fun s i => snoc s (a i)) ∅ = sq a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.foldl_succ_last, ih]; rfl

/-- Satisfaction in a set `M` of `V` is truth in Mathlib's first-order logic. Every formula `φ` with
`n` free variables has a code `c ∈ V_ω` such that for every `M` and all `a₀, ..., aₙ₋₁ ∈ M` the
sequence `⟨a₀, ..., aₙ₋₁⟩` belongs to `Sat M c` if and only if `φ(a₀, ..., aₙ₋₁)` is true in the
structure `(M, ∈)`. For a sentence `φ`, this says that `∅ ∈ Sat M c` if and only if `M ⊨ φ`. -/
theorem main_sat_code {U : Type u} [L.Structure U] [IsZF U] {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    ∃ c : U, c ∈ Vs (omega : U) ∧ ∀ (M : U) (a : Fin n → classSub fun x => x ∈ M),
      Fin.foldl n (fun s i => snoc s (a i : U)) ∅ ∈ Sat M c ↔ φ.Realize Empty.elim a := by
  refine ⟨code φ, code_mem_Vs φ, fun M a => ?_⟩
  rw [foldl_snoc_eq_sq, sq_mem_Sat φ fun i => (a i).2]
  exact rIn_iff φ a

/-- The class `L(X)` is the least transitive class that satisfies ZF and contains the ordinals and
`X`. -/
theorem main_inL_least {U : Type u} [L.Structure U] [IsZF U] (X : U) :
    (IsZF (classSub (InL X)) ∧ (∀ x y, InL X x → y ∈ x → InL X y) ∧ (∀ α, IsOrd α → InL X α) ∧
      InL X X) ∧
    ∀ N : U → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      N X → ∀ x, InL X x → N x := by
  refine ⟨⟨inferInstance, fun x y h hy => h.mem hy, fun α hα => InL.ord X hα, inL_self X⟩,
    fun N _ hN hO hX x hx => ?_⟩
  obtain ⟨y, rfl⟩ := (classEmb hN).exists_of_inL (X := ⟨X, hX⟩)
    (fun α hα => ⟨⟨α, hO α hα⟩, rfl⟩) hx
  exact y.2

/-- **Theorem 2.4.** Measurable cardinals are completely Jónsson, and are limits of completely
Jónsson cardinals. -/
theorem main_theorem2_4 {κ : V} (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l :=
  theorem2_4 hκ

/-- **Theorem 3.10.** Suppose that `δ` is a Woodin cardinal, and let `D_ξ` (`ξ < δ`) be predense
subsets of `ℙ_{<δ}`. Then there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is
semi-proper for each `ξ < λ`. -/
theorem main_theorem3_10 {δ D : V} (hδ : IsWoodin δ)
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) :=
  theorem3_10 hδ hD

/-- **Corollary 3.11** for a generic filter `G` on the forcing notion `towF none δ h`. -/
theorem corollary3_11_ultM {δ : V} (hδ : IsWoodin δ) {h : Suits none δ}
    (G : Generic (towF none δ h)) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G.carrier W i) :
    (∃ π, IsUltMap G.carrier i π ∧
      ∀ π', IsUltMap G.carrier i π' → ∀ f, IsFnOn G.carrier f → π' f = π f) ∧
    ∀ π, IsUltMap G.carrier i π →
      ∃ (_ : IsZFC (ultM G.carrier π)) (j : V ↪ₑ[L] ultM G.carrier π),
      (∀ x, IsJ G.carrier π x (j x)) ∧ (j δ : W) = i δ ∧
      (∀ γ, γ ∈ δ → ∀ s : W, IsFn s (i γ) → (∀ y, y ∈ ran s → y ∈ ultM G.carrier π) →
        s ∈ ultM G.carrier π) ∧
      ∀ x : W, x ∈ Vs (i δ) ↔ ∃ y : ultM G.carrier π, y ∈ Vs (j δ) ∧ (y : W) = x := by
  obtain ⟨e, he⟩ := hW.exists_equiv
  obtain rfl : (fun x => e (G.chkEmb x)) = i := funext he
  obtain ⟨-, ρ, hρ, h1, h2, h3⟩ := corollary3_11 hδ G
  obtain ⟨h4, h5⟩ := hρ.exists_isUltMap hW e he
  refine ⟨h4, fun π hπ => ?_⟩
  obtain ⟨t, ht⟩ := hρ.exists_ultM_equiv e (h5 π hπ)
  obtain ⟨j, hj, hj'⟩ := exists_elementary_ultM t e ht (h5 π hπ)
  have hZ : IsZFC (ultM G.carrier π) := IsZFC.of_equiv t
  have hmem : ∀ y : W, y ∈ ultM G.carrier π ↔ ∃ u, y = e (ρ u) := fun y =>
    ⟨fun hy => by
      obtain ⟨u, hu⟩ := t.surjective ⟨y, hy⟩
      exact ⟨u, by rw [← ht, hu]⟩, fun ⟨u, hu⟩ => by rw [hu, ← ht]; exact (t u).2⟩
  refine ⟨hZ, j, hj', ?_, fun γ hγ s hs hsM => ?_, fun x => ?_⟩
  · rw [hj, ht, h1]
  · obtain ⟨s, rfl⟩ := e.surjective s
    obtain ⟨u, rfl⟩ := h2 γ hγ s ((equivEmb e).isFn_iff.1 hs) fun y hy => by
      obtain ⟨u, hu⟩ := (hmem _).1 (hsM (e y) ((equivEmb e).map_ran s ▸ (mem_equiv e).2 hy))
      exact ⟨u, e.injective hu⟩
    exact (hmem _).2 ⟨u, rfl⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    have h6 : e x ∈ Vs (e (G.chkEmb δ)) ↔ x ∈ Vs (G.chkEmb δ) :=
      UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) e.toElementaryEmbedding
        ![x, G.chkEmb δ]
    rw [h6, h3]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨t u, ?_, ht u⟩
      rw [hj]
      exact (UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) t.toElementaryEmbedding
        ![u, (uf G).j δ]).2 hu
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨u, rfl⟩ := t.surjective y
      rw [hj] at hy
      exact ⟨u, (UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) t.toElementaryEmbedding
        ![u, (uf G).j δ]).1 hy, e.injective (by rw [← hyx, ht])⟩

/-- **Corollary 3.11.** Suppose that `δ` is a Woodin cardinal, `J ⊆ ℙ_{<δ}` is a `V`-generic filter
and `W = V[J]`. The generic ultrapower has a Mostowski collapse `π`, and it is unique on the
functions with domain in `J`. Let `M ⊆ V[J]` be the range of `π`, and let `j : V → M` be the
corresponding elementary embedding. Then `M` satisfies ZFC, `j(δ) = δ`, `M` is closed under
sequences of length less than `δ` in `V[J]`, and `V_δ^M = V_δ^{V[J]}`. -/
theorem main_corollary3_11 {δ : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hδ : IsWoodin δ) (hJ : IsGen (tow none δ) (towerRel (tow none δ)) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
    ∀ π, IsUltMap J i π → ∃ (_ : IsZFC (ultM J π)) (j : V ↪ₑ[L] ultM J π),
      (∀ x, IsJ J π x (j x)) ∧ (j δ : W) = i δ ∧
      (∀ γ, γ ∈ δ → ∀ s : W, IsFn s (i γ) → (∀ y, y ∈ ran s → y ∈ ultM J π) → s ∈ ultM J π) ∧
      ∀ x : W, x ∈ Vs (i δ) ↔ ∃ y : ultM J π, y ∈ Vs (j δ) ∧ (y : W) = x := by
  have hJ' : IsGen (towF none δ (suits_none_of_isLim hδ.1.1.1 hδ.1.2.1)).P
    (towF none δ (suits_none_of_isLim hδ.1.1.1 hδ.1.2.1)).R J := hJ
  exact corollary3_11_ultM hδ hJ'.generic hW

/-- **Theorem 4.5.** Suppose that `δ` is a Woodin cardinal, `0 < α < δ`, `ℙ = (P, S)` and
`ℚ = (Q, R)` are partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then
there is a `ℚ`-name `τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal
`β > 0` with `V_β ⊨ T`. The ordinals `α` and `β` are positive because a structure is nonempty, and
`V_0 = ∅`.

The name `τ` is given by names `A` and `B` for the set of conditions and for the order, and the
`ℚ ∗ τ`-extensions are the extensions `V[G][H]`, where `G` is generic for `ℚ` and `H` is generic
over `V[G]` for the value of `τ`. -/
theorem main_theorem4_5 [Countable V] {δ α T P S Q R : V} (hδ : IsWoodin δ) (hα₀ : ∅ ∈ α)
    (hα : α ∈ δ) (hP : IsPoset P S) (hPδ : P ∈ Vs δ) (hQ : IsPoset Q R) (hQδ : Q ∈ Vs δ)
    (hT : T ⊆ Vs omega)
    (hf : ∀ G, IsGen P S G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ c, c ∈ i T → ∅ ∈ Sat (Vs (i α)) c) :
    ∃ A B : V, ∀ G, IsGen Q R G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) →
        IsPoset (ev g (i A)) (ev g (i B)) ∧ ∀ H, IsGen (ev g (i A)) (ev g (i B)) H →
          ∀ (U : Type u) [L.Structure U] [IsZFC U] (k : W → U), IsGenExt H U k →
            ∃ β : U, IsOrd β ∧ ∅ ∈ β ∧ ∀ c, c ∈ k (i T) → ∅ ∈ Sat (Vs β) c := by
  obtain ⟨A, B, h, hK⟩ := theorem4_5 hδ hα₀ hα (ℙ := ⟨P, S, hP⟩) (ℚ := ⟨Q, R, hQ⟩) hPδ hQδ hT
    fun H => hf _ H.isGen _ _ H.isGenExt
  refine ⟨A, B, fun G hG W _ _ i hW g hg => ?_⟩
  let ℚ : ForcingNotion V := ⟨Q, R, hQ⟩
  have hG₁ : IsGen ℚ.P ℚ.R G := hG
  let G₁ := hG₁.generic
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := G₁) hW
  obtain rfl : (fun x => e (G₁.chkEmb x)) = i := funext he
  have hgen : g = e G₁.gen := SetModel.ext fun w => by
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [hg, mem_equiv, G₁.mem_gen]
    simp only [e.injective.eq_iff]
    rfl
  have hev : ∀ a, ev g (e (G₁.chkEmb a)) = e (G₁.val a) := fun a => by
    rw [hgen, ← G₁.ev_gen]; exact ((equivEmb e).map_ev _ _).symm
  rw [hev, hev]
  refine ⟨(isPoset_equiv e).2 (h G₁), fun H hH U _ _ k hk => ?_⟩
  let 𝕊 : ForcingNotion G₁.Ext := ⟨G₁.val A, G₁.val B, h G₁⟩
  have hH₁ : IsGen 𝕊.P 𝕊.R (e ⁻¹' H) := (isGen_equiv e).1 hH
  obtain ⟨e₁, he₁⟩ := IsGenExt.exists_equiv (G := hH₁.generic) (hk.comp_equiv e)
  obtain ⟨K, -, E, hE, hE'⟩ := exists_iterF_generic h G₁ hH₁.generic
  have h1 := hK K
  have hU : UP.{u} fun _ (c : Fin 1 → _) =>
    ∃ β, IsOrd β ∧ ∅ ∈ β ∧ ∀ x, x ∈ c 0 → ∅ ∈ Sat (Vs β) x := by prove_up
  rw [← hE] at h1
  have h2 := (up_iff_of_surjective hU E hE' ![_]).1 h1
  have h3 := (up_equiv hU e₁ ![_]).2 h2
  exact (he₁ (G₁.chkEmb T)) ▸ h3

/-- **Lemma 5.1.** Suppose that `δ` is a Woodin cardinal. Let `a` be the set of the `X ≺ V_{δ+1}`
such that for every predense `D ⊆ ℚ_{<δ}` in `X` there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`. Then `a`
is stationary, and it is compatible with every element of `ℚ_{<δ}`. If moreover `α > δ` is a limit
ordinal and `G ⊆ ℙ_{<α}` is a `V`-generic filter, then `a ∈ G` if and only if `G ∩ ℚ_{<δ}` is a
`V`-generic filter for `ℚ_{<δ}`. -/
theorem main_lemma5_1 {δ : V} (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    (∀ b, b ∈ tow (some omega) δ → ∃ c, Stat c ∧ Pr c (selfGen (some omega) δ) ∧ Pr c b) ∧
    ∀ α, IsLim α → δ ∈ α → ∀ G, IsGen (tow none α) (towerRel (tow none α)) G →
      (selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ}) := by
  obtain ⟨h1, h2⟩ := lemma5_1_stat hδ
  refine ⟨h1, fun b hb => ?_, fun α hα hδα G hG => ?_⟩
  · let P : V → Prop := fun X => X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b
    have h3 : ∀ X, X ∈ sep (selfGen (some omega) δ) P ↔ X ∈ selfGen (some omega) δ ∧ P X :=
      fun X => mem_sep (by prove_def)
    obtain ⟨h4, h5⟩ := (h2 b hb).to_power.stat
    have h6 : sUnion b ⊆ Vs (succ δ) := fun z hz => Vs_mono hδ.1.1.1.1 hδ.1.1.1.1.succ
      (fun _ h => mem_succ.2 (.inl h)) z (isTrans_Vs hδ.1.1.1.1 _
        (sUnion_mem_Vs_of_mem_tow hδ.1.1.1 hb) z hz)
    refine ⟨_, h4, .of_subset (fun X hX => ((h3 X).1 hX).1) ?_, h5 ▸ h6, fun X hX =>
      ((h3 X).1 hX).2.2⟩
    rw [h5, stat_sUnion h1]
  · have hG' : IsGen (towF none α (suits_none_of_isLim hα (hα.1.trans hδ.1.2.1 hδα))).P
      (towF none α (suits_none_of_isLim hα (hα.1.trans hδ.1.2.1 hδα))).R G := hG
    exact lemma5_1 hδ hδα hG'.generic

/-- **Theorem 6.2.** Suppose that `δ` is a Woodin limit of Woodin cardinals. Then in a forcing
extension `W = V[G]` there is an elementary embedding `e` from the Chang model of `V` to the Chang
model of a forcing extension `U = V[K]` of `V` by `Col(ω, <δ)`. Here `U` is a transitive class of
`V[G]` with the same embedding of `V`, and the restriction of `e` to each set of `V` belongs to
`V[G]`. -/
theorem main_theorem6_2 [Countable V] {δ : V} (hδ : IsWoodin δ)
    (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) :
    ∃ P R : V, IsPoset P R ∧ ∀ G, IsGen P R G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∃ (K : Set V) (U : L.Substructure W) (_ : IsZFC U) (k : V → U)
          (e : Chang V ↪ₑ[L] Chang U),
          IsGen (colP δ) (colR δ) K ∧ IsGenExt K U k ∧ (∀ x, (k x : W) = i x) ∧
          (∀ x y : W, x ∈ U → y ∈ x → y ∈ U) ∧
          ∀ x : V, ∃ f : W, ∀ z, z ∈ f ↔
            ∃ y : Chang V, (y : V) ∈ x ∧ z = opair (i y) ((e y : U) : W) := by
  obtain ⟨ℙ, hℙ⟩ := theorem6_2 ⟨hδ, hl⟩
  refine ⟨ℙ.P, ℙ.R, ℙ.isPoset, fun G hG W _ _ i hW => ?_⟩
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG.generic) hW
  obtain rfl : (fun x => e (hG.generic.chkEmb x)) = i := funext he
  obtain ⟨K, i₀, e₀, h1, h2⟩ := hℙ hG.generic
  let E : EndEmb K.Ext W := (equivEmb e).comp i₀
  have hE : ∀ x, E (K.chkEmb x) = e (hG.generic.chkEmb x) := fun x => congrArg e (h1 x)
  let t := E.equivRange
  have hZ : IsZFC (classSub fun u => ∃ w, u = E w) := IsZFC.of_equiv t
  refine ⟨K.carrier, _, hZ, fun x => t (K.chkEmb x), (changEquiv t).toElementaryEmbedding.comp e₀,
    K.isGen, K.isGenExt.equiv_comp t, hE, ?_, fun x => ?_⟩
  · rintro _ y ⟨w, rfl⟩ hy
    obtain ⟨w', -, rfl⟩ := E.mem_map.1 hy
    exact ⟨w', rfl⟩
  · obtain ⟨f, hf⟩ := h2 x
    refine ⟨e f, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [mem_equiv, hf]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    have h3 := equiv_opair e (hG.generic.chkEmb y) (i₀ (e₀ y))
    exact e.injective.eq_iff.symm.trans (iff_of_eq (congrArg (e z = ·) h3))

/-- Truth of a sentence in the Chang model, as a uniformly definable predicate. -/
theorem up_chang (σ : L.Sentence) {n : ℕ} : UP.{u} fun A (_ : Fin n → A) =>
    RC (fun x : A => ∃ β, IsOrd β ∧ InL (funcs omega β) x) σ Fin.elim0 :=
  (UP.rC (N := fun _ _ x => ∃ β, IsOrd β ∧ InL (funcs omega β) x) (by prove_up) σ
    (p := fun _ _ => ∅) (w := fun i _ _ => i.elim0) (by prove_up) fun i => i.elim0).congr
    fun _ _ => iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- The predicate of `up_chang` is truth in the Chang model. -/
theorem rC_chang_iff {W : Type u} [L.Structure W] [IsZF W] (σ : L.Sentence) :
    RC (fun x : W => ∃ β, IsOrd β ∧ InL (funcs omega β) x) σ Fin.elim0 ↔ Chang W ⊨ σ := by
  refine Iff.trans (iff_of_eq (congrArg _ (Subsingleton.elim _ _)))
    ((rC_iff (N := InChang (V := W)) σ Fin.elim0).trans (iff_of_eq ?_))
  exact congrArg₂ _ (funext fun x => x.elim) (Subsingleton.elim _ _)

/-- **Remark 6.4.** If `δ` is a Woodin limit of Woodin cardinals, then no forcing of cardinality
less than `δ` can change the theory of the Chang model.

The paper adds, without proof, that a weaker hypothesis suffices: `δ` is a limit of Woodin cardinals
with a measurable cardinal above it. That claim is not stated here. -/
theorem main_remark6_4 {δ P R : V} (hδ : IsWoodin δ)
    (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) (hP : IsPoset P R) (hPδ : SizeLt P δ)
    {G : Set V} (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) : Chang V ≅[L] Chang W := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, -⟩ := IsGenExt.exists_equiv (G := hG'.generic) hW
  have key : ∀ σ : L.Sentence, Chang hG'.generic.Ext ⊨ σ → Chang V ⊨ σ := fun σ hσ => by
    obtain ⟨χ, hχ⟩ := up_chang.{u} σ (n := 0)
    have hχ' : ∀ (A : Type u) [L.Structure A] [IsZF A] (c : Fin 0 → A),
        χ.Realize Empty.elim c ↔ Chang A ⊨ σ := fun A _ _ c =>
      (hχ ⟨A⟩ c).symm.trans (rC_chang_iff σ)
    obtain ⟨p, hp, h1⟩ := (hG'.generic.realize_iff χ ![]).1 ((hχ' _ _).2 hσ)
    refine (rC_chang_iff σ).1 (up_of_countable (c := ![δ, P, R, p])
      (P := fun _ c => ((IsWoodin (c 0) ∧ ∀ α, α ∈ c 0 → ∃ β, α ∈ β ∧ β ∈ c 0 ∧ IsWoodin β) ∧
        IsPoset (c 1) (c 2) ∧ SizeLt (c 1) (c 0) ∧ c 3 ∈ c 1) ∧ Forces (c 1) (c 2) χ (c 3) ![])
      (.and (by prove_up) ((UP.forces χ (.var 1) (.var 2) (.var 3) (v := ![])
        fun i => i.elim0).congr fun _ _ => iff_of_eq (congrArg _ (Subsingleton.elim _ _))))
      (up_chang σ) ⟨⟨⟨hδ, hl⟩, hP, hPδ, hG.subset p hp⟩, h1⟩ fun S d _ hd => ?_)
    obtain ⟨⟨h2, h3, h4, h5⟩, h6⟩ := hd
    let ℚ : ForcingNotion S := ⟨d 1, d 2, h3⟩
    obtain ⟨H, hH⟩ := exists_generic ℚ h5
    have h7 := (hχ' _ _).1 ((H.realize_iff χ ![]).2 ⟨_, hH, h6⟩)
    exact (rC_chang_iff σ).2
      ((elementarilyEquivalent_iff.1 (remark6_4 (ℙ := ℚ) h2 h4 H) σ).2 h7)
  have h2 := (changEquiv e).toElementaryEmbedding.elementarilyEquivalent
  refine (elementarilyEquivalent_iff.2 fun σ => ⟨fun h => ?_, key σ⟩).trans h2
  by_contra h3
  exact key σ.not h3 h

/-- A sequence of distinct ordinals has a strictly increasing subsequence: the terms `f(n)` with
`f(n) ≤ f(k)` for all `k ≥ n`. -/
theorem exists_increasing_of_isInj {κ f : V} (hκ : IsOrd κ) (hf : IsInj f omega κ) :
    ∃ d, IsFn d omega ∧ (∀ i, i ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ app d i = app f n) ∧
      ∀ i, i ∈ (omega : V) → app d i ∈ app d (succ i) := by
  have hO : ∀ k, k ∈ (omega : V) → IsOrd (app f k) := fun k hk => hκ.mem (hf.1.app_mem hk)
  let Q : V → Prop := fun n => ∀ k, k ∈ (omega : V) → n ⊆ k → app f n ⊆ app f k
  have h1 : ∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Q m ∧ n ∈ m := fun n hn => by
    have hn' := succ_mem_omega hn
    obtain ⟨β, -, ⟨m, hm, hnm, rfl⟩, h2⟩ := (hO _ hn').exists_least
      (P := fun β => ∃ k, k ∈ (omega : V) ∧ succ n ⊆ k ∧ β = app f k)
      ⟨_, hn', Subset.refl _, rfl⟩
    refine ⟨m, hm, fun k hk hmk => ?_, hnm n (mem_succ.2 (.inr rfl))⟩
    refine ((hO k hk).not_mem_iff (hO m hm)).1 fun h3 => ?_
    exact h2 _ h3 ⟨k, hk, Subset.trans hnm hmk, rfl⟩
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun n m => m ∈ (omega : V) ∧ Q m ∧ n ∈ m) omega h1
  obtain ⟨n₀, hn₀, hQ₀, -⟩ := h1 ∅ empty_mem_omega
  let e : V → V := natRec n₀ fun _ n => app g n
  have he₀ : e ∅ = n₀ := natRec_empty (by prove_def)
  have he : ∀ i, i ∈ (omega : V) → e (succ i) = app g (e i) := fun i hi =>
    natRec_succ (by prove_def) hi
  have hed : DT fun c : Fin 1 → V => e (c 0) := by
    change DT fun c : Fin 1 → V => natRec n₀ (fun _ n => app g n) (c 0); prove_def
  have h2 : ∀ i, i ∈ (omega : V) → e i ∈ (omega : V) ∧ Q (e i) := fun i hi => by
    refine omega_induction (P := fun i => e i ∈ (omega : V) ∧ Q (e i)) (by prove_def)
      (by rw [he₀]; exact ⟨hn₀, hQ₀⟩) (fun i hi ih => ?_) hi
    rw [he i hi]
    exact ⟨(hg _ ih.1).1, (hg _ ih.1).2.1⟩
  have h3 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => app f (e i)) i = app f (e i) :=
    fun i hi => app_lam hi
  refine ⟨lam omega fun i => app f (e i), isFn_lam _, fun i hi => ⟨_, (h2 i hi).1, h3 i hi⟩,
    fun i hi => ?_⟩
  have hi' := succ_mem_omega hi
  obtain ⟨h4, h5⟩ := h2 i hi
  obtain ⟨h6, -⟩ := h2 _ hi'
  have h7 : e i ∈ e (succ i) := by rw [he i hi]; exact (hg _ h4).2.2
  rw [h3 i hi, h3 _ hi']
  refine (((hO _ h4).subset_iff (hO _ h6)).1
    (h5 _ h6 ((isOrd_of_mem_omega h6).1 _ h7))).resolve_right fun h8 => ?_
  exact mem_irrefl _ (hf.2 _ _ h4 h6 h8 ▸ h7)

/-- `main_sec7_ad` for countable models. -/
private theorem sec7_ad_of_isInj [Countable V] {κ f : V} (hκ : IsMeasurable κ)
    (hf : IsInj f omega κ) (hW : ∀ n, n ∈ (omega : V) → IsWoodin (app f n)) :
    ∃ _ : IsZF (classSub (InL (Rl V))), AD (classSub (InL (Rl V))) := by
  obtain ⟨d, hd, h1, h2⟩ := exists_increasing_of_isInj hκ.isInacc.1.1.1 hf
  have h3 : ∀ i, i ∈ (omega : V) → app d i ∈ κ := fun i hi => by
    obtain ⟨n, hn, h4⟩ := h1 i hi
    exact h4 ▸ hf.1.app_mem hn
  obtain ⟨β, hβ, h4⟩ := hκ.isInacc.1.2 omega hκ.isInacc.2.1 d (hd.isFunc h3)
  have hκO := hκ.isInacc.1.1.1
  refine ⟨inferInstance, sec7_ad (d := d) ⟨hd, fun i hi => ?_, h2⟩ ?_ hκ⟩
  · obtain ⟨n, hn, h4⟩ := h1 i hi
    exact h4 ▸ hW n hn
  · have hr : ∀ y, y ∈ ran d → ∃ i, i ∈ (omega : V) ∧ app d i = y := fun y hy => by
      obtain ⟨i, hi⟩ := mem_ran.1 hy
      have hi' := (opair_mem_prod.1 (hd.1 _ hi)).1
      exact ⟨i, hi', ((IsFunc.opair_mem_iff hd hi').1 hi).symm⟩
    have h5 : supSeq d ⊆ β := fun z hz => by
      obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
      obtain ⟨i, hi, rfl⟩ := hr y hy
      exact (hκO.mem hβ).1 _ (h4 i hi) z hz
    have h6 : IsOrd (supSeq d) := isOrd_sUnion fun y hy => by
      obtain ⟨i, hi, rfl⟩ := hr y hy
      exact hκO.mem (h3 i hi)
    rcases (h6.subset_iff (hκO.mem hβ)).1 h5 with h7 | h7
    · exact hκO.trans h7 hβ
    · exact h7 ▸ hβ

/-- **Section 7**, first paragraph (Woodin). The existence of infinitely many Woodin cardinals below
a measurable cardinal `κ` implies that the Axiom of Determinacy holds in `L(ℝ)`. The infinitely many
Woodin cardinals are the values of an injective function `f : ω → κ`. -/
theorem main_sec7_ad {κ f : V} (hκ : IsMeasurable κ) (hf : IsInj f omega κ)
    (hW : ∀ n, n ∈ (omega : V) → IsWoodin (app f n)) :
    ∃ _ : IsZF (classSub (InL (Rl V))), AD (classSub (InL (Rl V))) := by
  have h1 := up_of_countable (c := ![κ, f]) (V := V)
    (P := fun (A : ZModel.{u}) (c : Fin 2 → A) => IsMeasurable (c 0) ∧
      IsInj (c 1) omega (c 0) ∧ ∀ n, n ∈ (omega : A) → IsWoodin (app (c 1) n))
    (Q := fun (A : ZModel.{u}) (_ : Fin 2 → A) => relP (InL (Rl A.carrier))
      (fun B (_ : Fin 0 → B) => ∀ X, X ⊆ Rl B.carrier → IsDet omega evs X) ![])
    (by simp only [IsMeasurable, isComplUF_iff]; prove_up)
    (.relP_InL (by prove_up) (by prove_up) fun i => i.elim0) ⟨hκ, hf, hW⟩
    fun S d _ ⟨h1, h2, h3⟩ => ⟨fun i => i.elim0, (sec7_ad_of_isInj h1 h2 h3).2⟩
  exact ⟨inferInstance, h1.2⟩

/-- **Theorem 8.15** (Woodin), the Tree Production Lemma. Suppose that `δ` is a Woodin cardinal. Let
`φ` and `ψ` be binary formulas, let `x` and `y` be sets, and assume that for every generic filter
`G` on `ℚ_{<δ}` and each real number `r` of `V[G]`, `M ⊨ φ(r, j(y))` if and only if
`V[r] ⊨ ψ(r, x)`, where `j : V → M` is the induced embedding. Then there are trees `S` and `T` on
`ω × γ`, for some ordinal `γ`, such that `p[S] = {r ∈ ℝ : φ(r, y)}`, and `S` and `T` project to
complements in every forcing extension by `Col(ω, <δ)`. -/
theorem main_theorem8_15 [Countable V] {δ : V} (hδ : IsWoodin δ) (φ ψ : L.BoundedFormula Empty 2)
    (x y : V)
    (H : ∀ G, IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → ∀ r₁ y₁ : ultM G π, (r₁ : W) = r → IsJ G π y y₁ →
          ∀ r₀ x₀ : adjoin i r, (r₀ : W) = r → (x₀ : W) = i x →
            (φ.Realize Empty.elim ![r₁, y₁] ↔ ψ.Realize Empty.elim ![r₀, x₀])) :
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
      (∀ r, r ∈ proj S γ ↔ r ∈ Rl V ∧ φ.Realize Empty.elim ![r, y]) ∧
      ∀ G, IsGen (colP δ) (colR δ) G →
        ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
          proj (i S) (i γ) = Rl W \ proj (i T) (i γ) := by
  have h := hδ.1.suits_omega
  obtain ⟨γ, S, T, hγ, hS, hT, h1, h2⟩ := theorem8_15 hδ (h := h) φ ψ x y
    fun G r r' hr r₀ x₀ hr₀ hx₀ => by
      obtain ⟨-, ρ, hρ, -⟩ := exercise3_13_closed hδ hδ.1.2.1 G
      let e : G.Ext ≃[L] G.Ext := .refl L _
      have hπ : IsUltMap G.carrier G.chkEmb fun f => ρ (cl G f) :=
        hρ.isUltMap e (fun _ => rfl) fun _ _ => rfl
      obtain ⟨t, ht⟩ := hρ.exists_ultM_equiv e (π := fun f => ρ (cl G f)) fun _ _ => rfl
      obtain ⟨a, ha⟩ := G.exists_mem
      have h3 := H G.carrier G.isGen G.Ext G.chkEmb G.isGenExt _ hπ r hr.1 (t r') (t ((uf G).j y))
        ((ht r').trans (hρ.map_isRealOf hr))
        ⟨a, ha, (ht _).trans (congrArg ρ (cl_const ha y)).symm⟩ r₀ x₀ hr₀ hx₀
      refine Iff.trans ?_ h3
      refine (realize_equiv t φ ![r', (uf G).j y]).symm.trans (iff_of_eq (congrArg _ ?_))
      funext k; fin_cases k <;> rfl
  refine ⟨γ, S, T, hγ, hS, hT, fun r => ?_, fun G hG W _ _ i hW => ?_⟩
  · have h3 : DP fun c : Fin 1 → V => φ.Realize Empty.elim ![c 0, y] :=
      (DP.of_formula φ).subst (t := fun k c => ![c 0, y] k) fun k => by
        fin_cases k
        · exact .var 0
        · exact .const y
    rw [h1, mem_sep h3]
  · have hG' : IsGen (levyCol δ).P (levyCol δ).R G := hG
    obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG'.generic) hW
    obtain rfl : (fun x => e (hG'.generic.chkEmb x)) = i := funext he
    exact (up_equiv (P := fun _ c => proj (c 0) (c 2) = Rl _ \ proj (c 1) (c 2)) (by prove_up) e
      ![hG'.generic.chkEmb S, hG'.generic.chkEmb T, hG'.generic.chkEmb γ]).2 (h2 hG'.generic)

/-! ### Theorems about the definitions of the Challenge -/

/-- A generic extension of a countable model is countable, so that generic filters over it exist. -/
theorem main_genExt_countable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V}
    {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) : Countable W := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, -⟩ := IsGenExt.exists_equiv (G := hG'.generic) hW
  exact e.symm.injective.countable

/-- The Chang model is the least transitive class that satisfies ZF and contains the ordinals and
the sequences of ordinals of length `ω`. -/
theorem main_chang_least {V : Type u} [L.Structure V] [IsZF V] :
    (IsZF (Chang V) ∧ (∀ x y : V, InChang x → y ∈ x → InChang y) ∧
      (∀ α : V, IsOrd α → InChang α) ∧ ∀ β s : V, IsOrd β → IsFunc s omega β → InChang s) ∧
    ∀ N : V → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      (∀ β s : V, IsOrd β → IsFunc s omega β → N s) → ∀ x, InChang x → N x :=
  ⟨⟨inferInstance, fun _ _ => InChang.mem, fun _ => InChang.ord, fun _ _ => InChang.seq⟩,
    fun _ _ h1 h2 h3 _ hx => InChang.of_class h1 h2 h3 hx⟩

/-- For a real `r` of `V[G]`, the model `V[r]` satisfies ZFC, and it is the least transitive class
of `V[G]` that satisfies ZF and contains `V` and `r`. -/
theorem main_adjoin_least {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) {r : W} (hr : r ∈ Rl W) :
    (IsZFC (adjoin i r) ∧ (∀ x y, x ∈ adjoin i r → y ∈ x → y ∈ adjoin i r) ∧
      (∀ x, i x ∈ adjoin i r) ∧ r ∈ adjoin i r) ∧
    ∀ N : W → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N r →
      ∀ z, z ∈ adjoin i r → N z := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG'.generic) hW
  obtain rfl : (fun x => e (hG'.generic.chkEmb x)) = i := funext he
  obtain ⟨r, rfl⟩ := e.surjective r
  have hr' : r ∈ Rl hG'.generic.Ext :=
    (up_equiv (P := fun _ c => c 0 ∈ Rl _) (by prove_up) e ![r]).1 hr
  have h0 : r ⊆ hG'.generic.chkEmb (prod omega omega) := by
    have := (mem_Rl.1 hr').1
    rwa [hG'.generic.chkEmb.map_prod, hG'.generic.chkEmb.map_omega]
  obtain ⟨h1, h2, h3, h4⟩ := remark8_15_model hG'.generic h0
  have key : ∀ z, e z ∈ adjoin (fun x => e (hG'.generic.chkEmb x)) (e r) ↔
      InAdj hG'.generic r z := fun z => by
    refine exists_congr fun α => and_congr_right fun _ => ?_
    have h5 := up_equiv (P := fun _ c => InL (opair (c 0) (c 1)) (c 2)) (by prove_up) e
      ![hG'.generic.chkEmb (Vs α), r, z]
    exact h5
  have hZ : IsZFC (adjoin (fun x => e (hG'.generic.chkEmb x)) (e r)) :=
    .of_equiv (classSubEquiv e fun z => key z)
  refine ⟨⟨hZ, fun x y ⟨α, hα, h⟩ hy => ⟨α, hα, h.mem hy⟩, fun x => (key _).2 (h3 x), (key _).2 h2⟩,
    fun N hN hT hV hr z hz => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective z
  have hN' : IsZF (classSub fun x => N (e x)) :=
    .of_equiv (classSubEquiv e fun x => Iff.rfl).symm
  exact h4 (fun x => N (e x)) (fun x y hx hy => hT _ _ hx ((mem_equiv e).2 hy)) hV hr hN' z
    ((key z).1 hz)

/-- For a Woodin cardinal `δ`, the generic ultrapower by `ℚ_{<δ}` has a collapse, and the collapse
contains the reals of `V[G]`. -/
theorem main_countable_tower {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {G : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsWoodin δ)
    (hG : IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G) (hW : IsGenExt G W i) :
    (∃ π, IsUltMap G i π) ∧ ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → r ∈ ultM G π := by
  have hG' : IsGen (towF (some omega) δ hδ.1.suits_omega).P
    (towF (some omega) δ hδ.1.suits_omega).R G := hG
  have hW' : IsGenExt hG'.generic.carrier W i := hW
  obtain ⟨-, ρ, hρ, -, h1, -⟩ := exercise3_13_closed hδ hδ.1.2.1 hG'.generic
  obtain ⟨e, he⟩ := hW'.exists_equiv
  obtain ⟨⟨π, hπ, -⟩, h3⟩ := hρ.exists_isUltMap hW' e he
  refine ⟨⟨π, hπ⟩, fun π hπ r hr => ?_⟩
  obtain ⟨t, ht⟩ := hρ.exists_ultM_equiv e (h3 π hπ)
  obtain ⟨r, rfl⟩ := e.surjective r
  have hr' : r ∈ Rl hG'.generic.Ext :=
    (up_equiv (P := fun _ c => c 0 ∈ Rl _) (by prove_up) e ![r]).1 hr
  have h4 := mem_Rl.1 hr'
  have h5 : ∀ n, n ∈ (omega : hG'.generic.Ext) → ∃ u, n = ρ u := fun n hn => by
    have h6 : ρ omega = omega := hρ.emb.map_omega
    rw [← h6, ← hρ.emb_apply] at hn
    obtain ⟨u, -, hu⟩ := hρ.emb.mem_map.1 hn
    exact ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := h1 omega hδ.1.2.1 r (by rw [hG'.generic.chkEmb.map_omega]; exact h4.isFn)
    fun y hy => h5 y (by
      obtain ⟨n, hn⟩ := mem_ran.1 hy
      exact (opair_mem_prod.1 (h4.1 _ hn)).2)
  rw [← ht]; exact (t u).2

end Larson2012
