module

public import Larson2012.MainResults

/-!
# Six lectures on the stationary tower: proofs

The theorems of the Challenge, proved from the library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace Larson2012Challenge

open SetModel Larson2012

/-- Over a countable model every condition `p` of a partial order belongs to a generic filter. -/
theorem exists_gen {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G :=
  main_exists_gen hP hp

/-- Every generic filter `G` on a partial order has a generic extension `V[G]`. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i :=
  main_exists_genExt hP hG

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x :=
  hi.exists_equiv_of hP hG hk

/-- A generic extension of a countable model is countable, so that generic filters over it exist. -/
theorem genExt_countable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) : Countable W :=
  main_genExt_countable hP hG hW

/-- Satisfaction in a set `M` of `V` is truth in Mathlib's first-order logic. Every formula `φ` with
`n` free variables has a code `c ∈ V_ω` such that for every `M` and all `a₀, ..., aₙ₋₁ ∈ M` the
sequence `⟨a₀, ..., aₙ₋₁⟩` belongs to `Sat M c` if and only if `φ(a₀, ..., aₙ₋₁)` is true in the
structure `(M, ∈)`. For a sentence `φ`, this says that `∅ ∈ Sat M c` if and only if `M ⊨ φ`. -/
theorem sat_code {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ c : V, c ∈ Vs (omega : V) ∧ ∀ (M : V) (a : Fin n → classSub fun x => x ∈ M),
      Fin.foldl n (fun s i => snoc s (a i : V)) ∅ ∈ Sat M c ↔ φ.Realize Empty.elim a :=
  main_sat_code φ

/-- The class `L(X)` is the least transitive class that satisfies ZF and contains the ordinals and
`X`. -/
theorem inL_least {V : Type u} [L.Structure V] [IsZF V] (X : V) :
    (IsZF (classSub (InL X)) ∧ (∀ x y, InL X x → y ∈ x → InL X y) ∧ (∀ α, IsOrd α → InL X α) ∧
      InL X X) ∧
    ∀ N : V → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      N X → ∀ x, InL X x → N x :=
  main_inL_least X

/-- The Chang model is the least transitive class that satisfies ZF and contains the ordinals and the
sequences of ordinals of length `ω`. -/
theorem chang_least {V : Type u} [L.Structure V] [IsZF V] :
    (IsZF (Chang V) ∧ (∀ x y : V, InChang x → y ∈ x → InChang y) ∧
      (∀ α : V, IsOrd α → InChang α) ∧ ∀ β s : V, IsOrd β → IsFunc s omega β → InChang s) ∧
    ∀ N : V → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ α, IsOrd α → N α) →
      (∀ β s : V, IsOrd β → IsFunc s omega β → N s) → ∀ x, InChang x → N x :=
  main_chang_least

/-- For a real `r` of `V[G]`, the model `V[r]` satisfies ZFC, and it is the least transitive class of
`V[G]` that satisfies ZF and contains `V` and `r`. -/
theorem adjoin_least {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hW : IsGenExt G W i) {r : W} (hr : r ∈ Rl W) :
    (IsZFC (adjoin i r) ∧ (∀ x y, x ∈ adjoin i r → y ∈ x → y ∈ adjoin i r) ∧
      (∀ x, i x ∈ adjoin i r) ∧ r ∈ adjoin i r) ∧
    ∀ N : W → Prop, IsZF (classSub N) → (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N r →
      ∀ z, z ∈ adjoin i r → N z :=
  main_adjoin_least hP hG hW hr

/-- For a Woodin cardinal `δ`, the generic ultrapower by `ℚ_{<δ}` has a collapse, and the collapse
contains the reals of `V[G]`. -/
theorem countable_tower {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {G : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsWoodin δ)
    (hG : IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G) (hW : IsGenExt G W i) :
    (∃ π, IsUltMap G i π) ∧ ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → r ∈ ultM G π :=
  main_countable_tower hδ hG hW

/-- **Theorem 2.4.** Measurable cardinals are completely Jónsson, and are limits of completely
Jónsson cardinals. -/
theorem theorem2_4 {V : Type u} [L.Structure V] [IsZFC V] {κ : V} (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l :=
  main_theorem2_4 hκ

/-- **Theorem 3.10.** Suppose that `δ` is a Woodin cardinal, and let `D_ξ` (`ξ < δ`) be predense
subsets of `ℙ_{<δ}`. Then there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is
semi-proper for each `ξ < λ`. -/
theorem theorem3_10 {V : Type u} [L.Structure V] [IsZFC V] {δ D : V} (hδ : IsWoodin δ)
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) :=
  main_theorem3_10 hδ hD

/-- **Corollary 3.11.** Suppose that `δ` is a Woodin cardinal, `J ⊆ ℙ_{<δ}` is a `V`-generic filter
and `W = V[J]`. The generic ultrapower has a Mostowski collapse `π`, and it is unique on the
functions with domain in `J`. Let `M ⊆ V[J]` be the range of `π`, and let `j : V → M` be the
corresponding elementary embedding. Then `M` satisfies ZFC, `j(δ) = δ`, `M` is closed under
sequences of length less than `δ` in `V[J]`, and `V_δ^M = V_δ^{V[J]}`. -/
theorem corollary3_11 {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {J : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsWoodin δ)
    (hJ : IsGen (tow none δ) (towerRel (tow none δ)) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
    ∀ π, IsUltMap J i π → ∃ (_ : IsZFC (ultM J π)) (j : V ↪ₑ[L] ultM J π),
      (∀ x, IsJ J π x (j x)) ∧ (j δ : W) = i δ ∧
      (∀ γ, γ ∈ δ → ∀ s : W, IsFn s (i γ) → (∀ y, y ∈ ran s → y ∈ ultM J π) → s ∈ ultM J π) ∧
      ∀ x : W, x ∈ Vs (i δ) ↔ ∃ y : ultM J π, y ∈ Vs (j δ) ∧ (y : W) = x :=
  main_corollary3_11 hδ hJ hW

/-- **Theorem 4.5.** Suppose that `δ` is a Woodin cardinal, `0 < α < δ`, `ℙ = (P, S)` and
`ℚ = (Q, R)` are partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then
there is a `ℚ`-name `τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal
`β > 0` with `V_β ⊨ T`. The ordinals `α` and `β` are positive because a structure is nonempty, and
`V_0 = ∅`.

The name `τ` is given by names `A` and `B` for the set of conditions and for the order, and the
`ℚ ∗ τ`-extensions are the extensions `V[G][H]`, where `G` is generic for `ℚ` and `H` is generic
over `V[G]` for the value of `τ`. -/
theorem theorem4_5 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ α T P S Q R : V}
    (hδ : IsWoodin δ) (hα₀ : ∅ ∈ α) (hα : α ∈ δ) (hP : IsPoset P S) (hPδ : P ∈ Vs δ)
    (hQ : IsPoset Q R) (hQδ : Q ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ G, IsGen P S G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ c, c ∈ i T → ∅ ∈ Sat (Vs (i α)) c) :
    ∃ A B : V, ∀ G, IsGen Q R G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) →
        IsPoset (ev g (i A)) (ev g (i B)) ∧ ∀ H, IsGen (ev g (i A)) (ev g (i B)) H →
          ∀ (U : Type u) [L.Structure U] [IsZFC U] (k : W → U), IsGenExt H U k →
            ∃ β : U, IsOrd β ∧ ∅ ∈ β ∧ ∀ c, c ∈ k (i T) → ∅ ∈ Sat (Vs β) c :=
  main_theorem4_5 hδ hα₀ hα hP hPδ hQ hQδ hT hf

/-- **Lemma 5.1.** Suppose that `δ` is a Woodin cardinal. Let `a` be the set of the `X ≺ V_{δ+1}`
such that for every predense `D ⊆ ℚ_{<δ}` in `X` there is `d ∈ X ∩ D` with `X ∩ ⋃ d ∈ d`. Then `a`
is stationary, and it is compatible with every element of `ℚ_{<δ}`. If moreover `α > δ` is a limit
ordinal and `G ⊆ ℙ_{<α}` is a `V`-generic filter, then `a ∈ G` if and only if `G ∩ ℚ_{<δ}` is a
`V`-generic filter for `ℚ_{<δ}`. -/
theorem lemma5_1 {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    (∀ b, b ∈ tow (some omega) δ → ∃ c, Stat c ∧ Pr c (selfGen (some omega) δ) ∧ Pr c b) ∧
    ∀ α, IsLim α → δ ∈ α → ∀ G, IsGen (tow none α) (towerRel (tow none α)) G →
      (selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ}) :=
  main_lemma5_1 hδ

/-- **Theorem 6.2.** Suppose that `δ` is a Woodin limit of Woodin cardinals. Then in a forcing
extension `W = V[G]` there is an elementary embedding `e` from the Chang model of `V` to the Chang
model of a forcing extension `U = V[K]` of `V` by `Col(ω, <δ)`. Here `U` is a transitive class of
`V[G]` with the same embedding of `V`. The embedding is a proper class. That it exists in `V[G]` is
expressed by the last clause: the restriction of `e` to each set of `V` belongs to `V[G]`. -/
theorem theorem6_2 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}
    (hδ : IsWoodin δ) (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) :
    ∃ P R : V, IsPoset P R ∧ ∀ G, IsGen P R G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∃ (K : Set V) (U : L.Substructure W) (_ : IsZFC U) (k : V → U)
          (e : Chang V ↪ₑ[L] Chang U),
          IsGen (colP δ) (colR δ) K ∧ IsGenExt K U k ∧ (∀ x, (k x : W) = i x) ∧
          (∀ x y : W, x ∈ U → y ∈ x → y ∈ U) ∧
          ∀ x : V, ∃ f : W, ∀ z, z ∈ f ↔
            ∃ y : Chang V, (y : V) ∈ x ∧ z = opair (i y) ((e y : U) : W) :=
  main_theorem6_2 hδ hl

/-- **Remark 6.4.** If `δ` is a Woodin limit of Woodin cardinals, then no forcing of cardinality
less than `δ` can change the theory of the Chang model.

The paper adds, without proof, that a weaker hypothesis suffices: `δ` is a limit of Woodin cardinals
with a measurable cardinal above it. That claim is not stated here. -/
theorem remark6_4 {V : Type u} [L.Structure V] [IsZFC V] {δ P R : V}
    (hδ : IsWoodin δ) (hl : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β) (hP : IsPoset P R)
    (hPδ : SizeLt P δ) {G : Set V} (hG : IsGen P R G) {W : Type u} [L.Structure W]
    [IsZFC W] {i : V → W} (hW : IsGenExt G W i) : Chang V ≅[L] Chang W :=
  main_remark6_4 hδ hl hP hPδ hG hW

/-- **Section 7**, first paragraph (Woodin). The existence of infinitely many Woodin cardinals below
a measurable cardinal `κ` implies that the Axiom of Determinacy holds in `L(ℝ)`. The infinitely many
Woodin cardinals are the values of an injective function `f : ω → κ`. -/
theorem section7_ad {V : Type u} [L.Structure V] [IsZFC V] {κ f : V}
    (hκ : IsMeasurable κ) (hf : IsInj f omega κ) (hW : ∀ n, n ∈ (omega : V) → IsWoodin (app f n)) :
    ∃ _ : IsZF (classSub (InL (Rl V))), AD (classSub (InL (Rl V))) :=
  main_sec7_ad hκ hf hW

/-- **Theorem 8.15** (Woodin), the Tree Production Lemma. Suppose that `δ` is a Woodin cardinal. Let
`φ` and `ψ` be binary formulas, let `x` and `y` be sets, and assume that for every generic filter
`G` on `ℚ_{<δ}` and each real number `r` of `V[G]`, `M ⊨ φ(r, j(y))` if and only if `V[r] ⊨ ψ(r,
x)`, where `j : V → M` is the induced embedding. Then there are trees `S` and `T` on `ω × γ`, for
some ordinal `γ`, such that `p[S] = {r ∈ ℝ : φ(r, y)}`, and `S` and `T` project to complements in
every forcing extension by `Col(ω, <δ)`. -/
theorem theorem8_15 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}
    (hδ : IsWoodin δ) (φ ψ : L.BoundedFormula Empty 2) (x y : V)
    (H : ∀ G, IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ)) G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∀ π, IsUltMap G i π → ∀ r, r ∈ Rl W → ∀ r₁ y₁ : ultM G π, (r₁ : W) = r → IsJ G π y y₁ →
          ∀ r₀ x₀ : adjoin i r, (r₀ : W) = r → (x₀ : W) = i x →
            (φ.Realize Empty.elim ![r₁, y₁] ↔ ψ.Realize Empty.elim ![r₀, x₀])) :
    ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
      (∀ r, r ∈ proj S γ ↔ r ∈ Rl V ∧ φ.Realize Empty.elim ![r, y]) ∧
      ∀ G, IsGen (colP δ) (colR δ) G →
        ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
          proj (i S) (i γ) = Rl W \ proj (i T) (i γ) :=
  main_theorem8_15 hδ φ ψ x y H

end Larson2012Challenge
