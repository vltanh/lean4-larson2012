module

public import Larson2012.Sharps.Determinacy
public import SetModel.StationaryTower.GenericUltrapower

/-!
# The main results
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The model `V[r]`, for an element `r` of an extension `W` of `V` with the embedding `i : V → W`:
the union of the classes `L(V_α, r)` for the ordinals `α` of `V`. If `r` is a subset of `V`, then it
is the least transitive class of `W` that contains `V` and `r` and satisfies ZFC. -/
def adjoin {W : Type u} [L.Structure W] [IsZF W] (i : V → W) (r : W) : L.Substructure W :=
  classSub fun z => ∃ α, IsOrd α ∧ InL (opair (i (Vs α)) r) z

theorem main_theorem2_4 {κ : V} (hκ : IsMeasurable κ) :
    IsComplJonsson κ ∧ ∀ β, β ∈ κ → ∃ l, l ∈ κ ∧ β ∈ l ∧ IsComplJonsson l :=
  theorem2_4 hκ

theorem main_theorem3_10 {δ D : V} (hδ : IsWoodin δ)
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) :=
  theorem3_10 hδ hD

theorem main_corollary3_11 {δ : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hδ : IsWoodin δ) (hJ : IsGen (tow none δ) (towerRel (tow none δ)) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
    ∀ π, IsUltMap J i π → ∃ (_ : IsZFC (ultM J π)) (j : V ↪ₑ[L] ultM J π),
      (∀ x, IsJ J π x (j x)) ∧ (j δ : W) = i δ ∧
      (∀ γ, γ ∈ δ → ∀ s : W, IsFn s (i γ) → (∀ y, y ∈ ran s → y ∈ ultM J π) → s ∈ ultM J π) ∧
      ∀ x : W, x ∈ Vs (i δ) ↔ ∃ y : ultM J π, y ∈ Vs (j δ) ∧ (y : W) = x := by
  sorry

theorem main_theorem4_5 [Countable V] {δ α T P S Q R : V} (hδ : IsWoodin δ) (hα : α ∈ δ)
    (hP : IsPoset P S) (hPδ : P ∈ Vs δ) (hQ : IsPoset Q R) (hQδ : Q ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ G, IsGen P S G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ModelsTh (Vs (i α)) (i T)) :
    ∃ A B : V, ∀ G, IsGen Q R G → ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W),
      IsGenExt G W i → ∀ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) →
        IsPoset (ev g (i A)) (ev g (i B)) ∧ ∀ H, IsGen (ev g (i A)) (ev g (i B)) H →
          ∀ (U : Type u) [L.Structure U] [IsZFC U] (k : W → U), IsGenExt H U k →
            ∃ β : U, IsOrd β ∧ ModelsTh (Vs β) (k (i T)) := by
  sorry

theorem main_lemma5_1 {δ : V} (hδ : IsWoodin δ) :
    IsStatIn (power (Vs (succ δ))) (Vs (succ δ)) (selfGen (some omega) δ) ∧
    (∀ b, b ∈ tow (some omega) δ → ∃ c, Stat c ∧ Pr c (selfGen (some omega) δ) ∧ Pr c b) ∧
    ∀ α, IsLim α → δ ∈ α → ∀ G, IsGen (tow none α) (towerRel (tow none α)) G →
      (selfGen (some omega) δ ∈ G ↔ IsGen (tow (some omega) δ) (towerRel (tow (some omega) δ))
        {d | d ∈ G ∧ d ∈ tow (some omega) δ}) := by
  sorry

theorem main_theorem6_2 [Countable V] {δ : V} (hδ : IsWoodinLim δ) :
    ∃ P R : V, IsPoset P R ∧ ∀ G, IsGen P R G →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
        ∃ (K : Set V) (U : L.Substructure W) (_ : IsZFC U) (k : V → U)
          (e : Chang V ↪ₑ[L] Chang U),
          IsGen (colP δ) (colR δ) K ∧ IsGenExt K U k ∧ (∀ x, (k x : W) = i x) ∧
          (∀ x y : W, x ∈ U → y ∈ x → y ∈ U) ∧
          ∀ x : V, ∃ f : W, ∀ z, z ∈ f ↔
            ∃ y : Chang V, (y : V) ∈ x ∧ z = opair (i y) ((e y : U) : W) := by
  sorry

theorem main_remark6_4 [Countable V] {δ P R : V} (hδ : IsWoodinLim δ) (hP : IsPoset P R)
    (hPδ : SizeLt P δ) {G : Set V} (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) : Chang V ≅[L] Chang W := by
  sorry

theorem main_sec7_ad [Countable V] {κ f : V} (hκ : IsMeasurable κ) (hf : IsInj f omega κ)
    (hW : ∀ n, n ∈ (omega : V) → IsWoodin (app f n)) :
    ∃ _ : IsZF (classSub (InL (Rl V))), AD (classSub (InL (Rl V))) := by
  sorry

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
  sorry

end Larson2012
