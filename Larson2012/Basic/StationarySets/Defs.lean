module

public import Larson2012.Basic.SetTheory.SeqClosure

/-!
# Clubs and stationary sets: definitions

The notions of Section 1 of P. B. Larson, *Six lectures on the stationary tower*. The clubs of
`P(X)` are given by functions from the finite sequences of elements of `X` to `X`.

* `pkEq X κ` is `[X]^κ`. The set `[X]^{<κ}` is `Pk κ X`.
* `IsClubIn S X c`, `IsStatIn S X a`: `c` is club, `a` is stationary, in `S`, where `S` is one of
  `P(X)`, `[X]^κ`, `[X]^{<κ}`.
* `Club c`, `Stat a`: `c` is club in `P(⋃ c)`, `a` is stationary in `P(⋃ a)`.
* `meet a b`: the set of the subsets of `⋃ a ∪ ⋃ b` whose traces are in `a` and in `b`.
* `IsClubOrd C α`: `C` is a closed unbounded subset of the ordinal `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `[X]^κ`: the set of the subsets of `X` of size `κ`. -/
noncomputable def pkEq (X κ : V) : V := sep (power X) fun A => A ≼ᶜ κ ∧ κ ≼ᶜ A

@[defn] protected theorem DT.pkEq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => pkEq (f c) (g c) := by unfold Larson2012.pkEq; prove_def

@[simp] theorem mem_pkEq {X κ A : V} : A ∈ pkEq X κ ↔ A ⊆ X ∧ A ≼ᶜ κ ∧ κ ≼ᶜ A := by
  rw [pkEq, mem_sep, mem_power]

/-- **Definition 1.1.** The set `c` is club in `S`, where `S` is `P(X)`, `[X]^κ` or `[X]^{<κ}`:
for some function `f : X^{<ω} → X`, it is the set of the elements of `S` that are closed under `f`.
-/
def IsClubIn (S X c : V) : Prop :=
  ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ∈ c ↔ A ∈ S ∧ ClosedSeq f A

/-- **Definition 1.1.** The set `a ⊆ P(X)` is stationary in `S`, where `X` is nonempty and `S` is
`P(X)`, `[X]^κ` or `[X]^{<κ}`: it intersects every set that is club in `S`. -/
def IsStatIn (S X a : V) : Prop :=
  X ≠ ∅ ∧ a ⊆ power X ∧ ∀ c, IsClubIn S X c → ∃ A, A ∈ a ∧ A ∈ c

/-- The set `c` is club in `P(⋃ c)`. -/
def Club (c : V) : Prop := IsClubIn (power (sUnion c)) (sUnion c) c

/-- The set `a` is stationary in `P(⋃ a)`. -/
def Stat (a : V) : Prop := IsStatIn (power (sUnion a)) (sUnion a) a

section

variable {f g h : (Fin n → V) → V}

@[defn] protected theorem DP.isClubIn (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsClubIn (f c) (g c) (h c) := by unfold IsClubIn; prove_def

@[defn] protected theorem DP.isStatIn (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsStatIn (f c) (g c) (h c) := by unfold IsStatIn; prove_def

@[defn] protected theorem DP.club (hf : DT f) : DP fun c => Club (f c) := by
  unfold Club; prove_def

@[defn] protected theorem DP.stat (hf : DT f) : DP fun c => Stat (f c) := by
  unfold Stat; prove_def

end

/-- `C` is a closed unbounded subset of the ordinal `α`. -/
def IsClubOrd (C α : V) : Prop :=
  C ⊆ α ∧ (∀ β, β ∈ α → ∃ γ, γ ∈ C ∧ β ⊆ γ) ∧
    ∀ β, β ∈ α → IsLim β → (∀ ξ, ξ ∈ β → ∃ γ, γ ∈ C ∧ γ ∈ β ∧ ξ ⊆ γ) → β ∈ C

@[defn] protected theorem DP.isClubOrd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsClubOrd (f c) (g c) := by unfold IsClubOrd; prove_def

end ZF

/-- The set of the `X ⊆ ⋃ a ∪ ⋃ b` with `X ∩ ⋃ a ∈ a` and `X ∩ ⋃ b ∈ b`. -/
noncomputable def meet [IsZFC V] (a b : V) : V :=
  sep (power (sUnion a ∪ sUnion b)) fun X => X ∩ sUnion a ∈ a ∧ X ∩ sUnion b ∈ b

end Larson2012
