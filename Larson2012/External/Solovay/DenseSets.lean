module

public import Larson2012.External.Solovay.Decision

/-!
# Generic filters of small forcing notions in a collapse extension

Let `U` look like an extension of `W` by `Col(ω, <κ)`, and let `ℚ` be a forcing notion of `V_κ` in
`W`. In `U` there is a sequence of length `ω` of all dense subsets of `ℚ` that belong to `W`
(`CollapseLike.exists_enum_dense`). A filter that meets all members of the sequence is generic
over `W` (`CollapseLike.exists_generic`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- `D` is a dense subset of `ℚ`. -/
def DenseIn {W : Type u} [L.Structure W] [IsZF W] (ℚ : ForcingNotion W) (D : W) : Prop :=
  D ⊆ ℚ.P ∧ ∀ p, p ∈ ℚ.P → ∃ d, d ∈ D ∧ Le ℚ.P ℚ.R d p

/-- The sequence `f` of `U` enumerates the dense subsets of `ℚ` that belong to `W`. -/
def EnumDense {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (ℚ : ForcingNotion W) (f : U) : Prop :=
  IsFn f omega ∧ (∀ k, k ∈ (omega : U) → ∃ D, DenseIn ℚ D ∧ app f k = e D) ∧
    ∀ D, DenseIn ℚ D → ∃ k, k ∈ (omega : U) ∧ app f k = e D

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- A filter on `ℚ` that meets the dense sets of `W` is generic. -/
theorem exists_generic_of_dense [IsZF W] [IsZF U] {e : EndEmb W U} {ℚ : ForcingNotion W} {g : U}
    (h1 : g ⊆ e ℚ.P) (h2 : ∀ p, p ∈ g → ∀ q, Le (e ℚ.P) (e ℚ.R) p q → q ∈ g)
    (h3 : ∀ p, p ∈ g → ∀ q, q ∈ g → ∃ r, r ∈ g ∧ Le (e ℚ.P) (e ℚ.R) r p ∧ Le (e ℚ.P) (e ℚ.R) r q)
    (h4 : ∀ D, DenseIn ℚ D → ∃ d, d ∈ e D ∧ d ∈ g) : ∃ k : Generic ℚ, IsImg e k g := by
  refine e.genIn_iff.1 ⟨fun p hp => h1 p hp, h2, h3, fun D hD h5 => ?_⟩
  obtain ⟨D, hD', rfl⟩ := e.mem_map.1 hD
  exact h4 D ⟨mem_power.1 hD', fun p hp => by
    obtain ⟨d, hd, h6⟩ := h5 _ (e.mem_iff.2 hp)
    obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
    exact ⟨d, hd', e.le_iff.1 h6⟩⟩

/-- A filter on `ℚ` that meets the dense sets of an enumeration is generic. -/
theorem EnumDense.exists_generic [IsZF W] [IsZF U] {e : EndEmb W U} {ℚ : ForcingNotion W} {f g : U}
    (hf : EnumDense e ℚ f) (h1 : g ⊆ e ℚ.P)
    (h2 : ∀ p, p ∈ g → ∀ q, Le (e ℚ.P) (e ℚ.R) p q → q ∈ g)
    (h3 : ∀ p, p ∈ g → ∀ q, q ∈ g → ∃ r, r ∈ g ∧ Le (e ℚ.P) (e ℚ.R) r p ∧ Le (e ℚ.P) (e ℚ.R) r q)
    (h4 : ∀ k, k ∈ (omega : U) → ∃ d, d ∈ app f k ∧ d ∈ g) : ∃ k : Generic ℚ, IsImg e k g :=
  exists_generic_of_dense h1 h2 h3 fun D hD => by
    obtain ⟨k, hk, h5⟩ := hf.2.2 D hD
    rw [← h5]; exact h4 k hk

variable [IsZFC W] [IsZFC U]

namespace CollapseLike

variable {e : EndEmb W U} {κ : W}

/-- A set of the ground model in `V_κ` is countable in the extension. -/
theorem leC_omega (h : CollapseLike e κ) {x : W} (hx : x ∈ Vs κ) : e x ≼ᶜ omega :=
  EndEmb.countable_of_sizeLt h.omega1 (h.inacc.sizeLt_of_mem hx)

/-- The dense subsets in `W` of a small forcing notion have an enumeration of length `ω`. -/
theorem exists_enum_dense (h : CollapseLike e κ) {ℚ : ForcingNotion W} (hℚ : ℚ.P ∈ Vs κ) :
    ∃ f, EnumDense e ℚ f := by
  let 𝒟 : W := sep (power ℚ.P) fun D => ∀ p, p ∈ ℚ.P → ∃ d, d ∈ D ∧ Le ℚ.P ℚ.R d p
  have h𝒟 : ∀ D, D ∈ 𝒟 ↔ DenseIn ℚ D := fun D => (mem_sep).trans (and_congr_left' mem_power)
  have hP : DenseIn ℚ ℚ.P := ⟨Subset.refl _, fun p hp => ⟨p, hp, ℚ.isPoset.refl hp⟩⟩
  have h1 : 𝒟 ∈ Vs κ := isTrans_mem_Vs h.inacc.isLim (fun z hz => ((mem_sep).1 hz).1)
    (power_mem_Vs h.inacc.isLim hℚ)
  obtain ⟨f, hf, h2, h3⟩ := exists_enum_omega (e ℚ.P) (h.leC_omega h1)
  refine ⟨f, hf, fun k hk => ?_, fun D hD => h3 _ (e.mem_iff.2 ((h𝒟 D).2 hD))⟩
  rcases h2 k hk with h4 | h4
  · obtain ⟨D, hD, h5⟩ := e.mem_map.1 h4; exact ⟨D, (h𝒟 D).1 hD, h5⟩
  · exact ⟨_, hP, h4⟩

end CollapseLike

end Larson2012
