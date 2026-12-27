module

public import Larson2012.Sharps.SharpTransfer
public import Larson2012.Sharps.SymmetricTransfer
public import Larson2012.Sharps.Basic

/-!
# The sharp of the symmetric reals

* `SymSharp l`: for every generic filter `H` for `Col(ω, <l)` the set of the symmetric reals has a
  sharp in `V[H]`, and it contains the same sentences of `V` as `ℝ^#`.
* `symSharp_of_dense`: it is enough to find, for each condition, one filter with this property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The sharp of the set of the symmetric reals of `V[H]` exists, and it contains the same sentences
of `V` as the set `B`. -/
def SymSharpAt {l : V} (B : V) (H : Generic (levyCol l)) : Prop :=
  ∃ B' : H.Ext, IsSharp (symReals H) B' ∧
    ∀ z, z ∈ sentences (Rl V) → (z ∈ B ↔ H.chkEmb z ∈ B')

/-- For every generic filter `H` for `Col(ω, <l)`, the sharp of the symmetric reals of `V[H]`
contains the same sentences of `V` as `ℝ^#`. -/
def SymSharp (l : V) : Prop :=
  ∀ B, IsSharp (Rl V) B → ∀ H : Generic (levyCol l), SymSharpAt B H

/-- If each condition of `Col(ω, <l)` belongs to a generic filter for which the sharp of the
symmetric reals contains the same sentences of `V` as `ℝ^#`, then this is true for all generic
filters, by the forcing theorem. -/
theorem symSharp_of_dense {l B : V}
    (h : ∀ q, q ∈ colP l → ∃ H : Generic (levyCol l), q ∈ H ∧ SymSharpAt B H)
    (H : Generic (levyCol l)) : SymSharpAt B H := by
  let Φ : ∀ M : ZModel.{u}, M → M → M → M → Prop := fun M R x _ b =>
    ¬ ∃ B', IsSharp R B' ∧ (x ∈ b ↔ x ∈ B')
  have hΦ : UP fun M (c : Fin 4 → M) =>
      ¬ ∃ B', IsSharp (c 0) B' ∧ (c 1 ∈ c 3 ↔ c 1 ∈ B') := by prove_up
  obtain ⟨F, -, hF⟩ := exists_forced (Φ := Φ) hΦ
  have h1 : ∀ z, z ∈ sentences (Rl V) → ∃ B', IsSharp (symReals H) B' ∧
      (H.chkEmb z ∈ H.chkEmb B ↔ H.chkEmb z ∈ B') := fun z hz => by
    by_contra h2
    obtain ⟨q, hq, h3⟩ := ((hF V l z z B).2 H).1 h2
    obtain ⟨H', hq', B', h4, h5⟩ := h q ((hF V l z z B).1 q h3)
    exact ((hF V l z z B).2 H').2 ⟨q, hq', h3⟩
      ⟨B', h4, H'.chkEmb.mem_iff.trans (h5 z hz)⟩
  obtain ⟨B', h2, -⟩ := h1 (opair ∅ ∅) (opair_mem_prod.2 ⟨ord_mem_Vs isLim_omega empty_mem_omega,
    empty_mem_FinSeq _⟩)
  refine ⟨B', h2, fun z hz => ?_⟩
  obtain ⟨B₁, h3, h4⟩ := h1 z hz
  rw [← H.chkEmb.mem_iff, h4, sec7_unique h2 h3]

end Larson2012
