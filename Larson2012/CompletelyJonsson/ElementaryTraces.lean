module

public import Larson2012.StationaryTower.StationarySets
public import Larson2012.External.Presat.EndExtension

/-!
# Stationary sets and elementary submodels

* `exists_closedSeq_isElem`: the sets that are closed under a suitable function on the finite
  sequences are elementary submodels of `(B, ∈, g, c)`. This is Remark 1.2 for `IsElem`.
* `exists_isElem_between`: the downward Löwenheim–Skolem theorem for `IsElem`, by the hull.
* `exists_isElem_trace`: for a stationary set `a` some elementary submodel `X` of size at most
  `|⋃ a| + ℵ_0` satisfies `X ∩ ⋃ a ∈ a`.
* `isStatIn_of_isElem`: a set is stationary in `P(T)` if it contains `X ∩ T` for some elementary
  submodel `X` that contains given parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Remark 1.2** for the elementary submodels `IsElem B g c`: a set that is closed under a
suitable function is an elementary submodel. -/
theorem exists_closedSeq_isElem {B g c : V} (hB : IsAlg B g c) : ∃ f, IsFunc f (FinSeq B) B ∧
    ∀ A, A ⊆ B → ClosedSeq f A → IsElem B g c A := by
  have hval : ∀ s i, s ∈ FinSeq B → app s i ∈ B := fun s i hs => by
    obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
    by_cases hi : i ∈ n
    · exact hs.app_mem hi
    · rw [show app s i = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨y, hy, -⟩ := mem_app.1 hz
        exact hi (opair_mem_prod.1 (hs.1 _ hy)).1]
      exact hB.empty_mem
  -- an enumeration of the Skolem functions
  obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
  obtain ⟨e, -, he, he'⟩ := exists_enum_omega (lam B fun x => x)
    (h1.sizeLt_iff.1 (sizeLt_Sk (B := B) (g := g) (c := c) h1.smallCard))
  have hsk : ∀ i, i ∈ (omega : V) → app e i ∈ Sk B g c := fun i hi =>
    (he i hi).elim id fun h => h ▸ skBase_subset _ (by simp [skBase])
  obtain ⟨F, hF, hF'⟩ := exists_closedSeq_all (X := B)
    (F := fun i => lam (FinSeq B) fun s => app (app e i) (app s ∅)) (by prove_def) fun i hi =>
      (isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]; exact Sk.app_mem hB (hsk i hi) (hval s ∅ hs)
  have hP : IsFunc (lam (FinSeq B) fun s => opair (app s ∅) (app s (succ ∅))) (FinSeq B) B :=
    (isFn_lam _).isFunc fun s hs => by
      rw [app_lam hs]; exact hB.opair_mem _ _ (hval s _ hs) (hval s _ hs)
  obtain ⟨f, hf, hf'⟩ := exists_closedSeq_and hF hP
  refine ⟨f, hf, fun A hA hcl => ?_⟩
  obtain ⟨h2, h3⟩ := hf' A hA hcl
  refine ⟨hA, ⟨_, app_empty_mem hcl⟩, fun x y hx hy => ?_, fun k hk x hx => ?_⟩
  · have hs : ∀ i, ![x, y] i ∈ A := fun i => by fin_cases i <;> assumption
    have h4 := h3 _ (sq_mem_FinSeq hs)
    rw [app_lam (FinSeq_subset hA _ (sq_mem_FinSeq hs))] at h4
    have h5 := app_sq hs 0
    have h6 := app_sq hs 1
    simp only [num, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h5 h6
    rwa [h5, h6] at h4
  · obtain ⟨i, hi, rfl⟩ := he' k hk
    have hs : ∀ j, ![x] j ∈ A := fun j => by fin_cases j; exact hx
    have h4 := hF' A hA h2 i hi _ (sq_mem_FinSeq hs)
    rw [app_lam (FinSeq_subset hA _ (sq_mem_FinSeq hs))] at h4
    have h5 := app_sq hs 0
    simp only [num, Fin.isValue, Matrix.cons_val_fin_one] at h5
    rwa [h5] at h4

/-- The hull of a set of size at most an infinite ordinal has at most that size. -/
theorem Hull_leC {B g c S μ : V} (hμ : omega ≼ᶜ μ) (hS : S ≼ᶜ μ) : Hull B g c S ≼ᶜ μ :=
  sizeLt_csucc_iff.1 (sizeLt_Hull (smallCard_csucc hμ) (sizeLt_csucc_iff.2 hS))

/-- The union of two sets of size at most an infinite set has at most that size. -/
theorem union_leC_of_infinite {x y μ : V} (hμ : omega ≼ᶜ μ) (hx : x ≼ᶜ μ) (hy : y ≼ᶜ μ) :
    x ∪ y ≼ᶜ μ :=
  sizeLt_csucc_iff.1 ((smallCard_csucc hμ).union (sizeLt_csucc_iff.2 hx) (sizeLt_csucc_iff.2 hy))

theorem singleton_leC_of_infinite {x μ : V} (hμ : omega ≼ᶜ μ) : upair x x ≼ᶜ μ :=
  sizeLt_csucc_iff.1 ((smallCard_csucc hμ).singleton x)

theorem inter_eq_of_between {X Y T : V} (h1 : X ∩ T ⊆ Y) (h2 : Y ⊆ X) : Y ∩ T = X ∩ T :=
  ext fun z => ⟨fun hz => mem_inter.2 ⟨h2 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩,
    fun hz => mem_inter.2 ⟨h1 z hz, (mem_inter.1 hz).2⟩⟩

/-- A subset `S` of an elementary submodel `X` is contained in an elementary submodel `Y ⊆ X` of
size at most `|S| + ℵ_0`, by the hull of `S`. -/
theorem exists_isElem_between {B g c X S : V} (hB : IsAlg B g c) (hX : IsElem B g c X)
    (hS : S ⊆ X) : ∃ Y, IsElem B g c Y ∧ S ⊆ Y ∧ Y ⊆ X ∧
      ∀ μ, omega ≼ᶜ μ → S ≼ᶜ μ → Y ≼ᶜ μ := by
  have h1 : S ∪ upair c c ⊆ X := fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact hS z hz
    · rw [mem_upair, or_self] at hz
      exact hz ▸ (isElem_iff.1 hX).const
  refine ⟨Hull B g c (S ∪ upair c c), isElem_Hull hB (Subset.trans h1 hX.1) ⟨c, by simp⟩,
    fun z hz => subset_Hull z (mem_union.2 (.inl hz)), Hull_subset h1 hX, fun μ hμ hSμ =>
    Hull_leC hμ (union_leC_of_infinite hμ hSμ (singleton_leC_of_infinite hμ))⟩

/-- For a stationary set `a`, some elementary submodel `X` of size at most `|⋃ a| + ℵ_0` satisfies
`X ∩ ⋃ a ∈ a`. This follows from the projection lemma, by the hull of the trace. -/
theorem exists_isElem_trace {B g c a : V} (hB : IsAlg B g c) (ha : Stat a) (haB : sUnion a ⊆ B) :
    ∃ X, IsElem B g c X ∧ X ∩ sUnion a ∈ a ∧ ∀ μ, omega ≼ᶜ μ → sUnion a ≼ᶜ μ → X ≼ᶜ μ := by
  obtain ⟨f, hf, hf'⟩ := exists_closedSeq_isElem hB
  obtain ⟨C, h1, h2, h3⟩ := (isStatIn_iff.1 (lemma1_3_2 haB ha)).2.2 f hf
  have h4 := hf' C (mem_power.1 h2) h3
  have h5 := ((mem_sep).1 h1).2
  obtain ⟨X, h6, h7, h8, h9⟩ := exists_isElem_between hB h4
    (S := C ∩ sUnion a) fun z hz => (mem_inter.1 hz).1
  exact ⟨X, h6, inter_eq_of_between h7 h8 ▸ h5, fun μ hμ haμ => h9 μ hμ ((leC_of_subset fun z hz =>
    (mem_inter.1 hz).2).trans haμ)⟩

/-- A family `a` of subsets of `T` is stationary in `P(T)` if for each parameter `p` some elementary
submodel `X` of some algebra on some `V_l` contains `p` and satisfies `X ∩ T ∈ a`. -/
theorem isStatIn_of_isElem {T a : V} (hT : T ≠ ∅) (ha : a ⊆ power T)
    (h : ∀ p : V, ∃ l g c X, IsLim l ∧ IsAlg (Vs l) g c ∧ IsElem (Vs l) g c X ∧ p ∈ X ∧
      X ∩ T ∈ a) : IsStatIn (power T) T a := by
  refine isStatIn_iff.2 ⟨hT, ha, fun f hf => ?_⟩
  obtain ⟨l, g, c, X, hl, hB, hX, hfX, hXa⟩ := h f
  exact ⟨_, hXa, ha _ hXa, hX.closedSeq_inter hl hB hf hfX⟩

end Larson2012
