module

public import Larson2012.Sharps.Defs
public import Larson2012.Sharps.Definability
public import Larson2012.Sharps.Height
public import Larson2012.Sharps.Stretching
public import Larson2012.Sharps.SetsOfReals
public import Larson2012.Sharps.ChangModel
public import Larson2012.Sharps.MeasureIndiscernibles
public import Larson2012.Sharps.JonssonIndiscernibles

/-!
# The basic facts on `A^#` (Section 7)

The paper uses the four facts of its list without proof.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Definability in `L(ℝ)` -/

/-- **Section 7** (`sec7:definable`). In `L(ℝ)` every set is definable from a finite set of reals
and ordinals. The finite set of reals is given as a finite sequence. The proof is by induction on
the levels of `L(ℝ)`: an element of the next level is defined from a formula, the level and finitely
many sets that are definable from reals and ordinals, and one real codes finitely many reals. -/
theorem sec7_definable {V : Type u} [L.Structure V] [IsZF V] (z : classSub (InL (Rl V))) :
    ∃ r, r ∈ FinSeq (Rl (classSub (InL (Rl V)))) ∧ IsOD r z := by
  have key : ∀ (P : V → Prop) [IsZF (classSub P)], P = InL (opair ∅ (Rl V)) →
      ∀ z : classSub P, ∃ r, r ∈ FinSeq (Rl (classSub P)) ∧ IsOD r z := by
    rintro _ _ rfl z
    obtain ⟨r, hr, h⟩ := InL.isODR (fun _ h => (notMem_empty _ h).elim) z
    have h0 : InL.set (∅ : V) = ∅ := (InL.emb (opair ∅ (Rl V))).inj (by
      rw [EndEmb.map_empty]; rfl)
    refine ⟨snoc ∅ r, snoc_mem_FinSeq (empty_mem_FinSeq _) hr, IsOD.trans ?_ h⟩
    have h1 : app (snoc ∅ r) ∅ = r :=
      app_snoc_last (M := Rl _) ⟨fun _ h => (notMem_empty _ h).elim,
        fun _ h => (notMem_empty _ h).elim⟩ hr
    have h2 : IsOD (snoc ∅ r) r := by
      conv => arg 2; rw [← h1]
      exact .app (.self _) .empty
    exact .opair (by rw [h0]; exact .empty) h2
  exact key _ inL_rl_eq_pair z

/-- **Section 7** (`sec7:od`). For each fixed finite set of reals `a`, the class of the sets that
are ordinal definable from `a` has a definable wellordering, given by one formula for all `a`. By
reflection each such set is defined in some `V_α` by a formula with a number `n` from `a` and an
ordinal `β`, and the triples `(α, β, n)` are ordered lexicographically. -/
theorem sec7_od : ∃ φ : L.BoundedFormula Empty 3,
    ∀ {V : Type u} [L.Structure V] [IsZF V] (a : V),
      (∀ x : V, IsOD a x → ¬ φ.Realize Empty.elim ![a, x, x]) ∧
      (∀ x y z : V, IsOD a x → IsOD a y → IsOD a z → φ.Realize Empty.elim ![a, x, y] →
        φ.Realize Empty.elim ![a, y, z] → φ.Realize Empty.elim ![a, x, z]) ∧
      ∀ S : V, (∃ x, x ∈ S ∧ IsOD a x) → ∃ x, x ∈ S ∧ IsOD a x ∧
        ∀ y, y ∈ S → IsOD a y → y ≠ x → φ.Realize Empty.elim ![a, x, y] := by
  obtain ⟨φ, hφ⟩ := up_oDLt.{u}
  refine ⟨φ, fun {V} _ _ a => ?_⟩
  have h : ∀ x y : V, φ.Realize Empty.elim ![a, x, y] ↔ ODLt a x y := fun x y =>
    (hφ ⟨V⟩ ![a, x, y]).symm
  simp only [h]
  refine ⟨fun _ _ => ODLt.irrefl, fun _ _ _ _ _ _ => ODLt.trans, fun S hS => ?_⟩
  obtain ⟨x, hx, h1, h2⟩ := exists_oDLt_least hS
  exact ⟨x, hx, h1, fun y hy _ => h2 y hy⟩

variable {V : Type u} [L.Structure V] [IsZFC V] {A B B' : V}

/-! ### The models `Γ(A^#, α)` -/

/-- **Section 7** (`sec7:models`). The models `Γ(A^#, α)` satisfy `V = L(ℝ)`, and their reals are
exactly the elements of `A`. That they satisfy ZF (`IsZFs.isZF`) is part of the definition
`IsEM`. -/
theorem sec7_models (hB : IsSharp A B) {β I : V} (h : IsEM A B β I) [IsZF (setSub (Lv A β))] :
    (∀ z : setSub (Lv A β), InL (Rl (setSub (Lv A β))) z) ∧
      ∀ z : setSub (Lv A β), z ∈ Rl (setSub (Lv A β)) ↔ z.val ∈ A := by
  refine ⟨fun z => ?_, hB.1.mem_Rl_iff h.isOrd h.isZF⟩
  have h1 := h.isZF.inL h.isOrd (self_mem_Lv A β) z
  rwa [show (⟨A, self_mem_Lv A β⟩ : setSub (Lv A β)) = Rl (setSub (Lv A β)) from
    Subtype.ext (hB.1.coe_Rl h.isOrd h.isZF).symm] at h1

/-- **Section 7** (`sec7:measure`), the first fact. If `U` is a normal uniform measure on a cardinal
`κ`, then there is a set `X ∈ U` such that for each `N < ω` any two increasing `N`-tuples from `X`
satisfy the same formulas in `L_κ(ℝ)`, allowing constants for real numbers. The theory that is
satisfied by the finite tuples from `X` is `ℝ^#`.

The set `X` is homogeneous for the satisfaction relation of `L_κ(ℝ)` (`IsMeasOn.exists_homog`), and
the models `Γ(ℝ^#, α)` for countable `α` are the collapses of the hulls of the elements of `ℝ` and
the first `α` elements of `X` (`IsRem.exists_isEM`). -/
theorem sec7_measure {κ U : V} (hκ : IsCard κ) (hω : omega ∈ κ) (hU : IsComplUF U κ κ)
    (hu : ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U)
    (hn : ∀ f, IsFn f κ → (sep κ fun ξ => app f ξ ∈ ξ) ∈ U →
      ∃ γ, (sep κ fun ξ => app f ξ = γ) ∈ U) :
    ∃ X, X ∈ U ∧ (∀ N e e' c p, N ∈ (omega : V) → IsIncr e N X → IsIncr e' N X →
        c ∈ Vs (omega : V) → p ∈ FinSeq (Rl V ∪ N) →
        (interp e p ∈ Sat (Lv (Rl V) κ) c ↔ interp e' p ∈ Sat (Lv (Rl V) κ) c)) ∧
      IsSharp (Rl V) (sep (sentences (Rl V)) fun z => ∃ N e, N ∈ (omega : V) ∧ IsIncr e N X ∧
        psnd z ∈ FinSeq (Rl V ∪ N) ∧ interp e (psnd z) ∈ Sat (Lv (Rl V) κ) (pfst z)) := by
  have h1 : IsMeasOn U κ := ⟨hκ, hω, hU, hu⟩
  have hR : IsRealsOf (Rl V) := ⟨Subset.refl _, fun _ hx _ => hx⟩
  obtain ⟨X, h2, h3, h4⟩ := h1.exists_isEMTheory hn
    (hR.mem_Vs h1.isLim hω) hR.isBase
  exact ⟨X, h2, h3.indisc, hR, h4⟩

/-- **Section 7** (`sec7:jonsson`), the first fact, last sentence: a completely Jónsson cardinal is
enough for the existence of `ℝ^#`.

A submodel `Y ≺ V_θ` with `|Y ∩ κ| = κ`, `ℝ ⊆ Y` and a countably closed trace on some `V_μ`, where
`μ < κ` and not all ordinals below `μ` are in `Y`, gives an elementary embedding of `L_κ(ℝ)` into
itself (`IsComplJonsson.exists_submodel`, `IsElemSub.exists_isCrit`). The partition argument of the
case of a normal measure is applied at its critical point (`IsCrit.exists_isEMTheory`). -/
theorem sec7_jonsson {κ : V} (hκ : IsComplJonsson κ) : ∃ B, IsSharp (Rl V) B :=
  exists_isSharp_of_isComplJonsson hκ ⟨Subset.refl _, fun _ hx _ => hx⟩

/-- **Section 7** (`sec7:unique`), the second fact: `A^#` is unique. For `κ = |A|⁺` the models
`Γ(B, κ)` and `Γ(B', κ)` are both `L_κ(A)`, and their sets of indiscernibles are closed and
unbounded in `κ`. The increasing sequences from the intersection decide both theories. -/
theorem sec7_unique (h : IsSharp A B) (h' : IsSharp A B') : B = B' :=
  IsEMTheory.unique h.1.notMem_omega h.1.omega_leC h.2 h'.2

/-- **Section 7** (`sec7:countable`), the second fact: a set `B` of sentences is `A^#` as soon as
there are transitive models `Γ(B, α)` for all countable ordinals `α`.

The paper states this with a `Δ_0` formula `φ` that says of `(A, {B}, ∈)` that `B` is a complete
and consistent theory of the right kind, so that the structure `Γ(B, α)` is defined, and requires
that `Γ(B, α)` is wellfounded for all countable ordinals `α`. Here these conditions on `B` are part
of the existence of a transitive model `Γ(B, α)`.

The model `Γ(B, α)` is the direct limit of the models for the countable subsets of `α`
(`exists_isEM_of_countable`). -/
theorem sec7_countable (hA : IsRealsOf A) (hB : B ⊆ sentences A) :
    IsSharp A B ↔ ∀ α, IsOrd α → α ≼ᶜ omega → ∃ β I, IsEM A B β I ∧ ot I = α :=
  (and_iff_right hA).trans (isEMTheory_iff_countable (dc_of_choice V) hA.isBase hB)

/-- **Section 7** (`sec7:height`), the third fact. For all cardinals `κ > |A|`, the ordinal height
of `Γ(A^#, κ)` is `κ`, and `κ` is an indiscernible of `Γ(A^#, α)` for all `α > κ`. That the
indiscernibles of `Γ(A^#, α)` form a club of order type `α`, for limit ordinals `α`, is part of the
definition `IsEM`. The ordinals below the indiscernible with a limit index `ξ < κ` are definable
from elements of `A` and indiscernibles with an index below `ξ`, so there are fewer than `κ`. -/
theorem sec7_height (hB : IsSharp A B) {κ : V} (hκ : IsCard κ) (hA : SizeLt A κ) :
    (∀ β I, IsEM A B β I → ot I = κ → β = κ) ∧
      ∀ β I, IsEM A B β I → κ ∈ ot I → κ ∈ I := by
  have hω := omega_mem_of_sizeLt hB.1.omega_leC hκ hA
  have hAω := hB.1.notMem_omega
  exact ⟨fun _ _ h => h.height_eq hAω hκ hA hω, fun _ _ h => h.card_mem hAω hκ hA hω⟩

/-- **Section 7** (`sec7:sets`), the fourth fact. Every set of reals in `L(A)` is definable from
`A^#` and a finite sequence of elements of `A`: for some formula with the code `c` and constants
`p`, the real `x ∈ A` belongs to `X` if and only if the sentence `(c, p⌢x)` belongs to `A^#`. The
set `X` belongs to a model `Γ(A^#, α)`, and a formula defines it there from elements of `A` and
indiscernibles. -/
theorem sec7_sets (hB : IsSharp A B) {X : V} (hX : InL A X) (hXA : X ⊆ A) :
    ∃ c p, c ∈ Vs (omega : V) ∧ p ∈ FinSeq (A ∪ omega) ∧
      ∀ x, x ∈ A → (x ∈ X ↔ opair c (snoc p x) ∈ B) :=
  IsEMTheory.exists_sentence hB.2 hB.1.notMem_omega hX

/-- **Section 8, last paragraphs** (`sec8:preimage`). Every set of reals in `L(ℝ)` is a continuous
preimage of `ℝ^#`, coded as a set of reals. The paper says "every set of reals". By `sec7_sets`, the
real `x` belongs to the set if and only if the sentence `(c, p⌢x)` belongs to `ℝ^#`, for some `c`
and `p`, and a code of this sentence depends continuously on `x`. -/
theorem sec8_preimage (hB : IsSharp (Rl V) B) {u X : V} (hu : IsEnumHF u) (hX : InL (Rl V) X)
    (hXR : X ⊆ Rl V) : ∃ F, IsCts F ∧ X = pre (Rl V) F (codeSet u B) := by
  obtain ⟨c, p, hc, hp, h1⟩ := sec7_sets hB hX hXR
  obtain ⟨F, hF, h2⟩ := exists_isCts_decode hu hc hp
  refine ⟨F, hF, ext fun x => ?_⟩
  rw [mem_pre, codeSet, mem_sep]
  refine ⟨fun hx => ⟨hXR _ hx, hF.1.app_mem (hXR _ hx), ?_⟩, fun ⟨hx, _, h3⟩ => ?_⟩
  · rw [h2 x (hXR _ hx)]; exact (h1 x (hXR _ hx)).1 hx
  · rw [h2 x hx] at h3; exact (h1 x hx).2 h3

/-- **Section 7** (`sec7:chang`). `ℝ^#` is a definable element of the Chang model: it belongs to the
Chang model, and it is the only set that is `ℝ^#` in the sense of the Chang model. The Chang model
contains the models `Γ(ℝ^#, α)` for countable `α`, because the set of the indiscernibles is a
countable set of ordinals. The theory is computed from `Γ(ℝ^#, ω)`, and the Chang model satisfies
the criterion by countable ordinals. -/
theorem sec7_chang (hB : IsSharp (Rl V) B) : ∃ (R₀ B₀ : Chang V), R₀.val = Rl V ∧ B₀.val = B ∧
    R₀ = Rl (Chang V) ∧ IsSharp R₀ B₀ ∧ ∀ B₁, IsSharp R₀ B₁ → B₁ = B₀ := by
  have hR : IsRealsOf (Rl (Chang V)) := ⟨fun _ h => h, fun _ h _ => h⟩
  obtain ⟨B₀, h1, h2, h3⟩ := IsEMTheory.exists_inner (changEmb V)
    (fun α hα => ⟨⟨α, chang_least.2.1 α hα⟩, rfl⟩)
    (fun S hS h => ⟨⟨S, inChang_of_countable hS h⟩, rfl⟩) chang_dc hR.isBase hR.omega_leC
    (B := B) (by rw [changEmb_Rl]; exact hB.2)
  exact ⟨_, B₀, changEmb_Rl, h1, rfl, ⟨hR, h2⟩, fun B₁ h => h3 B₁ h.2⟩

end Larson2012
