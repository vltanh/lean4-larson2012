module

public import Larson2012.Sharps.Defs
public import Larson2012.Sharps.Definability
public import Larson2012.Sharps.Height
public import Larson2012.Sharps.Stretching
public import Larson2012.Sharps.SetsOfReals
public import Larson2012.Sharps.ChangModel
public import Larson2012.Sharps.MeasureIndiscernibles
public import Larson2012.Sharps.JonssonIndiscernibles
public import Larson2012.Sharps.CodedTheories
public import Larson2012.Sharps.ConditionsOfSharp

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
exactly the elements of `A`.

The other properties in the paper's description of these models are parts of the definition `IsEM`:
the model satisfies ZF (`IsZFs.isZF`), and every set in it is definable from a finite set of
indiscernibles and elements of `A`. The theory `A^#` is complete and consistent, because it is the
theory of the finite increasing sequences of indiscernibles in the model for `α = ω`. The model for
`α` is a transitive set and not a set of terms. It is determined by `A^#` and `α`
(`sec7_model_unique`), and the sentences in `A^#` decide the relations `∈` and `=` between the
elements that two terms define.

The instance `IsZF (setSub (Lv A β))` follows from `h.isZF`. It is needed only to write the
statement. -/
theorem sec7_models (hB : IsSharp A B) {β I : V} (h : IsEM A B β I) [IsZF (setSub (Lv A β))] :
    (∀ z : setSub (Lv A β), InL (Rl (setSub (Lv A β))) z) ∧
      ∀ z : setSub (Lv A β), z ∈ Rl (setSub (Lv A β)) ↔ z.val ∈ A := by
  refine ⟨fun z => ?_, hB.1.mem_Rl_iff h.isOrd h.isZF⟩
  have h1 := h.isZF.inL h.isOrd (self_mem_Lv A β) z
  rwa [show (⟨A, self_mem_Lv A β⟩ : setSub (Lv A β)) = Rl (setSub (Lv A β)) from
    Subtype.ext (hB.1.coe_Rl h.isOrd h.isZF).symm] at h1

/-- **Section 7** (`sec7:unique-model`). There is one model `Γ(A^#, α)` for each ordinal `α`. For
two models with the same order type of the indiscernibles, the order isomorphism of the
indiscernibles extends to an isomorphism of the models, because the theory `A^#` decides the
relations between the elements that are definable from indiscernibles and elements of `A`
(`IsFrame.unique`). -/
theorem sec7_model_unique (hB : IsSharp A B) {β β' I I' : V} (h : IsEM A B β I)
    (h' : IsEM A B β' I') (h1 : ot I = ot I') : β = β' ∧ I = I' := by
  obtain ⟨φ, h2⟩ := h.exists_isFrame h'.isOrd_mem h1
  obtain ⟨φ', h3⟩ := h'.exists_isFrame h'.isOrd_mem rfl
  have h4 := h2.unique h3 hB.1.notMem_omega
  exact ⟨h4.1, h4.2.1⟩

/-- **Section 7** (`sec7:measure`), the first fact. If `U` is a normal uniform measure on a cardinal
`κ`, then there is a set `X ∈ U` such that for each `N < ω` any two increasing `N`-tuples from `X`
satisfy the same formulas in `L_κ(ℝ)`, allowing constants for real numbers. The theory that is
satisfied by the finite tuples from `X` is `ℝ^#`.

The set `X` is homogeneous for the satisfaction relation of `L_κ(ℝ)` (`IsMeasOn.exists_homog`), and
the models `Γ(ℝ^#, α)` for countable `α` are the collapses of the hulls of the elements of `ℝ` and
the first `α` elements of `X` (`IsRem.exists_isEM`). -/
theorem sec7_measure {κ U : V} (hκ : IsCard κ) (hU : IsComplUF U κ κ)
    (hu : ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U)
    (hn : ∀ f, IsFn f κ → (sep κ fun ξ => app f ξ ∈ ξ) ∈ U →
      ∃ γ, (sep κ fun ξ => app f ξ = γ) ∈ U) :
    ∃ X, X ∈ U ∧ (∀ N e e' c p, N ∈ (omega : V) → IsIncr e N X → IsIncr e' N X →
        c ∈ Vs (omega : V) → p ∈ FinSeq (Rl V ∪ N) →
        (interp e p ∈ Sat (Lv (Rl V) κ) c ↔ interp e' p ∈ Sat (Lv (Rl V) κ) c)) ∧
      IsSharp (Rl V) (sep (sentences (Rl V)) fun z => ∃ N e, N ∈ (omega : V) ∧ IsIncr e N X ∧
        psnd z ∈ FinSeq (Rl V ∪ N) ∧ interp e (psnd z) ∈ Sat (Lv (Rl V) κ) (pfst z)) := by
  have hω := hU.omega_mem_of_regressive hκ hu hn
  have h1 : IsMeasOn U κ := ⟨hκ, hω, hU, hu⟩
  have hR : IsRealsOf (Rl V) := ⟨Subset.refl _, fun _ hx _ => hx⟩
  obtain ⟨X, h2, h3, h4⟩ := h1.exists_isEMTheory hn
    (hR.mem_Vs h1.isLim hω) hR.isBase
  exact ⟨X, h2, h3.indisc, hR, h4⟩

/-- **Section 7** (`sec7:height`), the third fact. For all cardinals `κ > |A|`, the ordinal height
of `Γ(A^#, κ)` is `κ`, and `κ` is an indiscernible of `Γ(A^#, α)` for all `α > κ`. For a limit
ordinal `α` the indiscernibles of `Γ(A^#, α)` form a club of order type `α`.

The paper prints `Γ(ℝ^#, κ)` for `Γ(A^#, κ)`, and it states the last claim for all `α`. For a
successor ordinal `α` there is a largest indiscernible, and it is an element of the model, so the
indiscernibles are not unbounded. For `α = 0` there are none.

The indiscernibles are closed by remarkability (`IsEM.closed`). The ordinals below the indiscernible
with a limit index `ξ < κ` are definable from elements of `A` and indiscernibles with an index below
`ξ`, so there are fewer than `κ`. -/
theorem sec7_height (hB : IsSharp A B) {κ : V} (hκ : IsCard κ) (hA : SizeLt A κ) :
    (∀ β I, IsEM A B β I → ot I = κ → β = κ) ∧
      (∀ β I, IsEM A B β I → κ ∈ ot I → κ ∈ I) ∧
      ∀ β I, IsEM A B β I → IsLim (ot I) → IsClub β I := by
  have hω := omega_mem_of_sizeLt hB.1.omega_leC hκ hA
  have hAω := hB.1.notMem_omega
  exact ⟨fun _ _ h => h.height_eq hAω hκ hA hω, fun _ _ h => h.card_mem hAω hκ hA hω,
    fun _ _ h => h.isClub hAω⟩

/-- **Section 7** (`sec7:jonsson`), the first fact, last sentence: a completely Jónsson cardinal is
enough. If `κ` is completely Jónsson, then there is a closed unbounded set `X ⊆ κ` such that for
each `N < ω` any two increasing `N`-tuples from `X` satisfy the same formulas in `L_κ(ℝ)`, allowing
constants for real numbers. The theory that is satisfied by the finite tuples from `X` is `ℝ^#`.

A submodel `Y ≺ V_θ` with `|Y ∩ κ| = κ`, `ℝ ⊆ Y` and a countably closed trace on some `V_μ`, where
`μ < κ` and not all ordinals below `μ` are in `Y`, gives an elementary embedding of `L_κ(ℝ)` into
itself (`IsComplJonsson.exists_submodel`, `IsElemSub.exists_isCrit`). The partition argument of the
case of a normal measure is applied at its critical point (`IsCrit.exists_isEMTheory`), and this
gives `ℝ^#` (`exists_isSharp_of_isComplJonsson`). By the third fact (`sec7_height`) the model
`Γ(ℝ^#, κ)` is `L_κ(ℝ)`, and `X` is the set of its indiscernibles. -/
theorem sec7_jonsson {κ : V} (hκ : IsComplJonsson κ) :
    ∃ X, IsClub κ X ∧ (∀ N e e' c p, N ∈ (omega : V) → IsIncr e N X → IsIncr e' N X →
        c ∈ Vs (omega : V) → p ∈ FinSeq (Rl V ∪ N) →
        (interp e p ∈ Sat (Lv (Rl V) κ) c ↔ interp e' p ∈ Sat (Lv (Rl V) κ) c)) ∧
      IsSharp (Rl V) (sep (sentences (Rl V)) fun z => ∃ N e, N ∈ (omega : V) ∧ IsIncr e N X ∧
        psnd z ∈ FinSeq (Rl V ∪ N) ∧ interp e (psnd z) ∈ Sat (Lv (Rl V) κ) (pfst z)) := by
  obtain ⟨B, hB⟩ := exists_isSharp_of_isComplJonsson hκ ⟨Subset.refl _, fun _ hx _ => hx⟩
  have hI := hκ.1
  obtain ⟨β, X, h, h1⟩ := hB.2.2 κ hI.1.1.1
  obtain rfl := (sec7_height hB hI.1.isCard (hI.sizeLt_of_mem (hB.1.mem_Vs hI.1.1 hI.2.1))).1 _ _
    h h1
  refine ⟨X, h.isClub hB.1.notMem_omega (h1 ▸ hI.1.1), fun N e e' c p hN he he' hc hp => ?_, ?_⟩
  · rw [← h.theory N e c p hN he hc hp, h.theory N e' c p hN he' hc hp]
  · rwa [h.eq_emTh hB.2.1 (h1 ▸ h.isOrd.1 _ hI.2.1)] at hB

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
of the existence of a transitive model `Γ(B, α)`. The form with the formula `φ` is `sec7_delta0`.

The model `Γ(B, α)` is the direct limit of the models for the countable subsets of `α`
(`exists_isEM_of_countable`). -/
theorem sec7_countable (hA : IsRealsOf A) (hB : B ⊆ sentences A) :
    IsSharp A B ↔ ∀ α, IsOrd α → α ≼ᶜ omega → ∃ β I, IsEM A B β I ∧ ot I = α :=
  (and_iff_right hA).trans (isEMTheory_iff_countable (dc_of_choice V) hA.isBase hB)

/-- **Section 7** (`sec7:delta0`), the second fact. There is a `Δ₀` formula `φ` such that for every
set of reals `A = ℝ ∩ L(A)` a set `B` of sentences is `A^#` if and only if `φ` holds of `B` and
`Γ(B, α)` is wellfounded for all countable ordinals `α`.

In the paper `B` is a subset of `A`, because the elements of `A` code the sentences, and `φ` is
evaluated in `⟨A, {B}, ∈⟩`. Here `B` is a set of sentences with constants for the elements of `A`
and for the indiscernibles `i_n`. For this reason the parameters of `φ` are `V_ω`, the set
`FinSeq (A ∪ ω)` of the finite sequences of constants, and `B`: the bounded quantifiers range over
the hereditarily finite sets, the finite sequences of constants, and the sentences in `B`. The form
with a set `C ⊆ A` of codes is `sec7_delta0_coded`.

The formula `φ` expresses the conditions `IsThy` (`exists_delta0_isThy`). They say that `B` is a
truth definition for the terms, that `=` and `∈` between terms are an equality and an extensional
relation, that the axioms of ZF and `V = L(ℝ)` hold, that the reals are the constants for the
elements of `A`, and that the `i_n` are remarkable indiscernibles.

The structure `Γ(B, α)` is given by its terms. The term `t = (c, s)` stands for the element that the
formula with the code `c` defines from the finite sequence `s` of elements of `A` and ordinals below
`α`, which are the indices of indiscernibles (`sharpTerms A α`). The relation `∈` between terms is
`TermMem A B α`: the theory `B` says that the element for `t` belongs to the element for `t'`. If
`Γ(B, α)` has a transitive model, then `TermMem` is the relation `∈` between the elements of this
model that the terms define (`IsFrame.termMem_iff`). In this case a term that defines no element is
not related to any term. In general `TermMem` contains the relation that is given by the sentence
`t ∈ t'` constructed from the two definitions (`SntMem.termMem`), so if `TermMem` is wellfounded,
then so is `Γ(B, α)`. For a theory `B` that satisfies `φ` the two relations are wellfounded for all
countable `α` in the same cases (`IsThy.wf_sntMem_iff`). Wellfoundedness is stated with minimal
elements of nonempty sets of terms.

The sharp satisfies the conditions, because `Γ(A^#, ω)` is a model of its theory in which every
element has a term (`IsSharp.isThy`), and the relation `∈` between the terms is that between their
values (`IsSharp.exists_minimal_term`). Conversely, the conditions and the wellfoundedness of
`Γ(B, ω)` give a level `L_γ(A)` with remarkable indiscernibles that have the theory `B`
(`IsThy.exists_isRem`). These are stretched along every countable limit ordinal
(`IsRem.exists_stretch`), the hulls of the initial segments are the models `Γ(B, α)` for countable
`α`, and `sec7_countable` applies. The uniqueness is `sec7_unique`. -/
theorem sec7_delta0 : ∃ φ : L.BoundedFormula Empty 3, IsDelta0 φ ∧
    ∀ {V : Type u} [L.Structure V] [IsZFC V] {A B : V}, IsRealsOf A → B ⊆ sentences A →
      (IsSharp A B ↔ φ.Realize Empty.elim ![Vs omega, FinSeq (A ∪ omega), B] ∧
        ∀ α, IsOrd α → α ≼ᶜ omega → ∀ T, T ⊆ sharpTerms A α → T ≠ ∅ →
          ∃ t, t ∈ T ∧ ∀ t', t' ∈ T → ¬ TermMem A B α t' t) := by
  obtain ⟨φ, hφ, h⟩ := exists_delta0_isThy.{u}
  refine ⟨φ, hφ, fun {V} _ _ {A B} hA hB => ?_⟩
  rw [← h]
  exact isSharp_iff_isThy (dc_of_choice V) hA hB

/-- **Section 7** (`sec7:delta0`), the second fact for sets of codes. As in the paper, the theory is
a set of reals: `C ⊆ A` consists of the codes of the sentences, for the coding `decode u` that is
given by an enumeration `u` of `V_ω`. There is a `Δ₀` formula `ψ` such that for every set of reals
`A = ℝ ∩ L(A)` a set `C ⊆ A` is the set of the codes in `A` of the sentences of `A^#` if and only if
`ψ` holds of `C` and, for the set `B` of the sentences that the elements of `C` code, `Γ(B, α)` is
wellfounded for all countable ordinals `α`. At most one set `C ⊆ A` has these two properties.

The formula `ψ` says that the elements of `C` code sentences, that every element of `A` with the
same value as an element of `C` belongs to `C`, and that the set `B = decodeSet u C` satisfies the
conditions `IsThy` of `sec7_delta0` (`isThyCodes_iff`). In these conditions `B` occurs only in
statements `(y, q) ∈ B`. Such a statement says that some `x ∈ C` codes the sentence `(y, q)`, which
is a comparison of digits of reals (`Codes`). The wellfoundedness `WfTerms A B` is that of
`sec7_delta0`. Every sentence has a code in `A`, because its sequence of constants belongs to `L(A)`
(`exists_code`), so `C` and `B` determine each other.

The paper evaluates the formula in the structure `⟨A, {B}, ∈⟩`. No real is an element of a real, so
the formula needs also the digits of the reals and the coding of formulas and finite sequences,
which the paper leaves implicit. Here they are given by the parameters `V_ω`, the set
`FinSeq (A ∪ ω)` of the finite sequences of constants, and `u`, next to `A` and `C`. So the bounded
quantifiers of `ψ` range over the elements of all these sets, and not only over those of `A`. -/
theorem sec7_delta0_coded : ∃ ψ : L.BoundedFormula Empty 5, IsDelta0 ψ ∧
    ∀ {V : Type u} [L.Structure V] [IsZFC V] {A u : V}, IsRealsOf A → IsEnumHF u →
      (∀ C, C ⊆ A → ((∃ B, IsSharp A B ∧ C = A ∩ codeSet u B) ↔
        ψ.Realize Empty.elim ![Vs omega, FinSeq (A ∪ omega), A, u, C] ∧
          WfTerms A (decodeSet u C))) ∧
      ∀ C C', C ⊆ A → C' ⊆ A →
        ψ.Realize Empty.elim ![Vs omega, FinSeq (A ∪ omega), A, u, C] ∧
          WfTerms A (decodeSet u C) →
        ψ.Realize Empty.elim ![Vs omega, FinSeq (A ∪ omega), A, u, C'] ∧
          WfTerms A (decodeSet u C') → C = C' := by
  obtain ⟨ψ, hψ, h⟩ := exists_delta0_isThyCodes.{u}
  refine ⟨ψ, hψ, fun {V} _ _ {A u} hA hu => ?_⟩
  have key : ∀ C, C ⊆ A → ((∃ B, IsSharp A B ∧ C = A ∩ codeSet u B) ↔
      ψ.Realize Empty.elim ![Vs omega, FinSeq (A ∪ omega), A, u, C] ∧
        WfTerms A (decodeSet u C)) := fun C hC => by
    rw [← h, isThyCodes_iff hA hC]
    constructor
    · rintro ⟨B, hB, h1⟩
      have h2 : decodeSet u C = B := h1 ▸ decodeSet_inter_codeSet hA hu hB.2.1
      obtain ⟨h3, h4⟩ := (isSharp_iff_isThy (dc_of_choice V) hA hB.2.1).1 hB
      rw [h2]
      exact ⟨⟨hB.2.1, h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨_, (isSharp_iff_isThy (dc_of_choice V) hA h1).2 ⟨h3, h4⟩, h2⟩
  refine ⟨key, fun C C' hC hC' h1 h2 => ?_⟩
  obtain ⟨B, hB, rfl⟩ := (key C hC).2 h1
  obtain ⟨B', hB', rfl⟩ := (key C' hC').2 h2
  rw [sec7_unique hB hB']

/-- **Section 7** (`sec7:sets`), the fourth fact. Every set of reals in `L(A)` is definable from
`A^#` and a finite sequence of elements of `A`: for some formula with the code `c` and constants
`p`, the set `X` consists of the `x ∈ A` for which the sentence `(c, p⌢x)` belongs to `A^#`. The
set `X` belongs to a model `Γ(A^#, α)`, and a formula defines it there from elements of `A` and
indiscernibles. The entries of `p` that are natural numbers are the constants for them. -/
theorem sec7_sets (hB : IsSharp A B) {X : V} (hX : InL A X) (hXR : X ⊆ Rl V) :
    ∃ c p, c ∈ Vs (omega : V) ∧ p ∈ FinSeq (A ∪ omega) ∧
      X = sep A fun x => opair c (snoc p x) ∈ B := by
  obtain ⟨c, p, hc, hp, h⟩ := IsEMTheory.exists_sentence hB.2 hB.1.notMem_omega hX
  have h1 : X ⊆ A := fun x hx => hB.1.2 x (hXR x hx) (hX.mem hx)
  refine ⟨c, p, hc, hp, ext fun x => ?_⟩
  rw [mem_sep]
  exact ⟨fun hx => ⟨h1 x hx, (h x (h1 x hx)).1 hx⟩, fun hx => (h x hx.1).2 hx.2⟩

/-- **Section 8, last paragraphs** (`sec8:preimage`). Every set of reals in `L(ℝ)` is a continuous
preimage of `ℝ^#`, coded as a set of reals. The paper says "every set of reals". By `sec7_sets`, the
real `x` belongs to the set if and only if the sentence `(c, p⌢x)` belongs to `ℝ^#`, for some `c`
and `p`, and a code of this sentence depends continuously on `x`. -/
theorem sec8_preimage (hB : IsSharp (Rl V) B) {u X : V} (hu : IsEnumHF u) (hX : InL (Rl V) X)
    (hXR : X ⊆ Rl V) : ∃ F, IsCts F ∧ X = pre (Rl V) F (codeSet u B) := by
  obtain ⟨c, p, hc, hp, rfl⟩ := sec7_sets hB hX hXR
  obtain ⟨F, hF, h2⟩ := exists_isCts_decode hu hc hp
  refine ⟨F, hF, ext fun x => ?_⟩
  rw [mem_pre, codeSet, mem_sep, mem_sep]
  exact and_congr_right fun hx => by rw [h2 x hx]; exact (and_iff_right (hF.1.app_mem hx)).symm

/-- The main step of `sec7_chang` (`sec7:chang`): the Chang model contains `ℝ^#`, and this is the
only set that is `ℝ^#` in the sense of the Chang model. The Chang model contains the models
`Γ(ℝ^#, α)` for countable `α`, because the set of the indiscernibles is a countable set of ordinals.
The theory is computed from `Γ(ℝ^#, ω)`, and the Chang model satisfies the criterion by countable
ordinals. -/
theorem IsSharp.exists_chang (hB : IsSharp (Rl V) B) : ∃ (R₀ B₀ : Chang V), R₀.val = Rl V ∧
    B₀.val = B ∧ R₀ = Rl (Chang V) ∧ IsSharp R₀ B₀ ∧ ∀ B₁, IsSharp R₀ B₁ → B₁ = B₀ := by
  have hR : IsRealsOf (Rl (Chang V)) := ⟨fun _ h => h, fun _ h _ => h⟩
  obtain ⟨B₀, h1, h2, h3⟩ := IsEMTheory.exists_inner (changEmb V)
    (fun α hα => ⟨⟨α, chang_least.2.1 α hα⟩, rfl⟩)
    (fun S hS h => ⟨⟨S, inChang_of_countable hS h⟩, rfl⟩) chang_dc hR.isBase hR.omega_leC
    (B := B) (by rw [changEmb_Rl]; exact hB.2)
  exact ⟨_, B₀, changEmb_Rl, h1, rfl, ⟨hR, h2⟩, fun B₁ h => h3 B₁ h.2⟩

theorem up_isSharp_rl : UP.{u} fun M (c : Fin 1 → M) => IsSharp (Rl M) (c 0) := by
  unfold IsSharp IsRealsOf
  simp only [isEM_iff]
  unfold IsIncr interp cases sentences ot
  prove_up

/-- **Section 7** (`sec7:chang`). `ℝ^#` is a definable element of the Chang model: one formula
without parameters defines it in the Chang model of every model of ZFC in which `ℝ^#` exists. The
formula says of `x` that it is `ℝ^#`, and the set `ℝ^#` is the only element of the Chang model that
is `ℝ^#` in the sense of the Chang model (`IsSharp.exists_chang`). -/
theorem sec7_chang : ∃ φ : L.BoundedFormula Empty 1,
    ∀ {V : Type u} [L.Structure V] [IsZFC V] {B : V}, IsSharp (Rl V) B →
      ∃ B₀ : Chang V, B₀.val = B ∧ IsSharp (Rl (Chang V)) B₀ ∧
        ∀ x : Chang V, φ.Realize Empty.elim ![x] ↔ x = B₀ := by
  obtain ⟨φ, hφ⟩ := up_isSharp_rl.{u}
  refine ⟨φ, fun {V} _ _ {B} hB => ?_⟩
  obtain ⟨_, B₀, -, h1, rfl, h2, h3⟩ := hB.exists_chang
  refine ⟨B₀, h1, h2, fun x => (hφ ⟨Chang V⟩ ![x]).symm.trans ⟨h3 x, ?_⟩⟩
  rintro rfl
  exact h2

end Larson2012
