module

public import Larson2012.ChangModel.Absoluteness
public import SetModel.OrdinalDefinability.InL
public import SetModel.SetTheory.LeastLevel
public import SetModel.Suslin.SuslinTrees

/-!
# The set `A^#` (Section 7)

Let `A` be a set of reals with `L(A) ∩ ℝ = A`. The theory `A^#` is in the language of set theory
with a constant symbol `c_x` for each `x ∈ A` and constant symbols `i_n`, `n < ω`, for ordinal
indiscernibles. Here a sentence of this language is a pair `(c, p)`: `c ∈ V_ω` is the code of a
formula, as in `SetModel.SetTheory.Satisfaction`, and `p` is the finite sequence of the constants
that are substituted for its free variables. The entry `x ∈ A` of `p` stands for `c_x`, and the
entry `n < ω` for `i_n`.

* `interp e p`: the assignment that `p` gives, when `i_n` denotes the ordinal `e(n)`.
* `IsEM A B β I`: the model `L_β(A)` with the set `I` of indiscernibles is `Γ(B, α)`, for the order
  type `α` of `I`.
* `IsSharp A B`: the theory `B` is `A^#`.
* `codeSet u B`: the set of the reals that code an element of `B`, for an enumeration `u` of `V_ω`.
  The paper treats `A^#` as a subset of `A` through such a coding.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `e` is an increasing function from the ordinal `N` to the set `I` of ordinals. -/
def IsIncr (e N I : V) : Prop :=
  IsFunc e N I ∧ ∀ i j, j ∈ N → i ∈ j → app e i ∈ app e j

@[defn] protected theorem DP.isIncr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsIncr (f c) (g c) (h c) := by unfold Larson2012.IsIncr; prove_def

/-- The set `x` if `P` holds, and `y` otherwise. -/
noncomputable def cases (P : Prop) (x y : V) : V := sep x (fun _ => P) ∪ sep y fun _ => ¬ P

@[defn] protected theorem DT.cases {P : (Fin n → V) → Prop} {f g : (Fin n → V) → V} (hP : DP P)
    (hf : DT f) (hg : DT g) : DT fun c => cases (P c) (f c) (g c) := by
  unfold Larson2012.cases; prove_def

theorem cases_pos {P : Prop} (h : P) (x y : V) : cases P x y = x := ext fun z => by
  rw [cases, mem_union, mem_sep (.const _), mem_sep (.const _)]
  exact ⟨fun h1 => h1.elim (fun h2 => h2.1) fun h2 => (h2.2 h).elim, fun h1 => .inl ⟨h1, h⟩⟩

theorem cases_neg {P : Prop} (h : ¬ P) (x y : V) : cases P x y = y := ext fun z => by
  rw [cases, mem_union, mem_sep (.const _), mem_sep (.const _)]
  exact ⟨fun h1 => h1.elim (fun h2 => (h h2.2).elim) fun h2 => h2.1, fun h1 => .inr ⟨h1, h⟩⟩

/-- The assignment that is given by the sequence `p` of constants, when `i_n` denotes `e(n)`. -/
noncomputable def interp (e p : V) : V :=
  lam (dom p) fun i => cases (app p i ∈ (omega : V)) (app e (app p i)) (app p i)

@[defn] protected theorem DT.interp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => interp (f c) (g c) := by unfold Larson2012.interp; prove_def

/-- The set of the sentences of the language of `A^#`. -/
noncomputable def sentences (A : V) : V := prod (Vs omega) (FinSeq (A ∪ omega))

@[defn] protected theorem DT.sentences {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => sentences (f c) := by unfold Larson2012.sentences; prove_def

/-- `L_β(A)` with the set `I ⊆ β` of indiscernibles is the model `Γ(B, α)`, for the order type `α`
of `I`:

* `L_β(A)` is a model of ZF;
* `I` is unbounded in `β` if its order type is a limit ordinal;
* `B` is the theory of the finite increasing sequences of elements of `I` in `L_β(A)`; for a finite
  set `I` this concerns only the sentences whose constants `i_n` have an index below the order type
  of `I`;
* every element of `L_β(A)` is definable from a finite set of elements of `A` and `I`;
* the indiscernibles are remarkable: if `ι ∈ I` and the order type of `I ∩ ι` is a limit ordinal,
  then every ordinal below `ι` is definable from a finite set of elements of `A` and `I ∩ ι`.

If no element of `A` is a natural number, then the set `I` is closed in `β` (`IsEM.closed`).

The paper only sketches this definition and does not mention remarkability, which is part of the
usual definition (for sharps of reals: W. Chan, arXiv:1906.04344, Definition 4.13). The usual form
is that an ordinal `t(x, y)` below the first element of `y` does not depend on `y`, for a definable
function `t` and finite increasing sequences `x < y` of indiscernibles. It is equivalent to the last
condition for a theory with models of all order types (`IsSharp.isRem`, `IsRem.isEMTheory`). If
`A^#` exists, then there is a second theory that has models with all the other properties for all
ordinals `α`, and it says that the first indiscernible is singular. The second theory is not
formalized. -/
structure IsEM (A B β I : V) : Prop where
  isOrd : IsOrd β
  isZF : IsZFs (Lv A β)
  subset : I ⊆ β
  unbounded : IsLim (ot I) → ∀ γ, γ ∈ β → ∃ ι, ι ∈ I ∧ γ ∈ ι
  theory : ∀ N e c p, N ∈ (omega : V) → IsIncr e N I → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
    (opair c p ∈ B ↔ interp e p ∈ Sat (Lv A β) c)
  definable : ∀ x, x ∈ Lv A β → ∃ N e c p, N ∈ (omega : V) ∧ IsIncr e N I ∧ c ∈ Vs (omega : V) ∧
    p ∈ FinSeq (A ∪ N) ∧ ∀ z, z ∈ Lv A β → (snoc (interp e p) z ∈ Sat (Lv A β) c ↔ z = x)
  remarkable : ∀ ι, ι ∈ I → IsLim (ot (I ∩ ι)) → ∀ x, x ∈ ι → ∃ N e c p, N ∈ (omega : V) ∧
    IsIncr e N (I ∩ ι) ∧ c ∈ Vs (omega : V) ∧ p ∈ FinSeq (A ∪ N) ∧
      ∀ z, z ∈ Lv A β → (snoc (interp e p) z ∈ Sat (Lv A β) c ↔ z = x)

theorem isEM_iff {A B β I : V} : IsEM A B β I ↔ IsOrd β ∧ IsZFs (Lv A β) ∧ I ⊆ β ∧
    (IsLim (ot I) → ∀ γ, γ ∈ β → ∃ ι, ι ∈ I ∧ γ ∈ ι) ∧
    (∀ N e c p, N ∈ (omega : V) → IsIncr e N I → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      (opair c p ∈ B ↔ interp e p ∈ Sat (Lv A β) c)) ∧
    (∀ x, x ∈ Lv A β → ∃ N e c p, N ∈ (omega : V) ∧ IsIncr e N I ∧ c ∈ Vs (omega : V) ∧
      p ∈ FinSeq (A ∪ N) ∧ ∀ z, z ∈ Lv A β → (snoc (interp e p) z ∈ Sat (Lv A β) c ↔ z = x)) ∧
    ∀ ι, ι ∈ I → IsLim (ot (I ∩ ι)) → ∀ x, x ∈ ι → ∃ N e c p, N ∈ (omega : V) ∧
      IsIncr e N (I ∩ ι) ∧ c ∈ Vs (omega : V) ∧ p ∈ FinSeq (A ∪ N) ∧
        ∀ z, z ∈ Lv A β → (snoc (interp e p) z ∈ Sat (Lv A β) c ↔ z = x) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- `A` is the set of the reals of `L(A)`. -/
def IsRealsOf (A : V) : Prop := A ⊆ Rl V ∧ ∀ r, r ∈ Rl V → InL A r → r ∈ A

@[defn] protected theorem DP.isRealsOf {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsRealsOf (f c) := by unfold Larson2012.IsRealsOf; prove_def

/-- The theory `B` is `A^#`: it is a set of sentences of the language of `A^#`, and for every
ordinal `α` there is a transitive model `Γ(B, α)`. -/
def IsSharp (A B : V) : Prop :=
  IsRealsOf A ∧ B ⊆ sentences A ∧ ∀ α, IsOrd α → ∃ β I, IsEM A B β I ∧ ot I = α

/-- `u` is an enumeration of `V_ω`. -/
def IsEnumHF (u : V) : Prop :=
  IsFunc u omega (Vs omega) ∧ ∀ c, c ∈ Vs (omega : V) → ∃ k, k ∈ (omega : V) ∧ app u k = c

@[defn] protected theorem DP.isEnumHF {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsEnumHF (f c) := by unfold Larson2012.IsEnumHF; prove_def

/-- The sentence that is coded by the real `x`. The first digit of `x` gives the formula, the first
digit of the second half of `x` the length of the sequence `p`, and the rows `w` of the rest its
entries: `w` stands for a natural number if its first digit is `0`, and for a real otherwise. -/
noncomputable def decode (u x : V) : V :=
  opair (app u (tg x)) (lam (tg (odd x)) fun i =>
    cases (tg (row i (odd (odd x))) = ∅) (tg (odd (row i (odd (odd x)))))
      (odd (row i (odd (odd x)))))

@[defn] protected theorem DT.decode {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => decode (f c) (g c) := by unfold Larson2012.decode; prove_def

/-- The set of the reals that code an element of `B`. -/
noncomputable def codeSet (u B : V) : V := sep (Rl V) fun x => decode u x ∈ B

@[defn] protected theorem DT.codeSet {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => codeSet (f c) (g c) := by unfold Larson2012.codeSet; prove_def

end Larson2012
