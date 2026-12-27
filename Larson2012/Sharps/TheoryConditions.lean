module

public import Larson2012.Sharps.TermRelations
public import Larson2012.Basic.SetTheory.ElementaryModels

/-!
# The conditions on `A^#` that are given by a `Δ₀` formula (Section 7)

`IsThy S B` is the list of the conditions on the theory `B`, for the set `S = FinSeq (A ∪ ω)` of
finite sequences of constants. They are conditions on the relations between terms of
`Larson2012.Sharps.TermRelations`:

* `congr` to `atom_eq`: the relation `Tr` is a truth definition;
* `symm` to `empty`: the relations `Eqv` and `Mem` are an equality and an extensional relation;
* `const`, `defn`: the sentences in `B` are those that hold of the constants, and a term is the
  element that its formula defines;
* `ax`, `separation`, `collection`: the axioms of ZF, with foundation, and `V = L(ℝ)`;
* `isReal`, `real`: the reals are the constants for elements of `A`, with the same digits;
* `ord` to `rem`: the constants `i_n` are remarkable indiscernibles.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Formulas of set theory -/

/-- There is an inductive set. -/
def infF : L.BoundedFormula Empty 0 :=
  ∃' ((∃' ((Term.var (.inr 1) ∈' Term.var (.inr 0)) ⊓
      ∀' ∼(Term.var (.inr 2) ∈' Term.var (.inr 1)))) ⊓
    ∀' ((Term.var (.inr 1) ∈' Term.var (.inr 0)) ⟹
      ∃' ((Term.var (.inr 2) ∈' Term.var (.inr 0)) ⊓ ∀' ((Term.var (.inr 3) ∈' Term.var (.inr 2)) ⇔
        ((Term.var (.inr 3) ∈' Term.var (.inr 1)) ⊔ (Term.var (.inr 3) =' Term.var (.inr 1)))))))

theorem up_inLReals : UP.{u} fun A (_ : Fin 0 → A) => ∀ x : A, InL (Rl A) x := by prove_up

theorem up_isReal : UP.{u} fun A (c : Fin 1 → A) => c 0 ∈ Rl A := by prove_up

theorem up_isOrdinal : UP.{u} fun A (c : Fin 1 → A) => IsOrd (c 0) := by prove_up

/-- The formula `V = L(ℝ)`. -/
noncomputable def inLF : L.BoundedFormula Empty 0 := (up_inLReals.{u}).choose

/-- The formula "`x` is a real". -/
noncomputable def realF : L.BoundedFormula Empty 1 := (up_isReal.{u}).choose

/-- The formula "`x` is an ordinal". -/
noncomputable def ordF : L.BoundedFormula Empty 1 := (up_isOrdinal.{u}).choose

theorem d0_isPair : D0.{u} fun _ c => (c : Fin 3 → _) 0 = opair (c 1) (c 2) :=
  .isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩

/-- The formula "`x` is the pair `(y, z)`". -/
noncomputable def opairF : L.BoundedFormula Empty 3 := (d0_isPair.{u}).choose

/-- The axioms of ZF that are single sentences: pairing, union, power set, infinity and foundation;
and `V = L(ℝ)`. -/
noncomputable def axF : L.BoundedFormula Empty 0 :=
  (∀' ∀' SetModel.pairF) ⊓ ((∀' unionF) ⊓ ((∀' powerF) ⊓ (infF ⊓ (axFound ⊓ inLF.{u}))))

/-! ### The conditions -/

/-- The conditions on the theory `B` that are given by a `Δ₀` formula with the parameters `V_ω`, `S`
and `B`, where `S = FinSeq (A ∪ ω)`. -/
@[mk_iff]
structure IsThy (S B : V) : Prop where
  congr : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S →
    ∀ C', C' ∈ Vs (omega : V) → ∀ F', F' ∈ Vs (omega : V) → ∀ q', q' ∈ S →
    dom C' = dom C → (∃ K, K ∈ Vs (omega : V) ∧ dom q' = K ∧ IsTup C' F' K) →
    (∀ i, i ∈ dom C → app C' i = app C i ∧ dom (app F' i) = dom (app F i) ∧
      ∀ j, j ∈ dom (app F i) → app q' (app (app F' i) j) = app q (app (app F i) j)) →
    ∀ d, d ∈ Vs (omega : V) → Tr B d C F q → Tr B d C' F' q'
  good : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S →
    (Tr B cTop C F q ↔ (∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ IsTup C F K) ∧
      ∀ i, i ∈ dom C → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → IsTm C F q i c s → Gd S B c s)
  top : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S →
    ∀ d, d ∈ Vs (omega : V) → Tr B d C F q → Tr B cTop C F q
  imp : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ a, a ∈ Vs (omega : V) → ∀ b, b ∈ Vs (omega : V) →
      (Tr B (cImp a b) C F q ↔ (Tr B a C F q → Tr B b C F q))
  all : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ a, a ∈ Vs (omega : V) → (Tr B (cAll a) C F q ↔
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Gd S B c s → TrE S B a C F q c s)
  shape : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S →
    ∀ d, d ∈ Vs (omega : V) → Tr B d C F q → IsShape d
  atom_mem : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ i, i ∈ Vs (omega : V) → ∀ j, j ∈ Vs (omega : V) → (Tr B (cMem i j) C F q ↔
      ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ S ∧ ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ S ∧
        Sel C F q i c s ∧ Sel C F q j c' s' ∧ Mem S B c s c' s')
  atom_eq : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ i, i ∈ Vs (omega : V) → ∀ j, j ∈ Vs (omega : V) → (Tr B (cEq i j) C F q ↔
      ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ S ∧ ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ S ∧
        Sel C F q i c s ∧ Sel C F q j c' s' ∧ Eqv S B c s c' s')
  symm : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ∀ c', c' ∈ Vs (omega : V) → ∀ s', s' ∈ S →
    Eqv S B c s c' s' → Eqv S B c' s' c s
  mem_eqv : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ∀ c', c' ∈ Vs (omega : V) → ∀ s', s' ∈ S →
    Eqv S B c s c' s' → ∀ b, b ∈ Vs (omega : V) → ∀ r, r ∈ S → Mem S B b r c s → Mem S B b r c' s'
  eqv_mem : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ∀ c', c' ∈ Vs (omega : V) → ∀ s', s' ∈ S →
    Eqv S B c s c' s' → ∀ b, b ∈ Vs (omega : V) → ∀ r, r ∈ S → Mem S B c s b r → Mem S B c' s' b r
  ext : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ∀ c', c' ∈ Vs (omega : V) → ∀ s', s' ∈ S →
    Gd S B c s → Gd S B c' s' → (∀ b, b ∈ Vs (omega : V) → ∀ r, r ∈ S → Gd S B b r →
      (Mem S B b r c s ↔ Mem S B b r c' s')) → Eqv S B c s c' s'
  empty : ∀ e, e ∈ S → dom e = ∅ → Gd S B cEmp e ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ¬ Mem S B c s cEmp e
  const : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → dom q = dom C →
    (∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ IsTup C F K) →
    (∀ i, i ∈ dom C → app C i = cVar ∧ app F i = snoc ∅ i) →
      ∀ d, d ∈ Vs (omega : V) → (opair d q ∈ B ↔ Tr B d C F q)
  defn : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → ∀ c', c' ∈ Vs (omega : V) → ∀ s', s' ∈ S →
    Gd S B c s → Gd S B c' s' → ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S →
    ∀ k, k ∈ Vs (omega : V) → dom s = k → dom C = succ k →
    (∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ IsTup C F K) →
    (∀ i, i ∈ k → app C i = cVar ∧ dom (app F i) = num 1 ∧ app q (app (app F i) ∅) = app s i) →
    IsTm C F q k c' s' → (Tr B c C F q ↔ Eqv S B c' s' c s)
  ax : ∀ e, e ∈ S → dom e = ∅ → opair (code axF.{u}) e ∈ B
  separation : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ d, d ∈ Vs (omega : V) → ∀ a, a ∈ Vs (omega : V) → ∀ r, r ∈ S → Gd S B a r →
      ∃ b, b ∈ Vs (omega : V) ∧ ∃ t, t ∈ S ∧ Gd S B b t ∧
        ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Gd S B c s →
          (Mem S B c s b t ↔ Mem S B c s a r ∧ TrE S B d C F q c s)
  collection : ∀ C, C ∈ Vs (omega : V) → ∀ F, F ∈ Vs (omega : V) → ∀ q, q ∈ S → Tr B cTop C F q →
    ∀ d, d ∈ Vs (omega : V) → ∀ a, a ∈ Vs (omega : V) → ∀ r, r ∈ S → Gd S B a r →
      (∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Mem S B c s a r →
        ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ S ∧ ∃ e, e ∈ Vs (omega : V) ∧ ∃ t, t ∈ S ∧
          Tr₃ S B (code opairF.{u}) e t c s c' s' ∧ TrE S B d C F q e t) →
      ∃ b, b ∈ Vs (omega : V) ∧ ∃ v, v ∈ S ∧ Gd S B b v ∧
        ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Mem S B c s a r →
          ∃ c', c' ∈ Vs (omega : V) ∧ ∃ s', s' ∈ S ∧ Mem S B c' s' b v ∧
            ∃ e, e ∈ Vs (omega : V) ∧ ∃ t, t ∈ S ∧
              Tr₃ S B (code opairF.{u}) e t c s c' s' ∧ TrE S B d C F q e t
  isReal : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Tr₁ S B (code realF.{u}) c s →
    ∃ r, r ∈ S ∧ dom r = num 1 ∧ app r ∅ ∉ Vs (omega : V) ∧ Eqv S B c s cVar r
  real : ∀ r, r ∈ S → dom r = num 1 → app r ∅ ∉ Vs (omega : V) →
    Tr₁ S B (code realF.{u}) cVar r ∧ ∀ w, w ∈ Vs (omega : V) → ∃ c, c ∈ Vs (omega : V) ∧
      HFTerm S B w c ∧ ∀ e, e ∈ S → dom e = ∅ → (w ∈ app r ∅ ↔ Mem S B c e cVar r)
  ord : ∀ r, r ∈ S → dom r = num 1 → app r ∅ ∈ Vs (omega : V) → Tr₁ S B (code ordF.{u}) cVar r
  incr : ∀ r, r ∈ S → ∀ r', r' ∈ S → dom r = num 1 → dom r' = num 1 → app r' ∅ ∈ Vs (omega : V) →
    (app r ∅ ∈ Vs (omega : V) ∧ app r ∅ ∈ app r' ∅) → Mem S B cVar r cVar r'
  unbounded : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Tr₁ S B (code ordF.{u}) c s →
    ∃ r, r ∈ S ∧ dom r = num 1 ∧ app r ∅ ∈ Vs (omega : V) ∧ Mem S B c s cVar r
  indisc : ∀ q, q ∈ S → ∀ q', q' ∈ S → Sim q q' → ∀ d, d ∈ Vs (omega : V) →
    opair d q ∈ B → opair d q' ∈ B
  rem : ∀ s, s ∈ S → ∀ s', s' ∈ S → Sim s s' → ∀ r, r ∈ S → ∀ r', r' ∈ S →
    dom r = num 1 → dom r' = num 1 → app r ∅ ∈ Vs (omega : V) → app r' ∅ ∈ Vs (omega : V) →
    (∀ k, k ∈ Vs (omega : V) → dom s = k → ∀ i, i ∈ k → app s i ∈ Vs (omega : V) →
      ((app s i ∈ Vs (omega : V) ∧ app s i ∈ app r ∅) ↔
        (app s' i ∈ Vs (omega : V) ∧ app s' i ∈ app r' ∅)) ∧
      ((app r ∅ ∈ Vs (omega : V) ∧ app r ∅ ∈ app s i) ↔
        (app r' ∅ ∈ Vs (omega : V) ∧ app r' ∅ ∈ app s' i)) ∧
      ((app s i ∈ Vs (omega : V) ∧ app s i ∈ app r ∅) → app s i = app s' i)) →
    ∀ c, c ∈ Vs (omega : V) → Gd S B c s → Gd S B c s' → Mem S B c s cVar r → Eqv S B c s c s'

end Larson2012
