module

public import Larson2012.Basic.SetTheory.BoundedSequences
public import Larson2012.Basic.SetTheory.CodeDerivations
public import Larson2012.Sharps.RemarkableIndiscernibles

/-!
# Relations between terms that are given by a theory (Section 7)

Let `B` be a set of pairs `(d, q)`, where `d ∈ V_ω` is a code and `q` belongs to the set
`S = FinSeq (A ∪ ω)`. A term is a pair `(c, s)` with `c ∈ V_ω` and `s ∈ S`: it stands for the
element that the formula with the code `c` defines from the entries of `s`. Finitely many terms are
given by hereditarily finite functions `C`, `F` and one sequence `q ∈ S`: the term with the number
`i` is `(C(i), q ∘ F(i))` (`IsTm`).

* `Tr B d C F q`: the set `B` says that these terms define elements and that the formula with the
  code `d` holds of them.
* `Tr₁`, `Tr₂`, `Tr₃`: the same for one, two and three given terms.
* `Gd S B c s`: the term defines an element. `Eqv` and `Mem`: two terms define the same element; the
  element of the first term belongs to that of the second one.
* `TrE`: truth for the represented terms and one more term. `Sel`: a term is the value of a
  variable.
* `HFTerm`: a term for a hereditarily finite set, with terms for the elements of this set.
* `Sim`: two sequences of constants have the same reals, and their natural numbers are in the same
  order.

All quantifiers are bounded by `V_ω`, `S` and `B`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Truth for terms -/

/-- The theory `B` says that the formula with the code `d` holds of the elements that are defined by
the terms `(C(i), q ∘ F(i))`. -/
def Tr (B d C F q : V) : Prop := ∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ IsTup C F K ∧
  ∃ y, y ∈ Vs (omega : V) ∧ Snt K d C F y ∧ opair y q ∈ B

@[defn] protected theorem DP.tr {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => Tr (f c) (g c) (h c) (k c) (l c) := by
  unfold Tr; prove_def

/-- The term with the number `i` is `(c, s)`. -/
def IsTm (C F q i c s : V) : Prop := app C i = c ∧ dom s = dom (app F i) ∧
  ∀ j, j ∈ dom (app F i) → app q (app (app F i) j) = app s j

@[defn] protected theorem DP.isTm {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DP fun c => IsTm (f c) (g c) (h c) (k c) (l c) (m c) := by unfold IsTm; prove_def

/-- The formula with the code `e` holds of the term `(c, s)`. -/
def Tr₁ (S B e c s : V) : Prop := ∃ C, C ∈ Vs (omega : V) ∧ ∃ F, F ∈ Vs (omega : V) ∧ ∃ q, q ∈ S ∧
  dom C = num 1 ∧ IsTm C F q ∅ c s ∧ Tr B e C F q

@[defn] protected theorem DP.tr₁ {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => Tr₁ (f c) (g c) (h c) (k c) (l c) := by
  unfold Tr₁; prove_def

/-- The formula with the code `e` holds of the terms `(c, s)` and `(c', s')`. -/
def Tr₂ (S B e c s c' s' : V) : Prop :=
  ∃ C, C ∈ Vs (omega : V) ∧ ∃ F, F ∈ Vs (omega : V) ∧ ∃ q, q ∈ S ∧
    dom C = num 2 ∧ IsTm C F q ∅ c s ∧ IsTm C F q (num 1) c' s' ∧ Tr B e C F q

@[defn] protected theorem DP.tr₂ {f g h k l k' l' : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hk' : DT k') (hl' : DT l') :
    DP fun c => Tr₂ (f c) (g c) (h c) (k c) (l c) (k' c) (l' c) := by unfold Tr₂; prove_def

/-- The formula with the code `e` holds of the terms `(c, s)`, `(c', s')` and `(c'', s'')`. -/
def Tr₃ (S B e c s c' s' c'' s'' : V) : Prop :=
  ∃ C, C ∈ Vs (omega : V) ∧ ∃ F, F ∈ Vs (omega : V) ∧ ∃ q, q ∈ S ∧
    dom C = num 3 ∧ IsTm C F q ∅ c s ∧ IsTm C F q (num 1) c' s' ∧ IsTm C F q (num 2) c'' s'' ∧
      Tr B e C F q

/-- The code of the formula `v₀ = v₀`. -/
noncomputable def cTop : V := cEq ∅ ∅

@[defn] protected theorem DT.cTop : DT fun _ : Fin n → V => cTop := by unfold cTop; prove_def

/-- The term `(c, s)` defines an element. -/
def Gd (S B c s : V) : Prop := Tr₁ S B cTop c s

/-- The terms `(c, s)` and `(c', s')` define the same element. -/
def Eqv (S B c s c' s' : V) : Prop := Tr₂ S B (cEq ∅ (num 1)) c s c' s'

/-- The term `(c, s)` defines an element of the element that `(c', s')` defines. -/
def Mem (S B c s c' s' : V) : Prop := Tr₂ S B (cMem ∅ (num 1)) c s c' s'

@[defn] protected theorem DP.gd {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => Gd (f c) (g c) (h c) (k c) := by unfold Gd; prove_def

@[defn] protected theorem DP.eqv {f g h k h' k' : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hh' : DT h') (hk' : DT k') :
    DP fun c => Eqv (f c) (g c) (h c) (k c) (h' c) (k' c) := by unfold Eqv; prove_def

@[defn] protected theorem DP.memT {f g h k h' k' : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hh' : DT h') (hk' : DT k') :
    DP fun c => Mem (f c) (g c) (h c) (k c) (h' c) (k' c) := by unfold Mem; prove_def

/-- The terms that are given by `C'`, `F'`, `q'` are the terms that are given by `C`, `F`, `q`,
followed by the term `(c, s)`. -/
def Ext (C F q c s C' F' q' : V) : Prop := dom C' = succ (dom C) ∧
  (∀ i, i ∈ dom C → app C' i = app C i ∧ dom (app F' i) = dom (app F i) ∧
    ∀ j, j ∈ dom (app F i) → app q' (app (app F' i) j) = app q (app (app F i) j)) ∧
  IsTm C' F' q' (dom C) c s

/-- The formula with the code `d` holds of the terms that are given by `C`, `F`, `q` and the term
`(c, s)`. -/
def TrE (S B d C F q c s : V) : Prop :=
  ∃ C', C' ∈ Vs (omega : V) ∧ ∃ F', F' ∈ Vs (omega : V) ∧ ∃ q', q' ∈ S ∧
    Ext C F q c s C' F' q' ∧ Tr B d C' F' q'

/-- The code of the formula that defines an element from itself. -/
noncomputable def cVar : V := cEq ∅ (num 1)

/-- The code of the formula that defines the empty set. -/
noncomputable def cEmp : V := cAll (cNot (cMem (num 1) ∅))

theorem cTop_mem : (cTop : V) ∈ Vs (omega : V) :=
  cEq_mem (omega_subset_Vs_omega _ empty_mem_omega) (omega_subset_Vs_omega _ empty_mem_omega)

theorem cVar_mem : (cVar : V) ∈ Vs (omega : V) := cEq_mem
  (omega_subset_Vs_omega _ empty_mem_omega) (omega_subset_Vs_omega _ (num_mem_omega 1))

theorem cEmp_mem : (cEmp : V) ∈ Vs (omega : V) := cAll_mem (cNot_mem (cMem_mem
  (omega_subset_Vs_omega _ (num_mem_omega 1)) (omega_subset_Vs_omega _ empty_mem_omega)))

/-- The term `(c, s)` is the value of the variable with the number `i`. If there is no such
variable, then it is the term for the empty set. -/
def Sel (C F q i c s : V) : Prop :=
  (i ∈ dom C ∧ IsTm C F q i c s) ∨ (i ∉ dom C ∧ c = cEmp ∧ dom s = ∅)

/-- The hereditarily finite function `Z` gives for each element `x` of its domain, which is a
transitive set, a term that defines `x`, and `Z(w) = c`. -/
def HFTerm (S B w c : V) : Prop := ∃ Z, Z ∈ Vs (omega : V) ∧
  (∃ X, X ∈ Vs (omega : V) ∧ IsFunc Z (dom Z) X) ∧ w ∈ dom Z ∧ app Z w = c ∧
  ∀ x, x ∈ dom Z → (∀ y, y ∈ x → y ∈ dom Z) ∧ ∀ e, e ∈ S → dom e = ∅ →
    Gd S B (app Z x) e ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ S → Gd S B c s →
      (Mem S B c s (app Z x) e ↔ ∃ y, y ∈ x ∧ Eqv S B c s (app Z y) e)

/-- The sequences `q` and `q'` have the same reals at the same places, and their ordinals are in the
same order. -/
def Sim (q q' : V) : Prop := ∃ K, K ∈ Vs (omega : V) ∧ dom q = K ∧ dom q' = K ∧
  (∀ i, i ∈ K → (app q i ∈ Vs (omega : V) ↔ app q' i ∈ Vs (omega : V)) ∧
    (app q i ∉ Vs (omega : V) → app q i = app q' i)) ∧
  ∀ i, i ∈ K → ∀ j, j ∈ K → app q i ∈ Vs (omega : V) → app q j ∈ Vs (omega : V) →
    ((app q i ∈ Vs (omega : V) ∧ app q i ∈ app q j) ↔
      (app q' i ∈ Vs (omega : V) ∧ app q' i ∈ app q' j))

end Larson2012
