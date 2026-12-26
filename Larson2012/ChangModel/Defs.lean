module

public import Larson2012.External.Solovay.MeasureTrees
public import Larson2012.Factoring.Factoring
public import SetModel.Determinacy.DependentChoice

/-!
# The Chang model and the regularity properties of sets of reals (Section 6)

* `InChang x`: `x` belongs to the Chang model `L(Ord^ω)`; the model is `Chang V`.
* `HasPSP A`: the set of reals `A` has the perfect set property.
* `openR V`: the topology of the space of the reals, so that `HasBP (Rl V) (openR V) A` says that
  `A` has the property of Baire.
* `LebMeas A`: the subset `A` of the Cantor space `2^ω` is Lebesgue measurable, that is, measurable
  for the completion of the product measure. A set is measurable if and only if it is approximated
  in outer measure by clopen sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `x` belongs to the class `L(Ord^ω)`: the union of the classes `L(β^ω)` for the ordinals `β`. -/
def InChang (x : V) : Prop := ∃ β, IsOrd β ∧ InL (funcs omega β) x

@[defn] protected theorem DP.inChang {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => InChang (f c) := by unfold Larson2012.InChang; prove_def

variable (V) in
/-- The **Chang model** `L(Ord^ω)`, as a structure. -/
abbrev Chang : L.Substructure V := classSub (InChang (V := V))

/-- `T` is a perfect tree on `ω`: a nonempty set of finite sequences, closed under restriction, in
which every element has two incompatible extensions. -/
def IsPerfTree (T : V) : Prop :=
  T ⊆ FinSeq omega ∧ (∃ s, s ∈ T) ∧ (∀ s m, s ∈ T → m ∈ (omega : V) → rst s m ∈ T) ∧
    ∀ s, s ∈ T → ∃ t t', t ∈ T ∧ t' ∈ T ∧ s ⊆ t ∧ s ⊆ t' ∧
      ∃ m, m ∈ dom t ∧ m ∈ dom t' ∧ app t m ≠ app t' m

@[defn] protected theorem DP.isPerfTree {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsPerfTree (f c) := by unfold Larson2012.IsPerfTree; prove_def

/-- The set of the infinite branches of the tree `T` on `ω`. -/
noncomputable def branches (T : V) : V :=
  sep (Rl V) fun x => ∀ m, m ∈ (omega : V) → rst x m ∈ T

@[defn] protected theorem DT.branches {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => branches (f c) := by unfold Larson2012.branches; prove_def

/-- The **perfect set property**: `A` is countable, or it contains all branches of a perfect
tree. -/
def HasPSP (A : V) : Prop := A ≼ᶜ omega ∨ ∃ T, IsPerfTree T ∧ branches T ⊆ A

@[defn] protected theorem DP.hasPSP {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => HasPSP (f c) := by unfold Larson2012.HasPSP; prove_def

variable (V) in
/-- The set of the open sets of reals. -/
noncomputable def openR : V := sep (power (Rl V)) IsOpenR

@[defn] protected theorem DT.openR : DT fun _ : Fin n → V => openR V := .const _

variable (V) in
/-- The Cantor space `2^ω`. -/
noncomputable def cantor : V := funcs omega (succ (succ ∅))

@[defn] protected theorem DT.cantor : DT fun _ : Fin n → V => cantor V := .const _

/-- The clopen subset of `2^ω` given by a set `s` of finite sequences of length `m`: the `x` with
`x ↾ m ∈ s`. -/
noncomputable def clopen (m s : V) : V := sep (cantor V) fun x => rst x m ∈ s

@[defn] protected theorem DT.clopen {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => clopen (f c) (g c) := by unfold Larson2012.clopen; prove_def

/-- `B` is covered by clopen sets `U_i`, `i < ω`, with `μ(U_i) ≤ 2^{-(i+1)} · 2^{-k}`. The clopen
set given by `s ⊆ 2^m` has the measure `|s| / 2^m`, so that the inequality says that `|s| · 2^{i+1}
· 2^k ≤ 2^m`. Such sets have outer measure at most `2^{-k}`, and all sets of outer measure less than
`2^{-(k+1)}` are of this form. -/
def OutLe (k B : V) : Prop :=
  ∃ M S, IsFunc M omega omega ∧ IsFn S omega ∧
    (∀ i, i ∈ (omega : V) → app S i ⊆ funcs (app M i) (succ (succ ∅)) ∧
      prod (app S i) (prod (funcs (succ i) (succ (succ ∅))) (funcs k (succ (succ ∅)))) ≼ᶜ
        funcs (app M i) (succ (succ ∅))) ∧
    ∀ x, x ∈ B → ∃ i, i ∈ (omega : V) ∧ x ∈ clopen (app M i) (app S i)

@[defn] protected theorem DP.outLe {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => OutLe (f c) (g c) := by unfold Larson2012.OutLe; prove_def

/-- The set `A ⊆ 2^ω` is **Lebesgue measurable**: for each `k < ω` there is a clopen set `U` such
that the symmetric difference of `A` and `U` has outer measure at most `2^{-k}`. -/
def LebMeas (A : V) : Prop :=
  ∀ k, k ∈ (omega : V) → ∃ m s, m ∈ (omega : V) ∧ s ⊆ funcs m (succ (succ ∅)) ∧
    OutLe k ((A \ clopen m s) ∪ (clopen m s \ A))

@[defn] protected theorem DP.lebMeas {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => LebMeas (f c) := by unfold Larson2012.LebMeas; prove_def

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The measure of `2^ω` is not at most `1/2`: the outer measure given by `OutLe` is not trivial. -/
theorem not_outLe_cantor : ¬ OutLe (succ ∅) (cantor V) := by
  rintro ⟨M, S, hM, -, hS, h⟩
  obtain ⟨x, hx, h1⟩ := exists_avoid hM hS
  obtain ⟨i, hi, h2⟩ := h x (mem_funcs.2 hx)
  exact h1 i hi ((mem_sep).1 h2).2

/-- `R` is the set of the **symmetric reals** of the generic filter `H ⊆ Col(ω, <l)`: the reals that
belong to `V[H ∩ Col(ω, <γ)]` for some `γ < l`. Such a real `x` has a nice name `t`: it is the set
of the `v` with `(v, q) ∈ t` for some `q ∈ H ∩ Col(ω, <γ)`. -/
def IsSymReals {l : V} (H : Generic (levyCol l)) (R : H.Ext) : Prop :=
  ∀ x, x ∈ R ↔ x ∈ Rl H.Ext ∧ ∃ γ t : V, γ ∈ l ∧
    ∀ u, u ∈ x ↔ ∃ v q, opair v q ∈ t ∧ q ∈ H ∧ q ∈ colP γ ∧ u = H.chkEmb v

/-- The forcing notion `ℙ` is atomless: below each condition there are two incompatible ones. -/
def Atomless (ℙ : ForcingNotion V) : Prop :=
  ∀ p, p ∈ ℙ.P → ∃ q r, Le ℙ.P ℙ.R q p ∧ Le ℙ.P ℙ.R r p ∧ ¬ Comp ℙ q r

end Larson2012
