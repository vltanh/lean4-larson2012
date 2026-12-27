module

public import Larson2012.Basic.StationaryTower.Defs
public import Larson2012.Basic.SetTheory.Levels
public import Larson2012.Basic.SetTheory.SkolemClosure
public import Larson2012.StationaryTower.StationarySets
public import Larson2012.Defs
public import SetModel.OrdinalDefinability.Defs

/-!
# Complete Jónssonness is computed in `V_{κ+1}`

One first-order formula says in every `V_θ` with `θ > κ` that the ordinal `κ` is completely Jónsson
(`exists_jonssonFormula`). This is the last statement of Remark 2.2.

* `IsRel P`: one formula with quantifiers restricted to `M` defines the relation `P` for every
  structure and every set `M`. The tactic `prove_rel` proves this for relations that are written
  with membership, equality, connectives and quantifiers over `M`.
* `isStatIn_of_pairing`, `exists_mem_of_isStatIn`: in the definition of the stationary subsets of
  `P(V_κ)` the functions on finite sequences are replaced by a function of one variable, together
  with pairing.
* `RJonsson M κ`: the relational form of "`κ` is completely Jónsson". The set `V_κ` is given by the
  set of the pairs `(β, x)` with `β < κ` and `x ∈ V_β`, and subsets of `κ` of size `κ` are the
  unbounded subsets. All sets that occur are subsets of `V_κ`.
* `rJonsson_iff`: for `M = V_θ` with `θ > κ` this means that `κ` is completely Jónsson.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Formulas whose quantifiers are restricted to a set -/

/-- One formula `φ`, the same for all structures, defines the relation `P` in each set `M`: the
relation `P M c` holds if and only if `φ` is true of `c` when its quantifiers are restricted
to `M`. -/
def IsRel {n : ℕ} (P : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, ∀ (V : Type u) [L.Structure V] (M : V) (c : Fin n → V),
    RIn M φ c ↔ P V M c

namespace IsRel

variable {n : ℕ} {P Q : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → Prop}

theorem imp : IsRel P → IsRel Q → IsRel fun V _ M c => P V M c → Q V M c :=
  fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨φ.imp ψ, fun V _ M c => imp_congr (hφ V M c) (hψ V M c)⟩

theorem false : IsRel.{u} fun (V : Type u) [L.Structure V] (_ : V) (_ : Fin n → V) => False :=
  ⟨.falsum, fun _ _ _ _ => Iff.rfl⟩

theorem congr (h : IsRel P) (h' : ∀ (V : Type u) [L.Structure V] (M : V) (c : Fin n → V),
    P V M c ↔ Q V M c) : IsRel Q :=
  let ⟨φ, hφ⟩ := h; ⟨φ, fun V _ M c => (hφ V M c).trans (h' V M c)⟩

theorem not (h : IsRel P) : IsRel fun V _ M c => ¬ P V M c := h.imp false

theorem and (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => P V M c ∧ Q V M c :=
  (hP.imp hQ.not).not.congr fun V _ M c => by tauto

theorem or (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => P V M c ∨ Q V M c :=
  (hP.not.imp hQ).congr fun V _ M c => by tauto

theorem iff (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => (P V M c ↔ Q V M c) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun V _ M c => by tauto

theorem all {R : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → V → Prop}
    (h : IsRel fun V _ M (d : Fin (n + 1) → V) => R V M (Fin.init d) (d (Fin.last n))) :
    IsRel fun V _ M c => ∀ x, x ∈ M → R V M c x :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.all, fun V _ M c => forall_congr' fun x => imp_congr_right fun _ => (hφ V M _).trans (by simp)⟩

theorem ex {R : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → V → Prop}
    (h : IsRel fun V _ M (d : Fin (n + 1) → V) => R V M (Fin.init d) (d (Fin.last n))) :
    IsRel fun V _ M c => ∃ x, x ∈ M ∧ R V M c x :=
  (all (R := fun V _ M c x => ¬ R V M c x) h.not).not.congr fun V _ M c => by push Not; rfl

theorem mem (i j : Fin n) : IsRel fun V _ _ (c : Fin n → V) => c i ∈ c j :=
  ⟨memF (.var (.inr i)) (.var (.inr j)), fun _ _ _ _ => Iff.rfl⟩

theorem eq (i j : Fin n) : IsRel fun V _ _ (c : Fin n → V) => c i = c j :=
  ⟨.equal (.var (.inr i)) (.var (.inr j)), fun _ _ _ _ => Iff.rfl⟩

end IsRel

/-- Proves that a relation is defined by one formula with quantifiers restricted to a set. -/
macro "prove_rel" : tactic => `(tactic| repeat' first
  | exact IsRel.mem _ _ | exact IsRel.eq _ _ | exact IsRel.false
  | refine IsRel.all ?_ | refine IsRel.ex ?_ | refine IsRel.and ?_ ?_ | refine IsRel.or ?_ ?_
  | refine IsRel.iff ?_ ?_ | refine IsRel.imp ?_ ?_ | refine IsRel.not ?_)

/-! ### Closure under pairing and one function -/

section Pairing

variable {V : Type u} [L.Structure V] [IsZFC V] {F κ : V}

/-- For a set `F` that is stationary in `P(V_κ)` and a total relation `u` on `V_κ`, some nonempty
element of `F` is closed under `u` and under pairing. -/
theorem exists_mem_of_isStatIn (hκ : IsLim κ) (h : IsStatIn (power (Vs κ)) (Vs κ) F) {u : V}
    (hu : ∀ x, x ∈ Vs κ → ∃ y, y ∈ Vs κ ∧ opair x y ∈ u) :
    ∃ X, X ∈ F ∧ (∃ z, z ∈ X) ∧ (∀ x, x ∈ X → ∃ y, y ∈ X ∧ opair x y ∈ u) ∧
      ∀ x y, x ∈ X → y ∈ X → opair x y ∈ X := by
  obtain ⟨h0, h1, h2⟩ := isStatIn_iff.1 h
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun x y => y ∈ Vs κ ∧ opair x y ∈ u) (Vs κ) hu
  obtain ⟨f₁, hf₁, h3⟩ := exists_closedSeq_op h0 (H := fun x _ => app g x)
    fun x _ hx _ => (hg x hx).1
  obtain ⟨f₂, hf₂, h4⟩ := exists_closedSeq_op h0 (H := opair) fun x y hx hy => opair_mem_Vs hκ hx hy
  obtain ⟨f, hf, h5⟩ := exists_closedSeq_and hf₁ hf₂
  obtain ⟨X, hX, hXκ, hcl⟩ := h2 f hf
  have hXκ := mem_power.1 hXκ
  obtain ⟨h6, h7⟩ := h5 X hXκ hcl
  exact ⟨X, hX, ⟨_, app_empty_mem hcl⟩, fun x hx => ⟨_, h3 X hXκ h6 x x hx hx, (hg x (hXκ x hx)).2⟩,
    h4 X hXκ h7⟩

/-- A family `F ⊆ P(V_κ)` is stationary if for each `u : V_κ → V_κ` some nonempty element of `F` is
closed under `u` and under pairing. The function `u` codes a given function on the finite sequences
and the extension of finite sequences by one element, with the tags `0` and `1`. -/
theorem isStatIn_of_pairing (hκ : IsLim κ) (hF : F ⊆ power (Vs κ))
    (h : ∀ u, IsFunc u (Vs κ) (Vs κ) → ∃ X, X ∈ F ∧ (∃ z, z ∈ X) ∧
      (∀ x, x ∈ X → app u x ∈ X) ∧ ∀ x y, x ∈ X → y ∈ X → opair x y ∈ X) :
    IsStatIn (power (Vs κ)) (Vs κ) F := by
  classical
  have h0 := ord_mem_Vs hκ (empty_mem_lim hκ)
  have h1 := ord_mem_Vs hκ (hκ.2.2 _ (empty_mem_lim hκ))
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨_, h0⟩, hF, fun f hf => ?_⟩
  let U : V → V := fun z => if z = ∅ then succ ∅ else if pfst z = ∅ then
    if psnd z ∈ FinSeq (Vs κ) then app f (psnd z) else ∅ else if pfst z = succ ∅ then
      if pfst (psnd z) ∈ FinSeq (Vs κ) ∧ psnd (psnd z) ∈ Vs κ then
        snoc (pfst (psnd z)) (psnd (psnd z)) else ∅ else ∅
  have hU : DT fun c : Fin 1 → V => U (c 0) := by prove_def
  obtain ⟨X, hX, ⟨x, hx⟩, h2, h3⟩ := h (lam (Vs κ) U) ((isFn_lam _ hU).isFunc fun z _ => by
    rw [app_lam ‹_› hU]
    simp only [U]
    split_ifs with h2 h3 h4 h5 h6
    exacts [h1, hf.app_mem h4, h0, FinSeq_subset_Vs hκ _ (snoc_mem_FinSeq h6.1 h6.2), h0, h0])
  have hXκ := mem_power.1 (hF X hX)
  have h2' : ∀ z, z ∈ X → U z ∈ X := fun z hz => by
    have h4 := h2 z hz
    rwa [app_lam (hXκ z hz) hU] at h4
  have hne : ∀ x y : V, opair x y ≠ ∅ := fun x y => nonempty_iff.2 ⟨upair x x, by simp [opair]⟩
  have hne' : ∀ x y : V, opair x y ≠ succ ∅ := fun x y h4 => by
    have h5 : upair x x ∈ opair x y := by simp [opair]
    rw [h4, mem_succ] at h5
    have h6 : upair x x = ∅ := h5.elim (fun h6 => (notMem_empty _ h6).elim) id
    exact notMem_empty x (h6 ▸ by simp)
  have h4 : ∅ ∈ X := by
    have h5 := h2' _ (h3 _ _ (h3 x x hx hx) hx)
    simpa only [U, pfst_opair, psnd_opair, ite_eq_right (hne _ _), ite_eq_right (hne' _ _)] using h5
  have h5 : succ ∅ ∈ X := by simpa only [U, ite_eq_left] using h2' _ h4
  have h6 : FinSeq X ⊆ X := fun s hs => by
    refine (FinSeq_induction (M := X) (Q := fun s => s ∈ FinSeq X ∧ s ∈ X)
      ⟨empty_mem_FinSeq X, h4⟩ (fun s x hx ⟨h6, h7⟩ => ⟨snoc_mem_FinSeq h6 hx, ?_⟩) hs).2
    have h8 := h2' _ (h3 _ _ h5 (h3 _ _ h7 hx))
    simpa only [U, pfst_opair, psnd_opair, ite_eq_right (hne _ _), ite_eq_left,
      ite_eq_right (succ_ne_empty (∅ : V)), ite_eq_left (And.intro (FinSeq_subset hXκ s h6)
        (hXκ x hx))] using h8
  refine ⟨X, hX, hF X hX, fun s hs => ?_⟩
  have h7 := h2' _ (h3 _ _ h4 (h6 s hs))
  simpa only [U, pfst_opair, psnd_opair, ite_eq_right (hne _ _), ite_eq_left,
    ite_eq_left (FinSeq_subset hXκ s hs)] using h7

end Pairing

/-! ### The relational form of complete Jónssonness -/

section Defs

variable {V : Type u} [L.Structure V] (M : V)

/-- In a transitive set `M`: the element `p` is the ordered pair `(x, y)`. -/
def RPair (p x y : V) : Prop := ∃ s, s ∈ M ∧ ∃ d, d ∈ M ∧ (∀ z, z ∈ M → (z ∈ p ↔ z = s ∨ z = d)) ∧
  (∀ z, z ∈ M → (z ∈ s ↔ z = x)) ∧ ∀ z, z ∈ M → (z ∈ d ↔ z = x ∨ z = y)

/-- In a transitive set `M`: the ordered pair `(x, y)` belongs to `r`. -/
def RMem (x y r : V) : Prop := ∃ p, p ∈ M ∧ (p ∈ r ∧ RPair M p x y)

/-- In `M`: the limit ordinal `κ` is a strongly inaccessible cardinal. -/
def RInacc (κ : V) : Prop :=
  ((∃ β, β ∈ M ∧ β ∈ κ) ∧ ∀ β, β ∈ M → β ∈ κ → ∃ γ, γ ∈ M ∧ (γ ∈ κ ∧ β ∈ γ)) ∧
  (∃ ξ, ξ ∈ M ∧ (ξ ∈ κ ∧ (∃ z, z ∈ M ∧ z ∈ ξ) ∧
    ∀ z, z ∈ M → z ∈ ξ → ∃ y, y ∈ M ∧ (y ∈ ξ ∧ z ∈ y))) ∧
  (∀ r, r ∈ M → ∀ α, α ∈ M → α ∈ κ →
    (∀ ξ, ξ ∈ M → ξ ∈ α → ∃ η, η ∈ M ∧ (η ∈ κ ∧ RMem M ξ η r)) →
      ∃ β, β ∈ M ∧ (β ∈ κ ∧ ∀ ξ, ξ ∈ M → ξ ∈ α → ∃ η, η ∈ M ∧ (η ∈ β ∧ RMem M ξ η r))) ∧
  ∀ α, α ∈ M → α ∈ κ → ∃ β, β ∈ M ∧ (β ∈ κ ∧ ∃ r, r ∈ M ∧
    ((∀ x, x ∈ M → (∀ z, z ∈ M → z ∈ x → z ∈ α) → ∃ ξ, ξ ∈ M ∧ (ξ ∈ β ∧ RMem M x ξ r)) ∧
      ∀ x, x ∈ M → ∀ y, y ∈ M → ∀ ξ, ξ ∈ M → RMem M x ξ r → RMem M y ξ r → x = y))

/-- In `M`: the set `v` is `V_κ`, and `w` is the set of the pairs `(β, x)` with `β < κ` and
`x ∈ V_β`. -/
def RRank (κ v w : V) : Prop :=
  (∀ β, β ∈ M → β ∈ κ → ∀ x, x ∈ M → (RMem M β x w ↔
    ∃ γ, γ ∈ M ∧ (γ ∈ β ∧ ∀ y, y ∈ M → y ∈ x → RMem M γ y w))) ∧
  ∀ x, x ∈ M → (x ∈ v ↔ ∃ β, β ∈ M ∧ (β ∈ κ ∧ RMem M β x w))

/-- In `M`: the set `X ⊆ v` is nonempty and closed under pairing and under the relation `u`, and
`X ∩ ⋃ a ∈ a`. -/
def RClosed (v a u X : V) : Prop :=
  (∀ x, x ∈ M → x ∈ X → x ∈ v) ∧ (∃ x, x ∈ M ∧ x ∈ X) ∧
  (∀ x, x ∈ M → x ∈ X → ∃ y, y ∈ M ∧ (y ∈ X ∧ RMem M x y u)) ∧
  (∀ x, x ∈ M → x ∈ X → ∀ y, y ∈ M → y ∈ X → ∃ p, p ∈ M ∧ (p ∈ X ∧ RPair M p x y)) ∧
  ∃ A, A ∈ M ∧ (A ∈ a ∧ ∀ z, z ∈ M → (z ∈ A ↔ z ∈ X ∧ ∃ B, B ∈ M ∧ (B ∈ a ∧ z ∈ B)))

/-- In `M`: the relation `u` is total on `v`. -/
def RTotal (v u : V) : Prop :=
  ∀ x, x ∈ M → x ∈ v → ∃ y, y ∈ M ∧ (y ∈ v ∧ RMem M x y u)

/-- In `M`: the cardinal `κ` is completely Jónsson. -/
def RJonsson (κ : V) : Prop :=
  RInacc M κ ∧ ∃ v, v ∈ M ∧ ∃ w, w ∈ M ∧ (RRank M κ v w ∧ ∀ a, a ∈ M → a ∈ v →
    ((∃ A, A ∈ M ∧ (A ∈ a ∧ ∃ z, z ∈ M ∧ z ∈ A)) ∧
      ∀ u, u ∈ M → RTotal M v u → ∃ X, X ∈ M ∧ RClosed M v a u X) →
    ∀ u, u ∈ M → RTotal M v u → ∃ X, X ∈ M ∧ (RClosed M v a u X ∧
      ∀ β, β ∈ M → β ∈ κ → ∃ η, η ∈ M ∧ (η ∈ κ ∧ β ∈ η ∧ η ∈ X)))

end Defs

theorem isRel_RJonsson : IsRel.{u} fun V _ M (c : Fin 1 → V) => RJonsson M (c 0) := by
  unfold RJonsson RInacc RRank RClosed RTotal RMem RPair
  prove_rel

/-! ### The meaning of the relational form in `V_θ` -/

section Meaning

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {M p x y r : V}

theorem rPair_iff (hM : IsTrans M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    RPair M p x y ↔ p = opair x y := by
  constructor
  · rintro ⟨s, hs, d, hd, h1, h2, h3⟩
    have h4 : s = upair x x := ext fun z => ⟨fun hz => by simpa using (h2 z (hM s hs z hz)).1 hz,
      fun hz => (h2 z (by simp at hz; exact hz ▸ hx)).2 (by simpa using hz)⟩
    have h5 : d = upair x y := ext fun z => ⟨fun hz => by simpa using (h3 z (hM d hd z hz)).1 hz,
      fun hz => (h3 z (by simp at hz; rcases hz with rfl | rfl <;> assumption)).2
        (by simpa using hz)⟩
    rw [opair, ← h4, ← h5]
    exact ext fun z => ⟨fun hz => by simpa using (h1 z (hM p hp z hz)).1 hz,
      fun hz => (h1 z (by simp at hz; rcases hz with rfl | rfl <;> assumption)).2
        (by simpa using hz)⟩
  · rintro rfl
    exact ⟨upair x x, hM _ hp _ (by simp [opair]), upair x y, hM _ hp _ (by simp [opair]),
      fun z _ => by simp [opair], fun z _ => by simp, fun z _ => by simp⟩

theorem rMem_iff (hM : IsTrans M) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    RMem M x y r ↔ opair x y ∈ r :=
  ⟨fun ⟨_, hp, h1, h2⟩ => (rPair_iff hM hp hx hy).1 h2 ▸ h1, fun h =>
    ⟨_, hM r hr _ h, h, (rPair_iff hM (hM r hr _ h) hx hy).2 rfl⟩⟩

variable {κ θ : V}

/-- The subsets of `V_κ` belong to `V_θ`, for `κ < θ`. -/
theorem mem_Vs_of_subset_Vs (hκθ : κ ∈ θ) (hx : x ⊆ Vs κ) : x ∈ Vs θ := mem_Vs'.2 ⟨κ, hκθ, hx⟩

end ZF

variable [IsZFC V] {κ θ : V}

theorem rInacc_iff (hθ : IsOrd θ) (hκ : IsOrd κ) (hκθ : κ ∈ θ) :
    RInacc (Vs θ) κ ↔ IsInacc κ := by
  have hM := isTrans_Vs hθ
  have hκM : κ ∈ Vs θ := mem_Vs_of_subset_Vs hκθ (ord_subset_Vs_self hκ)
  have hκM' : ∀ β, β ∈ κ → β ∈ Vs θ := fun β hβ => hM κ hκM β hβ
  have hlim : ∀ {ξ : V}, IsOrd ξ → (∃ z, z ∈ ξ) → (∀ z, z ∈ ξ → ∃ y, y ∈ ξ ∧ z ∈ y) → IsLim ξ :=
    fun {ξ} hξ h1 h2 => ⟨hξ, h1, fun z hz => by
      obtain ⟨y, hy, hzy⟩ := h2 z hz
      refine (hξ.mem hz).succ.mem_of_subset_of_mem hξ (fun t ht => ?_) hy
      rcases mem_succ.1 ht with ht | rfl
      exacts [(hξ.mem hy).trans ht hzy, hzy]⟩
  have hrel : ∀ {α β r : V}, IsLim κ → α ∈ κ → β ⊆ κ → r ⊆ prod (power α) β → r ∈ Vs θ :=
    fun {α β r} hl hα hβ hr => mem_Vs_of_subset_Vs hκθ fun q hq => by
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hr q hq)
      exact opair_mem_Vs hl (isTrans_mem_Vs hl (mem_power.1 hx) (ord_mem_Vs hl hα))
        (ord_mem_Vs hl (hβ y hy))
  constructor
  · rintro ⟨⟨⟨β₀, -, h0⟩, h1⟩, ⟨ξ, -, hξ, ⟨z, -, hz⟩, h2⟩, h3, h4⟩
    have hl : IsLim κ := hlim hκ ⟨β₀, h0⟩ fun β hβ =>
      let ⟨γ, _, h⟩ := h1 β (hκM' β hβ) hβ; ⟨γ, h⟩
    have hξM := fun z hz => hM ξ (hκM' ξ hξ) z hz
    have hlξ : IsLim ξ := hlim (hκ.mem hξ) ⟨z, hz⟩ fun z hz =>
      let ⟨y, _, h⟩ := h2 z (hξM z hz) hz; ⟨y, h⟩
    refine ⟨⟨hl, fun α hα f hf => ?_⟩,
      isOrd_omega.mem_of_subset_of_mem hκ (omega_subset_of_isLim hlξ) hξ, fun α hα => ?_⟩
    · have hαM := hκM' α hα
      have hfM : f ∈ Vs θ := hrel hl hα (Subset.refl κ) fun q hq => by
        obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf.1 q hq)
        exact opair_mem_prod.2 ⟨mem_power.2 ((hκ.mem hα).1 x hx), hy⟩
      obtain ⟨β, -, hβ, h5⟩ := h3 f hfM α hαM hα fun ξ hξ hξα =>
        ⟨_, hκM' _ (hf.app_mem hξα), hf.app_mem hξα,
          (rMem_iff hM hfM hξ (hκM' _ (hf.app_mem hξα))).2 ((hf.opair_mem_iff hξα).2 rfl)⟩
      refine ⟨β, hβ, fun ξ hξ => ?_⟩
      obtain ⟨η, hη, hηβ, h6⟩ := h5 ξ (hM α hαM ξ hξ) hξ
      exact (hf.opair_mem_iff hξ).1 ((rMem_iff hM hfM (hM α hαM ξ hξ) hη).1 h6) ▸ hηβ
    · have hαM := hκM' α hα
      obtain ⟨β, hβM, hβ, r, hr, h5, h6⟩ := h4 α hαM hα
      have hxM : ∀ x, x ∈ power α → x ∈ Vs θ := fun x hx => mem_Vs_of_subset_Vs hκθ
        (Subset.trans (mem_power.1 hx) (Subset.trans (hκ.1 α hα) (ord_subset_Vs_self hκ)))
      obtain ⟨F, -, hF⟩ := exists_fn (R := fun x ξ => ξ ∈ β ∧ opair x ξ ∈ r) (power α)
        fun x hx => by
          obtain ⟨ξ, hξ, h7, h8⟩ := h5 x (hxM x hx) fun z _ hz => mem_power.1 hx z hz
          exact ⟨ξ, h7, (rMem_iff hM hr (hxM x hx) hξ).1 h8⟩
      refine ⟨β, hβ, leC_of (F := app F) (fun x hx => (hF x hx).1) fun x y hx hy hxy => ?_⟩
      have h7 := hM β hβM _ (hF x hx).1
      exact h6 x (hxM x hx) y (hxM y hy) _ h7 ((rMem_iff hM hr (hxM x hx) h7).2 (hF x hx).2)
        ((rMem_iff hM hr (hxM y hy) h7).2 (hxy ▸ (hF y hy).2))
  · intro hI
    have hl := hI.1.1
    refine ⟨⟨⟨∅, hκM' _ (empty_mem_lim hl), empty_mem_lim hl⟩, fun β _ hβ =>
      ⟨succ β, hκM' _ (hl.2.2 β hβ), hl.2.2 β hβ, by simp⟩⟩, ⟨omega, hκM' _ hI.2.1, hI.2.1,
      ⟨∅, hκM' _ (empty_mem_lim hl), empty_mem_omega⟩, fun z _ hz => ⟨succ z,
        hκM' _ (hκ.trans (succ_mem_omega hz) hI.2.1), succ_mem_omega hz, by simp⟩⟩,
      fun r hr α hαM hα h1 => ?_, fun α hαM hα => ?_⟩
    · obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun ξ η => η ∈ κ ∧ opair ξ η ∈ r) α fun ξ hξ => by
        obtain ⟨η, hη, h2, h3⟩ := h1 ξ (hM α hαM ξ hξ) hξ
        exact ⟨η, h2, (rMem_iff hM hr (hM α hαM ξ hξ) hη).1 h3⟩
      obtain ⟨β, hβ, h2⟩ := hI.1.2 α hα F (hF.isFunc fun ξ hξ => (hF' ξ hξ).1)
      refine ⟨β, hκM' β hβ, hβ, fun ξ hξ hξα => ⟨app F ξ, hκM' _ (hF' ξ hξα).1, h2 ξ hξα, ?_⟩⟩
      exact (rMem_iff hM hr hξ (hκM' _ (hF' ξ hξα).1)).2 (hF' ξ hξα).2
    · obtain ⟨β, hβ, i, hi, hinj⟩ := hI.2.2 α hα
      have hiM : i ∈ Vs θ := hrel hl hα (hκ.1 β hβ) hi.1
      refine ⟨β, hκM' β hβ, hβ, i, hiM, fun x hx hxα => ?_, fun x hx y hy ξ hξ h1 h2 => ?_⟩
      · have hx' : x ∈ power α := mem_power.2 fun z hz => hxα z (hM x hx z hz) hz
        have h1 := hi.app_mem hx'
        have h2 := hκM' _ (hκ.trans h1 hβ)
        exact ⟨_, h2, h1, (rMem_iff hM hiM hx h2).2 ((hi.opair_mem_iff hx').2 rfl)⟩
      · rw [rMem_iff hM hiM hx hξ] at h1
        rw [rMem_iff hM hiM hy hξ] at h2
        have h3 := (opair_mem_prod.1 (hi.1 _ h1)).1
        have h4 := (opair_mem_prod.1 (hi.1 _ h2)).1
        exact hinj x y h3 h4 (((hi.opair_mem_iff h3).1 h1).symm.trans ((hi.opair_mem_iff h4).1 h2))

/-- The set `v` in `RRank` is `V_κ`. -/
theorem eq_Vs_of_rRank (hθ : IsOrd θ) (hκ : IsLim κ) (hκθ : κ ∈ θ) {v w : V} (hv : v ∈ Vs θ)
    (hw : w ∈ Vs θ) (h : RRank (Vs θ) κ v w) : v = Vs κ := by
  have hM := isTrans_Vs hθ
  have hκM' : ∀ β, β ∈ κ → β ∈ Vs θ := fun β hβ =>
    hM κ (mem_Vs_of_subset_Vs hκθ (ord_subset_Vs_self hκ.1)) β hβ
  have h1 : ∀ β, β ∈ κ → ∀ x, x ∈ Vs θ → (opair β x ∈ w ↔ x ∈ Vs β) := fun β hβ => by
    refine mem_induction (P := fun β => β ∈ κ → ∀ x, x ∈ Vs θ → (opair β x ∈ w ↔ x ∈ Vs β))
      (by prove_def) (fun β ih hβ x hx => ?_) β hβ
    rw [← rMem_iff hM hw (hκM' β hβ) hx, h.1 β (hκM' β hβ) hβ x hx, mem_Vs']
    refine exists_congr fun γ => ⟨fun ⟨h2, h3, h4⟩ => ⟨h3, fun y hy => ?_⟩, fun ⟨h3, h4⟩ =>
      ⟨hκM' γ (hκ.1.trans h3 hβ), h3, fun y hyM hy => ?_⟩⟩
    · have hyM := hM x hx y hy
      exact (ih γ h3 (hκ.1.trans h3 hβ) y hyM).1 ((rMem_iff hM hw h2 hyM).1 (h4 y hyM hy))
    · have h5 := hκ.1.trans h3 hβ
      exact (rMem_iff hM hw (hκM' γ h5) hyM).2 ((ih γ h3 h5 y hyM).2 (h4 y hy))
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have hxM := hM v hv x hx
    obtain ⟨β, hβM, hβ, h2⟩ := (h.2 x hxM).1 hx
    exact Vs_mono (hκ.1.mem hβ) hκ.1 (hκ.1.1 β hβ) x
      ((h1 β hβ x hxM).1 ((rMem_iff hM hw hβM hxM).1 h2))
  · have hxM := Vs_mono hκ.1 hθ (hθ.1 κ hκθ) x hx
    have h2 := hκ.2.2 _ ((mem_Vs hκ.1).1 hx)
    exact (h.2 x hxM).2 ⟨_, hκM' _ h2, h2, (rMem_iff hM hw (hκM' _ h2) hxM).2
      ((h1 _ h2 x hxM).2 (mem_Vs_succ_rk x))⟩

/-- The set `V_κ` satisfies `RRank`. -/
theorem exists_rRank (hθ : IsOrd θ) (hκ : IsLim κ) (hκθ : κ ∈ θ) :
    ∃ w, w ∈ Vs θ ∧ RRank (Vs θ) κ (Vs κ) w := by
  have hM := isTrans_Vs hθ
  have hκM' : ∀ β, β ∈ κ → β ∈ Vs θ := fun β hβ =>
    hM κ (mem_Vs_of_subset_Vs hκθ (ord_subset_Vs_self hκ.1)) β hβ
  let w : V := sep (Vs κ) fun p => ∃ β, β ∈ κ ∧ ∃ x, x ∈ Vs β ∧ p = opair β x
  have hw : w ∈ Vs θ := mem_Vs_of_subset_Vs hκθ fun p hp => ((mem_sep).1 hp).1
  have h1 : ∀ β, β ∈ κ → ∀ x, x ∈ Vs θ → (RMem (Vs θ) β x w ↔ x ∈ Vs β) := fun β hβ x hx => by
    rw [rMem_iff hM hw (hκM' β hβ) hx]
    refine ⟨fun h => ?_, fun h => (mem_sep).2 ⟨opair_mem_Vs hκ (ord_mem_Vs hκ hβ)
      (Vs_mono (hκ.1.mem hβ) hκ.1 (hκ.1.1 β hβ) x h), β, hβ, x, h, rfl⟩⟩
    obtain ⟨-, γ, -, y, hy, h2⟩ := (mem_sep).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact hy
  refine ⟨w, hw, fun β hβM hβ x hx => ?_, fun x hx => ⟨fun h => ?_, fun ⟨β, _, hβ, h⟩ => ?_⟩⟩
  · rw [h1 β hβ x hx, mem_Vs']
    refine exists_congr fun γ => ⟨fun ⟨h3, h4⟩ => ⟨hκM' γ (hκ.1.trans h3 hβ), h3,
      fun y hyM hy => (h1 γ (hκ.1.trans h3 hβ) y hyM).2 (h4 y hy)⟩, fun ⟨_, h3, h4⟩ =>
      ⟨h3, fun y hy => ?_⟩⟩
    have hyM := hM x hx y hy
    exact (h1 γ (hκ.1.trans h3 hβ) y hyM).1 (h4 y hyM hy)
  · have h2 := hκ.2.2 _ ((mem_Vs hκ.1).1 h)
    exact ⟨_, hκM' _ h2, h2, (h1 _ h2 x hx).2 (mem_Vs_succ_rk x)⟩
  · exact Vs_mono (hκ.1.mem hβ) hκ.1 (hκ.1.1 β hβ) x ((h1 β hβ x hx).1 h)

theorem rClosed_iff (hθ : IsOrd θ) (hκθ : κ ∈ θ) {a u X : V} (ha : a ∈ Vs κ) (hu : u ∈ Vs θ)
    (hX : X ∈ Vs θ) : RClosed (Vs θ) (Vs κ) a u X ↔ X ⊆ Vs κ ∧ (∃ x, x ∈ X) ∧
      (∀ x, x ∈ X → ∃ y, y ∈ X ∧ opair x y ∈ u) ∧ (∀ x y, x ∈ X → y ∈ X → opair x y ∈ X) ∧
      X ∩ sUnion a ∈ a := by
  have hM := isTrans_Vs hθ
  have hκM : Vs κ ⊆ Vs θ := Vs_mono (hθ.mem hκθ) hθ (hθ.1 κ hκθ)
  have hXM := hM X hX
  have haM := hM a (hκM a ha)
  constructor
  · rintro ⟨h1, ⟨x, -, hx⟩, h2, h3, A, hAM, hA, h4⟩
    refine ⟨fun x hx => h1 x (hXM x hx) hx, ⟨x, hx⟩, fun x hx => ?_, fun x y hx hy => ?_, ?_⟩
    · obtain ⟨y, hyM, hy, h5⟩ := h2 x (hXM x hx) hx
      exact ⟨y, hy, (rMem_iff hM hu (hXM x hx) hyM).1 h5⟩
    · obtain ⟨p, hpM, hp, h5⟩ := h3 x (hXM x hx) hx y (hXM y hy) hy
      exact (rPair_iff hM hpM (hXM x hx) (hXM y hy)).1 h5 ▸ hp
    · rwa [show X ∩ sUnion a = A from ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · obtain ⟨hz, h5⟩ := mem_inter.1 hz
        obtain ⟨B, hB, h5⟩ := mem_sUnion.1 h5
        exact (h4 z (hXM z hz)).2 ⟨hz, B, haM B hB, hB, h5⟩
      · obtain ⟨h5, B, -, hB, h6⟩ := (h4 z (hM A hAM z hz)).1 hz
        exact mem_inter.2 ⟨h5, mem_sUnion.2 ⟨B, hB, h6⟩⟩
  · rintro ⟨h1, ⟨x, hx⟩, h2, h3, h4⟩
    refine ⟨fun x _ hx => h1 x hx, ⟨x, hXM x hx, hx⟩, fun x hxM hx => ?_, fun x hxM hx y hyM hy =>
      ⟨_, hXM _ (h3 x y hx hy), h3 x y hx hy, (rPair_iff hM (hXM _ (h3 x y hx hy)) hxM hyM).2 rfl⟩,
      _, haM _ h4, h4, fun z hz => ⟨fun h5 => ?_, fun ⟨h5, B, _, hB, h6⟩ =>
        mem_inter.2 ⟨h5, mem_sUnion.2 ⟨B, hB, h6⟩⟩⟩⟩
    · obtain ⟨y, hy, h5⟩ := h2 x hx
      exact ⟨y, hXM y hy, hy, (rMem_iff hM hu hxM (hXM y hy)).2 h5⟩
    · obtain ⟨h5, h6⟩ := mem_inter.1 h5
      obtain ⟨B, hB, h6⟩ := mem_sUnion.1 h6
      exact ⟨h5, B, haM B hB, hB, h6⟩

/-- The clause of `RJonsson` on the closed sets `X` says that the set of the `X ⊆ V_κ` with
`X ∩ ⋃ a ∈ a` and the property `Q` is stationary. -/
theorem rStat_iff (hθ : IsOrd θ) (hκ : IsLim κ) (hκθ : κ ∈ θ) {a : V} (ha : a ∈ Vs κ)
    {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0)) :
    (∀ u, u ∈ Vs θ → RTotal (Vs θ) (Vs κ) u →
      ∃ X, X ∈ Vs θ ∧ RClosed (Vs θ) (Vs κ) a u X ∧ Q X) ↔
    IsStatIn (power (Vs κ)) (Vs κ) (sep (power (Vs κ)) fun X => X ∩ sUnion a ∈ a ∧ Q X) := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => hQ.comp₁ hf
  have hM := isTrans_Vs hθ
  have hκM : Vs κ ⊆ Vs θ := Vs_mono hκ.1 hθ (hθ.1 κ hκθ)
  constructor
  · intro h
    refine isStatIn_of_pairing hκ (fun X hX => ((mem_sep).1 hX).1) fun u hu => ?_
    have huM : u ∈ Vs θ := mem_Vs_of_subset_Vs hκθ fun p hp => by
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hu.1 p hp)
      exact opair_mem_Vs hκ hx hy
    obtain ⟨X, hX, h1, h2⟩ := h u huM fun x hxM hx => ⟨_, hκM _ (hu.app_mem hx), hu.app_mem hx,
      (rMem_iff hM huM hxM (hκM _ (hu.app_mem hx))).2 ((hu.opair_mem_iff hx).2 rfl)⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := (rClosed_iff hθ hκθ ha huM hX).1 h1
    refine ⟨X, (mem_sep).2 ⟨mem_power.2 h3, h7, h2⟩, h4, fun x hx => ?_, h6⟩
    obtain ⟨y, hy, h8⟩ := h5 x hx
    exact (hu.opair_mem_iff (h3 x hx)).1 h8 ▸ hy
  · intro h u hu h1
    obtain ⟨X, hX, h2, h3, h4⟩ := exists_mem_of_isStatIn hκ h (u := u) fun x hx => by
      obtain ⟨y, hyM, hy, h2⟩ := h1 x (hκM x hx) hx
      exact ⟨y, hy, (rMem_iff hM hu (hκM x hx) hyM).1 h2⟩
    obtain ⟨h5, h6, h7⟩ := (mem_sep).1 hX
    have hXM := mem_Vs_of_subset_Vs hκθ (mem_power.1 h5)
    exact ⟨X, hXM, (rClosed_iff hθ hκθ ha hu hXM).2 ⟨mem_power.1 h5, h2, h3, h4, h6⟩, h7⟩

/-- An element `a` of `V_κ` is stationary if and only if its lift to `V_κ` is stationary, by the
projection lemma. -/
theorem stat_iff_lift (hκ : IsLim κ) {a : V} (ha : a ∈ Vs κ) : Stat a ↔ (∃ z, z ∈ sUnion a) ∧
    IsStatIn (power (Vs κ)) (Vs κ) (sep (power (Vs κ)) fun X => X ∩ sUnion a ∈ a ∧ True) := by
  have hU : sUnion a ⊆ Vs κ := isTrans_Vs hκ.1 _ (sUnion_mem_Vs hκ ha)
  constructor
  · intro h
    refine ⟨nonempty_iff.1 (stat_iff.1 h).1, ?_⟩
    simpa only [and_true] using lemma1_3_2 hU h
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, -, h4⟩ := isStatIn_iff.1 (lemma1_3_1 (nonempty_iff.2 h1) hU h2)
    refine stat_iff.2 ⟨h3, fun f hf => ?_⟩
    obtain ⟨A, hA, -, hcl⟩ := h4 f hf
    obtain ⟨X, hX, rfl⟩ := (mem_repl).1 hA
    exact ⟨_, ((mem_sep).1 hX).2.1, hcl⟩

/-- For a regular cardinal `κ`, a subset of `κ` has size `κ` if and only if it is unbounded. -/
theorem leC_iff_unbounded {Z : V} (hκ : SmallCard κ) (hc : IsCard κ) (hZ : Z ⊆ κ) :
    κ ≼ᶜ Z ↔ ∀ β, β ∈ κ → ∃ η, η ∈ Z ∧ β ∈ η := by
  constructor
  · intro h β hβ
    by_contra hcon
    push Not at hcon
    have hs := (hc.isLim (omega_subset_of_isLim hκ.1.1)).2.2 β hβ
    refine hc.2 _ hs (h.trans (leC_of_subset fun η hη => ?_))
    have hO := hc.1.mem (hZ η hη)
    exact (hO.mem_succ_iff (hc.1.mem hβ)).2 (((hc.1.mem hβ).not_mem_iff hO).1 (hcon η hη))
  · intro h
    by_contra hcon
    obtain ⟨β, hβ, h1⟩ := hκ.bounded (hc.sizeLt_iff.2 hcon) (F := fun x => x) (by prove_def) hZ
    obtain ⟨η, hη, h2⟩ := h β hβ
    exact mem_irrefl _ ((hc.1.mem hβ).trans h2 (h1 η hη))

/-- **Remark 2.2** (`rem:2.2-local`), the meaning of the relational form. -/
theorem rJonsson_iff (hθ : IsOrd θ) (hκ : IsOrd κ) (hκθ : κ ∈ θ) :
    RJonsson (Vs θ) κ ↔ IsComplJonsson κ := by
  have hM := isTrans_Vs hθ
  have hκM : Vs κ ⊆ Vs θ := Vs_mono hκ hθ (hθ.1 κ hκθ)
  unfold RJonsson IsComplJonsson
  rw [rInacc_iff hθ hκ hκθ]
  refine and_congr_right fun hI => ?_
  have hl := hI.1.1
  have hκM' : ∀ β, β ∈ κ → β ∈ Vs θ := fun β hβ => hκM β (ord_subset_Vs_self hκ β hβ)
  -- the statement for one set `a`
  have key : ∀ a, a ∈ Vs κ → ((((∃ A, A ∈ Vs θ ∧ (A ∈ a ∧ ∃ z, z ∈ Vs θ ∧ z ∈ A)) ∧
      ∀ u, u ∈ Vs θ → RTotal (Vs θ) (Vs κ) u → ∃ X, X ∈ Vs θ ∧ RClosed (Vs θ) (Vs κ) a u X) →
    ∀ u, u ∈ Vs θ → RTotal (Vs θ) (Vs κ) u → ∃ X, X ∈ Vs θ ∧ (RClosed (Vs θ) (Vs κ) a u X ∧
      ∀ β, β ∈ Vs θ → β ∈ κ → ∃ η, η ∈ Vs θ ∧ (η ∈ κ ∧ β ∈ η ∧ η ∈ X))) ↔
      (Stat a → IsStatIn (power (Vs κ)) (Vs κ) (jonssonSet κ a))) := fun a ha => by
    refine imp_congr ?_ ?_
    · rw [stat_iff_lift hl ha, ← rStat_iff hθ hl hκθ ha (Q := fun _ => True) (.const _)]
      refine and_congr ⟨fun ⟨A, _, hA, z, _, hz⟩ => ⟨z, mem_sUnion.2 ⟨A, hA, hz⟩⟩,
        fun ⟨z, hz⟩ => ?_⟩ (by simp only [and_true])
      obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
      have hAM := hM a (hκM a ha) A hA
      exact ⟨A, hAM, hA, z, hM A hAM z hz, hz⟩
    · rw [jonssonSet, ← rStat_iff hθ hl hκθ ha (Q := fun X => κ ≼ᶜ X ∩ κ) (by prove_def)]
      refine forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun X => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [leC_iff_unbounded hI.smallCard hI.1.isCard fun z hz => (mem_inter.1 hz).2]
      refine ⟨fun h β hβ => ?_, fun h β _ hβ => ?_⟩
      · obtain ⟨η, -, h1, h2, h3⟩ := h β (hκM' β hβ) hβ
        exact ⟨η, mem_inter.2 ⟨h3, h1⟩, h2⟩
      · obtain ⟨η, h1, h2⟩ := h β hβ
        obtain ⟨h1, h3⟩ := mem_inter.1 h1
        exact ⟨η, hκM' η h3, h3, h2, h1⟩
  constructor
  · rintro ⟨v, hv, w, hw, h1, h2⟩ a ha
    obtain rfl := eq_Vs_of_rRank hθ hl hκθ hv hw h1
    obtain ⟨haκ, hst⟩ := mem_tow_none.1 ha
    exact (key a haκ).1 (h2 a (hκM a haκ) haκ) hst
  · intro h
    obtain ⟨w, hw, h1⟩ := exists_rRank hθ hl hκθ
    exact ⟨Vs κ, mem_Vs_of_subset_Vs hκθ (Subset.refl _), w, hw, h1, fun a _ ha =>
      (key a ha).2 fun hst => h a (mem_tow_none.2 ⟨ha, hst⟩)⟩

end Meaning

/-- **Remark 2.2** (`rem:2.2-local`). One formula `φ` says in every `V_θ` with `θ > κ` that the
ordinal `κ` is completely Jónsson. -/
theorem exists_jonssonFormula : ∃ φ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (θ κ : V), IsOrd θ → IsOrd κ → κ ∈ θ →
      (RIn (Vs θ) φ ![κ] ↔ IsComplJonsson κ) :=
  let ⟨φ, hφ⟩ := isRel_RJonsson.{u}
  ⟨φ, fun V _ _ θ κ hθ hκ hκθ => (hφ V (Vs θ) ![κ]).trans (rJonsson_iff hθ hκ hκθ)⟩

end Larson2012
