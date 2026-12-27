module

public import SetModel.Forcing.Iteration
public import SetModel.SetTheory.Satisfaction

/-!
# Forcing equivalence, iterations and complete Boolean algebras

* `IsDenseEmb ℙ ℚ e`, `ForcEquiv ℙ ℚ`: dense embeddings, and forcing equivalence: both forcing
  notions have a dense embedding into a third one.
* `Comp ℙ p q`, `Atomless ℙ`: compatible conditions, and forcing notions without atoms.
* `iterF ℙ A R h`: the iteration `ℙ ∗ τ`, for names `A` and `R` of the set and the order of `τ`.
* `IsCBA B R`: `(B, R)` is a complete Boolean algebra. `cbaF B R h` is the forcing notion of its
  nonzero elements.
* `colSeq X`: the forcing notion `Col(ω, X)` of the finite sequences of elements of `X`.
* `prodF ℙ ℚ`: the product of two forcing notions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Compatibility and forcing equivalence -/

/-- `p` and `q` are compatible in `ℙ`. -/
def Comp (ℙ : ForcingNotion V) (p q : V) : Prop := ∃ r, Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q

/-- `e` is a dense embedding of `ℙ` in `ℚ`: it preserves the order and incompatibility, and its
range is dense. -/
structure IsDenseEmb (ℙ ℚ : ForcingNotion V) (e : V) : Prop where
  func : IsFunc e ℙ.P ℚ.P
  mono : ∀ p q, Le ℙ.P ℙ.R p q → Le ℚ.P ℚ.R (app e p) (app e q)
  comp : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → Comp ℚ (app e p) (app e q) → Comp ℙ p q
  dense : ∀ q, q ∈ ℚ.P → ∃ p, p ∈ ℙ.P ∧ Le ℚ.P ℚ.R (app e p) q

/-- `ℙ` and `ℚ` are **forcing equivalent**: both have a dense embedding into some forcing
notion. -/
def ForcEquiv (ℙ ℚ : ForcingNotion V) : Prop :=
  ∃ (𝔹 : ForcingNotion V) (e f : V), IsDenseEmb ℙ 𝔹 e ∧ IsDenseEmb ℚ 𝔹 f

/-- The forcing notion `ℙ` is atomless: below each condition there are two incompatible ones. -/
def Atomless (ℙ : ForcingNotion V) : Prop :=
  ∀ p, p ∈ ℙ.P → ∃ q r, Le ℙ.P ℙ.R q p ∧ Le ℙ.P ℙ.R r p ∧ ¬ Comp ℙ q r

/-- A relation given by a definable preorder on the set `P`. -/
theorem le_sep_iff {P p q : V} {Q : V → V → Prop}
    (hQ : DP fun c : Fin 1 → V => Q (pfst (c 0)) (psnd (c 0))) :
    Le P (sep (prod P P) fun w => Q (pfst w) (psnd w)) p q ↔ p ∈ P ∧ q ∈ P ∧ Q p q := by
  rw [Le, mem_sep hQ, opair_mem_prod, pfst_opair, psnd_opair]
  tauto

/-- The product of two forcing notions. -/
noncomputable def prodF (ℙ ℚ : ForcingNotion V) : ForcingNotion V where
  P := prod ℙ.P ℚ.P
  R := sep (prod (prod ℙ.P ℚ.P) (prod ℙ.P ℚ.P)) fun w =>
    Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧ Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w))
  isPoset := by
    have h : ∀ {p q}, Le (prod ℙ.P ℚ.P) _ p q ↔ _ := fun {p q} => le_sep_iff (V := V)
      (P := prod ℙ.P ℚ.P) (p := p) (q := q) (Q := fun p q =>
        Le ℙ.P ℙ.R (pfst p) (pfst q) ∧ Le ℚ.P ℚ.R (psnd p) (psnd q)) (by prove_def)
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨q, hq⟩ := ℚ.isPoset.1
    refine ⟨⟨_, opair_mem_prod.2 ⟨hp, hq⟩⟩, fun z hz => h.2 ⟨hz, hz, ?_⟩, fun x y z h1 h2 => ?_⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
      rw [pfst_opair, psnd_opair]
      exact ⟨ℙ.isPoset.refl ha, ℚ.isPoset.refl hb⟩
    · obtain ⟨hx, -, h3, h4⟩ := h.1 h1
      obtain ⟨-, hz, h5, h6⟩ := h.1 h2
      exact h.2 ⟨hx, hz, ℙ.isPoset.trans h3 h5, ℚ.isPoset.trans h4 h6⟩

/-- The order of the product. -/
theorem le_prodF {ℙ ℚ : ForcingNotion V} {p q p' q' : V} :
    Le (prodF ℙ ℚ).P (prodF ℙ ℚ).R (opair p q) (opair p' q') ↔
      Le ℙ.P ℙ.R p p' ∧ Le ℚ.P ℚ.R q q' := by
  refine (le_sep_iff (P := prod ℙ.P ℚ.P) (Q := fun p q =>
    Le ℙ.P ℙ.R (pfst p) (pfst q) ∧ Le ℚ.P ℚ.R (psnd p) (psnd q)) (by prove_def)).trans ?_
  simp only [pfst_opair, psnd_opair, opair_mem_prod]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩, h⟩⟩

/-- The forcing notion `Col(ω, X)`: the finite sequences of elements of `X`, ordered by reverse
inclusion. -/
noncomputable def colSeq (X : V) : ForcingNotion V where
  P := FinSeq X
  R := sep (prod (FinSeq X) (FinSeq X)) fun w => psnd w ⊆ pfst w
  isPoset := by
    have h : ∀ {p q}, Le (FinSeq X) _ p q ↔ _ := fun {p q} => le_sep_iff (V := V)
      (P := FinSeq X) (p := p) (q := q) (Q := fun p q => q ⊆ p) (by prove_def)
    refine ⟨⟨∅, empty_mem_FinSeq X⟩, fun p hp => h.2 ⟨hp, hp, Subset.refl p⟩, fun p q r h1 h2 => ?_⟩
    obtain ⟨hp, -, h3⟩ := h.1 h1
    obtain ⟨-, hr, h4⟩ := h.1 h2
    exact h.2 ⟨hp, hr, Subset.trans h4 h3⟩

/-! ### Iterations -/

section Iteration

variable [Countable V]

/-- The names that are possible elements of the name `A`. -/
noncomputable def nmSet (ℙ : ForcingNotion V) (A : V) : V :=
  sep (tc (upair A A) ∪ repl (psnd A) chk) fun c => ∃ s, NE ℙ.P A c s

omit [Countable V] in
theorem mem_nmSet {ℙ : ForcingNotion V} {A c : V} : c ∈ nmSet ℙ A ↔ ∃ s, NE ℙ.P A c s := by
  rw [nmSet, mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨mem_union.2 ?_, h⟩⟩
  obtain ⟨s, -, ⟨τ, rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩⟩ := h
  · have h1 : ∀ {x y z : V}, x ∈ y → y ∈ tc z → x ∈ tc z := fun h h' => isTrans_tc _ _ h' _ h
    have h2 : ∀ {x y z : V}, opair x y ∈ tc z → x ∈ tc z ∧ y ∈ tc z := fun {x y z} h => by
      have h3 : upair x y ∈ tc z := h1 (mem_upair.2 (.inr rfl)) h
      exact ⟨h1 (mem_upair.2 (.inl rfl)) h3, h1 (mem_upair.2 (.inr rfl)) h3⟩
    have h3 : nm τ ∈ tc (upair (nm τ) (nm τ)) := subset_tc _ _ (by simp)
    exact .inl (h2 (h1 h (h2 h3).2)).1
  · exact .inr ((mem_repl).2 ⟨y, by simpa [chk] using h, rfl⟩)

/-- The conditions `(p, s)` of the iteration `ℙ ∗ τ`: `p` forces that `s` belongs to `τ`. -/
noncomputable def iterP (ℙ : ForcingNotion V) (A : V) : V :=
  sep (prod ℙ.P (nmSet ℙ A)) fun z => Iteration.FP ℙ A (pfst z) (psnd z)

theorem mem_iterP {ℙ : ForcingNotion V} {A p s : V} :
    opair p s ∈ iterP ℙ A ↔ s ∈ nmSet ℙ A ∧ Iteration.FP ℙ A p s := by
  rw [iterP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩

theorem exists_of_mem_iterP {ℙ : ForcingNotion V} {A z : V} (hz : z ∈ iterP ℙ A) :
    ∃ p s, z = opair p s := by
  obtain ⟨p, s, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
  exact ⟨p, s, rfl⟩

/-- An element of the value of `A` has a name in `nmSet ℙ A`, and some condition of the filter
below a given one forces this name to belong to `A`. -/
theorem exists_mem_iterP {ℙ : ForcingNotion V} {A : V} (g : Generic ℙ) {x : g.Ext}
    (hx : x ∈ g.val A) {p : V} (hp : p ∈ g) :
    ∃ q s, opair q s ∈ iterP ℙ A ∧ q ∈ g ∧ Le ℙ.P ℙ.R q p ∧ x = g.val s := by
  obtain ⟨c, t, h1, -, rfl⟩ := g.mem_val.1 hx
  have h : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  obtain ⟨q₁, hq₁, h2⟩ := h.exists_forced g ![c, A] hx
  obtain ⟨q, hq, h3, h4⟩ := g.dir hp hq₁
  exact ⟨q, c, mem_iterP.2 ⟨mem_nmSet.2 ⟨t, h1⟩, h3.1, fun H hH => h2 H (H.up hH h4)⟩, hq, h3, rfl⟩

/-- The order of the iteration `ℙ ∗ τ`. -/
noncomputable def iterR (ℙ : ForcingNotion V) (A R : V) : V :=
  sep (prod (iterP ℙ A) (iterP ℙ A)) fun w => Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧
    Iteration.FR ℙ A R (pfst (pfst w)) (psnd (pfst w)) (psnd (psnd w))

theorem le_iterR {ℙ : ForcingNotion V} {A R p s q t : V} :
    Le (iterP ℙ A) (iterR ℙ A R) (opair p s) (opair q t) ↔
      opair p s ∈ iterP ℙ A ∧ opair q t ∈ iterP ℙ A ∧ Le ℙ.P ℙ.R p q ∧
        Iteration.FR ℙ A R p s t := by
  rw [Le, iterR, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  tauto

/-- The iteration `ℙ ∗ τ`, for the name `τ = (A, R)` of a forcing notion. -/
noncomputable def iterF (ℙ : ForcingNotion V) (A R : V)
    (h : ∀ H : Generic ℙ, IsPoset (H.val A) (H.val R)) : ForcingNotion V where
  P := iterP ℙ A
  R := iterR ℙ A R
  isPoset := by
    refine ⟨?_, fun z hz => ?_, fun x y z h1 h2 => ?_⟩
    · obtain ⟨p, hp⟩ := ℙ.isPoset.1
      obtain ⟨g, hg⟩ := exists_generic ℙ hp
      obtain ⟨x, hx⟩ := (h g).1
      obtain ⟨q, s, h1, -⟩ := exists_mem_iterP g hx hg
      exact ⟨_, h1⟩
    · obtain ⟨p, s, rfl⟩ := exists_of_mem_iterP hz
      obtain ⟨-, h1, h2⟩ := mem_iterP.1 hz
      exact le_iterR.2 ⟨hz, hz, ℙ.isPoset.refl h1, h1, fun H hH => (h H).refl (h2 H hH)⟩
    · obtain ⟨p, s, rfl⟩ := exists_of_mem_iterP h1.1
      obtain ⟨q, t, rfl⟩ := exists_of_mem_iterP h1.2.1
      obtain ⟨r, w, rfl⟩ := exists_of_mem_iterP h2.2.1
      obtain ⟨h3, -, h4, h5, h6⟩ := le_iterR.1 h1
      obtain ⟨-, h7, h8, -, h9⟩ := le_iterR.1 h2
      exact le_iterR.2 ⟨h3, h7, ℙ.isPoset.trans h4 h8, h5,
        fun H hH => (h H).trans (h6 H hH) (h9 H (H.up hH h4))⟩

end Iteration

/-! ### Complete Boolean algebras -/

/-- `s` is the least upper bound of `S` in `(B, R)`. -/
def IsLubIn (B R S s : V) : Prop :=
  s ∈ B ∧ (∀ x, x ∈ S → Le B R x s) ∧ ∀ u, u ∈ B → (∀ x, x ∈ S → Le B R x u) → Le B R s u

/-- The least upper bound of `S` in `(B, R)`, if it exists. -/
noncomputable def lubOf (B R S : V) : V := sUnion (sep B (IsLubIn B R S))

/-- `a` and `b` are disjoint elements of the Boolean algebra `(B, R)`: their only common lower bound
is `0`. -/
def DisjIn (B R a b : V) : Prop :=
  ∀ x, Le B R x a → Le B R x b → ∀ y, y ∈ B → Le B R x y

/-- `(B, R)` is a **complete Boolean algebra** with `0 ≠ 1`: a partial order in which every subset
has a least upper bound, and each element `b` has a complement `b'`, so that `a ≤ b'` if and only if
`a` is disjoint from `b`, and `a ≤ b` if and only if `a` is disjoint from `b'`. -/
structure IsCBA (B R : V) : Prop where
  poset : IsPoset B R
  antisymm : ∀ a b, Le B R a b → Le B R b a → a = b
  sup : ∀ S, S ⊆ B → ∃ s, IsLubIn B R S s
  compl : ∀ b, b ∈ B → ∃ b', b' ∈ B ∧
    ∀ a, a ∈ B → (Le B R a b' ↔ DisjIn B R a b) ∧ (Le B R a b ↔ DisjIn B R a b')
  nontrivial : ∃ a b, a ∈ B ∧ b ∈ B ∧ a ≠ b

/-- `a ∧ b`. -/
noncomputable def bmeet (B R a b : V) : V := lubOf B R (sep B fun x => Le B R x a ∧ Le B R x b)

/-- The complement of `b`. -/
noncomputable def bcompl (B R b : V) : V := lubOf B R (sep B fun x => DisjIn B R x b)

/-- The set of the nonzero elements of `(B, R)`. -/
noncomputable def cbaP (B R : V) : V := sep B fun b => ∃ c, c ∈ B ∧ ¬ Le B R b c

/-- The order of the nonzero elements. -/
noncomputable def cbaR (B R : V) : V := sep R fun w => pfst w ∈ cbaP B R ∧ psnd w ∈ cbaP B R

section

variable {B R a b : V}

theorem mem_cbaP : b ∈ cbaP B R ↔ b ∈ B ∧ ∃ c, c ∈ B ∧ ¬ Le B R b c := by rw [cbaP, mem_sep]

theorem le_cbaR : Le (cbaP B R) (cbaR B R) a b ↔ a ∈ cbaP B R ∧ b ∈ cbaP B R ∧ Le B R a b := by
  rw [Le, cbaR, mem_sep, pfst_opair, psnd_opair]
  refine ⟨fun h => ⟨h.1, h.2.1, (mem_cbaP.1 h.1).1, (mem_cbaP.1 h.2.1).1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.2.2, h.1, h.2.1⟩⟩

theorem IsCBA.isPoset_cba (h : IsCBA B R) : IsPoset (cbaP B R) (cbaR B R) := by
  refine ⟨?_, fun p hp => le_cbaR.2 ⟨hp, hp, h.poset.refl (mem_cbaP.1 hp).1⟩, fun p q r h1 h2 => ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := h.nontrivial
    by_cases h1 : Le B R a b
    · exact ⟨b, mem_cbaP.2 ⟨hb, a, ha, fun h2 => hab (h.antisymm a b h1 h2)⟩⟩
    · exact ⟨a, mem_cbaP.2 ⟨ha, b, hb, h1⟩⟩
  · obtain ⟨h3, -, h4⟩ := le_cbaR.1 h1
    obtain ⟨-, h5, h6⟩ := le_cbaR.1 h2
    exact le_cbaR.2 ⟨h3, h5, h.poset.trans h4 h6⟩

end

/-- The forcing notion of the nonzero elements of a complete Boolean algebra. -/
noncomputable def cbaF (B R : V) (h : IsCBA B R) : ForcingNotion V where
  P := cbaP B R
  R := cbaR B R
  isPoset := h.isPoset_cba

end Larson2012
