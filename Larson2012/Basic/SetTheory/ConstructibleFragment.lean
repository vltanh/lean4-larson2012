module

public import Mathlib.ModelTheory.Ultraproducts
public import SetModel.Determinacy.ElementaryHulls
public import SetModel.SetTheory.ConstructibleCodes
public import SetModel.Reflection.SymmetricLevel
public import SetModel.SetTheory.ReflectingExtension
public import Larson2012.Basic.SetTheory.SkolemFunctions
public import Larson2012.Clubs

/-!
# Transitive sets that satisfy a finite fragment of `V = L`

There is one sentence `lSent` of the language of set theory that holds in all models of ZF with
`V = L`, such that the hierarchy `L_ξ` is absolute for the transitive sets that satisfy it
(`exists_lSent`). It exists by the compactness theorem of first-order logic: the hierarchy is
absolute between a model of ZF and its transitive sets that satisfy ZF, and this needs only finitely
many axioms.

`IsLModel a` says that `a` is transitive and satisfies `lSent`.

* `IsLModel.exists_level`, `IsLModel.level_mem`: each element of an `IsLModel` `a` is in `L_ξ` for
  some ordinal `ξ ∈ a`, and `L_ξ ∈ a` for all ordinals `ξ ∈ a`.
* `IsLModel.iso`: this property is preserved by isomorphisms, also between sets of different models.
* `exists_isLModel`: if `V = L`, then every transitive set of size at most `κ` is contained in an
  `IsLModel` of size at most `κ`, for an infinite `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The fragment -/

/-- Łoś's theorem for formulas with finitely many variables, for an ultraproduct of structures. -/
theorem realize_ultraproduct {I : Type} (D : Ultrafilter I) {M : I → Type u}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {n : ℕ} (φ : L.BoundedFormula Empty n)
    (x : Fin n → ∀ i, M i) :
    φ.Realize (M := (D : Filter I).Product M) Empty.elim
      (fun k => @Quotient.mk' _ ((D : Filter I).productSetoid M) (x k)) ↔
      ∀ᶠ i in (D : Filter I), φ.Realize Empty.elim fun k => x k i := by
  have := Ultraproduct.boundedFormula_realize_cast (M := M) (u := D) φ (fun e : Empty => e.elim) x
  refine (iff_of_eq (congrArg (fun z => φ.Realize z _) (funext fun e => e.elim))).trans
    (this.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun k => ?_)))
  exact iff_of_eq (congrArg (fun z => φ.Realize z _) (funext fun e => e.elim))

theorem realize_sentence_iff {M : Type*} [L.Structure M] (φ : L.Sentence) :
    M ⊨ φ ↔ BoundedFormula.Realize φ Empty.elim (Fin.elim0 : Fin 0 → M) :=
  iff_of_eq (congrArg₂ (fun v w => BoundedFormula.Realize (M := M) φ v w) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The constructible hierarchy is absolute for the transitive set `a`, and `V = L` holds in `a`. -/
def LClosed {V : Type u} [L.Structure V] [IsZF V] (a : V) : Prop :=
  (∀ x, x ∈ a → ∃ ξ, ξ ∈ a ∧ IsOrd ξ ∧ x ∈ Lv ∅ ξ) ∧ ∀ ξ, ξ ∈ a → IsOrd ξ → Lv ∅ ξ ∈ a

theorem UP.lClosed : UP.{u} fun _ (c : Fin 1 → _) => LClosed (c 0) := by
  unfold LClosed; prove_up

/-- A transitive set that satisfies ZF and `V = L` is `LClosed`. -/
theorem lClosed_of_isZF {V : Type u} [L.Structure V] [IsZF V] {a : V} (ha : IsTrans a)
    [IsZF (setSub a)] (hL : ∀ x : setSub a, InL ∅ x) : LClosed a := by
  refine ⟨fun x hx => ?_, fun ξ hξ ho => ?_⟩
  · obtain ⟨ξ, ho, h1⟩ := hL ⟨x, hx⟩
    have h2 := (setEmb ha).mem_iff.2 h1
    rw [(setEmb ha).map_Lv, (setEmb ha).map_empty] at h2
    exact ⟨ξ, ξ.property, (setEmb ha).isOrd_iff.2 ho, h2⟩
  · have h1 := (setEmb ha).map_Lv ∅ ⟨ξ, hξ⟩
    rw [(setEmb ha).map_empty] at h1
    change ((Lv ∅ ⟨ξ, hξ⟩ : setSub a) : V) = Lv ∅ ξ at h1
    rw [← h1]
    exact (Lv ∅ (⟨ξ, hξ⟩ : setSub a)).property

/-- One sentence `σ` holds in all models of ZF with `V = L`, and the constructible hierarchy is
absolute for the transitive sets that satisfy `σ`. The proof is by compactness: otherwise some
ultraproduct of the counterexamples for the finite sets of sentences is a counterexample for the set
of all sentences that hold in all models of ZF with `V = L`, and this contradicts
`lClosed_of_isZF`. -/
theorem exists_lSent : ∃ σ : L.BoundedFormula Empty 0,
    (∀ (W : Type u) [L.Structure W] [IsZF W], (∀ x : W, InL ∅ x) → σ.Realize Empty.elim
      (Fin.elim0 : Fin 0 → W)) ∧
    ∀ (U : Type u) [L.Structure U] [IsZF U] (a : U), IsTrans a → RIn a σ Fin.elim0 →
      LClosed a := by
  classical
  by_contra hcon
  push Not at hcon
  let T : Set (L.BoundedFormula Empty 0) := {σ | ∀ (W : Type u) [L.Structure W] [IsZF W],
    (∀ x : W, InL ∅ x) → σ.Realize Empty.elim (Fin.elim0 : Fin 0 → W)}
  -- a counterexample for each finite set of sentences
  have h1 : ∀ s : Finset T, ∃ ρ, ρ ∈ T ∧ ∀ (U : Type u) [L.Structure U] (a : U),
      RIn a ρ Fin.elim0 → ∀ σ, σ ∈ s → RIn a σ.1 Fin.elim0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥ ⟹ ⊥, fun W _ _ _ => id, fun U _ a _ σ hσ => by simp at hσ⟩
    | insert σ s _ ih =>
      obtain ⟨ρ, hρ, h1⟩ := ih
      refine ⟨(σ.1 ⟹ (ρ ⟹ ⊥)) ⟹ ⊥, fun W _ _ hL h2 =>
        h2 (σ.2 W hL) (hρ W hL), fun U _ a h2 τ hτ => ?_⟩
      have h3 : RIn a σ.1 Fin.elim0 ∧ RIn a ρ Fin.elim0 := by
        by_contra h4
        exact h2 fun h5 h6 => h4 ⟨h5, h6⟩
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · exact h3.1
      · exact h1 U a h3.2 τ hτ
  have h2 : ∀ s : Finset T, ∃ (U : ZModel.{u}) (a : U), IsTrans a ∧
      (∀ σ, σ ∈ s → RIn a σ.1 Fin.elim0) ∧ ¬ LClosed a := fun s => by
    obtain ⟨ρ, hρ, h2⟩ := h1 s
    obtain ⟨U, _, _, a, h3, h4, h5⟩ := hcon ρ hρ
    exact ⟨⟨U⟩, a, h3, h2 U a h4, h5⟩
  choose U a htr hR hnot using h2
  -- the ultraproduct
  let D : Ultrafilter (Finset T) := Ultrafilter.of Filter.atTop
  let M : Finset T → Type u := fun s => U s
  have hne : ∀ s, Nonempty (M s) := fun s => ⟨a s⟩
  let P := (D : Filter (Finset T)).Product M
  let _ : L.Structure P := Ultraproduct.structure
  have hZ : P ⊨ ZF := by
    refine (Theory.model_iff _).2 fun φ hφ => ?_
    exact (Ultraproduct.sentence_realize (M := M) (u := D) φ).2
      (Filter.Eventually.of_forall fun s => (models_ZF (V := U s)).realize_of_mem φ hφ)
  have : IsZF P := inferInstance
  let b : P := @Quotient.mk' _ ((D : Filter (Finset T)).productSetoid M) a
  have key : ∀ {Q : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop}, UP.{u} Q →
      (Q ⟨P⟩ (fun _ => b) ↔ ∀ᶠ s in (D : Filter (Finset T)), Q (U s) fun _ => a s) := by
    rintro Q ⟨φ, hφ⟩
    refine (hφ ⟨P⟩ _).trans ((realize_ultraproduct D φ fun _ => a).trans
      (Filter.eventually_congr (Filter.Eventually.of_forall fun s => (hφ (U s) _).symm)))
  have hb : IsTrans b := (key (Q := fun _ c => IsTrans (c 0)) (by prove_up)).2
    (Filter.Eventually.of_forall htr)
  have hbT : ∀ σ, σ ∈ T → RIn b σ Fin.elim0 := fun σ hσ => by
    have h3 : UP.{u} fun _ (c : Fin 1 → _) => RIn (c 0) σ Fin.elim0 :=
      (UP.rIn σ (f := fun _ c => c 0) (v := fun i => i.elim0) (.var 0) fun i => i.elim0).congr
        fun A c => iff_of_eq (congrArg _ (Subsingleton.elim _ _))
    refine (key h3).2 ?_
    have h4 : ∀ᶠ s in (Filter.atTop : Filter (Finset T)), {(⟨σ, hσ⟩ : T)} ⊆ s :=
      Filter.eventually_ge_atTop _
    have h5 : ∀ᶠ s in (D : Filter (Finset T)), {(⟨σ, hσ⟩ : T)} ⊆ s := Ultrafilter.of_le _ h4
    exact h5.mono fun s hs => hR s ⟨σ, hσ⟩ (hs (Finset.mem_singleton_self _))
  have hbR : ∀ σ, σ ∈ T → σ.Realize Empty.elim (Fin.elim0 : Fin 0 → setSub b) := fun σ hσ =>
    (rIn_iff σ _).1 ((iff_of_eq (congrArg _ (Subsingleton.elim _ _))).1 (hbT σ hσ))
  have hbZ : setSub b ⊨ ZF := (Theory.model_iff _).2 fun φ hφ => by
    exact (realize_sentence_iff φ).2 (hbR φ fun W _ _ _ =>
      (realize_sentence_iff φ).1 ((models_ZF (V := W)).realize_of_mem φ hφ))
  have : IsZF (setSub b) := inferInstance
  have hbL : ∀ x : setSub b, InL ∅ x := by
    obtain ⟨φ, hφ⟩ : UP.{u} fun A (_ : Fin 0 → A) => ∀ x : A, InL ∅ x := by prove_up
    exact (hφ ⟨setSub b⟩ _).2 (hbR φ fun W _ _ hL => (hφ ⟨W⟩ _).1 hL)
  have h5 := (key UP.lClosed).1 (lClosed_of_isZF hb hbL)
  obtain ⟨s, hs⟩ := h5.exists
  exact hnot s hs

/-- A sentence that holds in all models of ZF with `V = L`, such that the constructible hierarchy is
absolute for the transitive sets that satisfy it. -/
noncomputable def lSent : L.BoundedFormula Empty 0 := exists_lSent.{u}.choose

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a : V}

theorem realize_lSent (hL : ∀ x : V, InL ∅ x) :
    lSent.{u}.Realize Empty.elim (Fin.elim0 : Fin 0 → V) := exists_lSent.{u}.choose_spec.1 V hL

/-- The set `a` is transitive and satisfies the sentence `lSent`. -/
def IsLModel (a : V) : Prop := IsTrans a ∧ RIn a lSent.{u} Fin.elim0

theorem UP.isLModel : UP.{u} fun _ (c : Fin 1 → _) => IsLModel (c 0) :=
  UP.and (by prove_up) ((UP.rIn lSent.{u} (f := fun _ c => c 0) (v := fun i => i.elim0) (.var 0)
    fun i => i.elim0).congr fun _ _ => iff_of_eq (congrArg _ (Subsingleton.elim _ _)))

@[defn] protected theorem DP.isLModel {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsLModel (f c) :=
  (UP.isLModel.dp ⟨V⟩).subst (t := fun _ => f) fun _ => hf

@[defnu] protected theorem UP.isLModel' {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => IsLModel (f A c) :=
  UP.subst UP.isLModel (t := fun _ => f) fun _ => hf

theorem IsLModel.lClosed (h : IsLModel a) : LClosed a :=
  exists_lSent.{u}.choose_spec.2 V a h.1 h.2

/-- Each element of an `IsLModel` `a` is in `L_ξ` for some ordinal `ξ ∈ a`. -/
theorem IsLModel.exists_level (h : IsLModel a) {x : V} (hx : x ∈ a) :
    ∃ ξ, ξ ∈ a ∧ IsOrd ξ ∧ x ∈ Lv ∅ ξ := h.lClosed.1 x hx

/-- An `IsLModel` `a` contains `L_ξ` for all ordinals `ξ ∈ a`. -/
theorem IsLModel.level_mem (h : IsLModel a) {ξ : V} (hξ : ξ ∈ a) (ho : IsOrd ξ) : Lv ∅ ξ ∈ a :=
  h.lClosed.2 ξ hξ ho

end ZF

/-- Truth in a set is preserved by an isomorphism of `(a, ∈)` and `(b, ∈)`, where `a` and `b` can be
sets of different models. -/
theorem rIn_iso {V W : Type*} [L.Structure V] [L.Structure W] {a : V} {b : W} {f : V → W}
    (h1 : ∀ x, x ∈ a → f x ∈ b) (h2 : ∀ y, y ∈ b → ∃ x, x ∈ a ∧ y = f x)
    (h3 : ∀ x y, x ∈ a → y ∈ a → (f x ∈ f y ↔ x ∈ y))
    (h4 : ∀ x y, x ∈ a → y ∈ a → f x = f y → x = y) {k : ℕ} (φ : L.BoundedFormula Empty k) :
    ∀ {c : Fin k → V}, (∀ i, c i ∈ a) → (RIn b φ (fun i => f (c i)) ↔ RIn a φ c) := by
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c hc
    obtain ⟨i, rfl⟩ := exists_eq_var s
    obtain ⟨j, rfl⟩ := exists_eq_var t
    exact ⟨fun h => h4 _ _ (hc i) (hc j) h, fun h => congrArg f h⟩
  | rel r ts =>
    cases r
    intro c hc
    obtain ⟨i, hi⟩ := exists_eq_var (ts 0)
    obtain ⟨j, hj⟩ := exists_eq_var (ts 1)
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) _ ∈ tv (ts 1) _
    rw [hi, hj]
    exact h3 _ _ (hc i) (hc j)
  | imp φ ψ ih₁ ih₂ => exact fun hc => imp_congr (ih₁ hc) (ih₂ hc)
  | @all k φ ih =>
    intro c hc
    have hs : ∀ x, (Fin.snoc (fun i => f (c i)) (f x) : Fin (k + 1) → W) =
        fun i => f ((Fin.snoc c x : Fin (k + 1) → V) i) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hc' : ∀ x, x ∈ a → ∀ i, (Fin.snoc c x : Fin (k + 1) → V) i ∈ a :=
      fun x hx => Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    constructor
    · intro h x hx
      have h5 := h _ (h1 x hx)
      rwa [hs, ih (hc' x hx)] at h5
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := h2 y hy
      rw [hs, ih (hc' x hx)]
      exact h x hx

/-- A transitive set that is isomorphic to an `IsLModel` of another model of ZF is an `IsLModel`. -/
theorem IsLModel.iso {V W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W] {a : V}
    {b : W} (ha : IsLModel a) (hb : IsTrans b) {f : V → W} (h1 : ∀ x, x ∈ a → f x ∈ b)
    (h2 : ∀ y, y ∈ b → ∃ x, x ∈ a ∧ y = f x)
    (h3 : ∀ x y, x ∈ a → y ∈ a → (f x ∈ f y ↔ x ∈ y)) : IsLModel b := by
  have h4 : ∀ x y, x ∈ a → y ∈ a → f x = f y → x = y := fun x y hx hy he => ext fun z =>
    ⟨fun hz => (h3 z y (ha.1 x hx z hz) hy).1 (he ▸ (h3 z x (ha.1 x hx z hz) hx).2 hz),
      fun hz => (h3 z x (ha.1 y hy z hz) hx).1 (he ▸ (h3 z y (ha.1 y hy z hz) hy).2 hz)⟩
  refine ⟨hb, ?_⟩
  have h5 := (rIn_iso h1 h2 h3 h4 lSent.{u} (c := Fin.elim0) fun i => i.elim0).2 ha.2
  exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).1 h5

/-! ### Models of the fragment -/

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {S T x κ : V}

/-- The sets that are closed under a suitable function are elementary subsets, by the criterion of
Tarski and Vaught. -/
theorem exists_closedSeq_TV (hT : T ≠ ∅) :
    ∃ f, IsFunc f (FinSeq T) T ∧ ∀ A, A ⊆ T → ClosedSeq f A → TV A T := by
  obtain ⟨F, hF, h1⟩ := exists_skolem hT (S := fun c => FinSeq T \ Sat T c) (by prove_def)
  obtain ⟨g, hg, h2⟩ := Larson2012.exists_closedSeq_all (F := app F) (by prove_def) hF
  refine ⟨g, hg, fun A hA hcl => ⟨hA, ⟨_, Larson2012.app_empty_mem hcl⟩,
    fun c hc s hs => ?_⟩⟩
  rintro ⟨y, hy, h3⟩
  obtain ⟨z, hz, h4⟩ := h1 A hA (h2 A hA hcl) c hc s hs
    ⟨y, hy, fun h4 => (mem_sdiff.1 h4).2 h3⟩
  refine ⟨z, hz, by_contra fun h5 => h4 (mem_sdiff.2 ⟨?_, h5⟩)⟩
  exact snoc_mem_FinSeq (FinSeq_subset hA s hs) (hA z hz)

/-- If `V = L`, then every set belongs to a transitive set `T` such that the collapses of the
subsets of `T` that are closed under a suitable function are transitive sets that satisfy `lSent`.
-/
theorem exists_closedSeq_isLModel (hL : ∀ x : V, InL ∅ x) (x : V) :
    ∃ T, IsTrans T ∧ x ∈ T ∧ ∃ f, IsFunc f (FinSeq T) T ∧
      ∀ A : V, A ⊆ T → ClosedSeq f A → TV A T ∧ IsLModel (clp A) := by
  obtain ⟨Θ, hΘ, h1, -, h2⟩ := exists_reflects (δ := omega) isReg_omega (isOrd_rk x)
    [⟨0, lSent.{u}⟩]
  have hx : x ∈ Vs Θ := (mem_Vs hΘ.1).2 h1
  obtain ⟨f, hf, h3⟩ := exists_closedSeq_TV (nonempty_iff.2 ⟨x, hx⟩)
  refine ⟨Vs Θ, isTrans_Vs hΘ.1, hx, f, hf, fun A hA hcl => ⟨h3 A hA hcl, isTrans_clp A, ?_⟩⟩
  have h4 := (h2 _ (List.mem_singleton_self _) Fin.elim0 fun i => i.elim0).2 (realize_lSent hL)
  have h5 := ((h3 A hA hcl).rIn (isTrans_Vs hΘ.1) lSent.{u} (c := Fin.elim0) fun i => i.elim0).2 h4
  exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).1 h5

/-- If `V = L`, then a transitive set of size at most `κ` is contained in an `IsLModel` of size at
most `κ`, for an infinite ordinal `κ`. -/
theorem exists_isLModel (hL : ∀ x : V, InL ∅ x) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hS : IsTrans S)
    (hSκ : S ≼ᶜ κ) : ∃ a, IsLModel a ∧ S ⊆ a ∧ a ≼ᶜ κ := by
  obtain ⟨T, hT, hST, f, hf, h1⟩ := exists_closedSeq_isLModel hL S
  obtain ⟨B, hSB, hBT, hcl, hB⟩ := exists_closedSeq hf (hT S hST) hκ hω hSκ
  refine ⟨clp B, (h1 B hBT hcl).2, fun z hz => ?_, (repl_leC B).trans hB⟩
  exact mem_clp.2 ⟨z, hSB z hz, (col_eq_self hS hSB fun w hw => hS z hz w hw).symm⟩

end ZFC

end SetModel
