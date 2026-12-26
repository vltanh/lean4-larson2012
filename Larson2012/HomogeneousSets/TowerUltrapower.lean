module

public import Larson2012.HomogeneousSets.Defs
public import Larson2012.External.Presat.Measurable

/-!
# The ultrapower of a tower of measures, and Łoś's theorem

Let `⟨μ_i : i < ω⟩` be a tower of measures on the powers of `Z`, and let `I` be a class of natural
numbers. The structure `TUlt h I` consists of the classes of the functions `f : Z^i → V` with
`i ∈ I`. For `I = {i}` this is `Ult(V, μ_i)`, and for the class of all natural numbers it is
`Ult(V, μ̄)`.

* `IsMeasTower.pull`, `IsMeasTower.pull_sep`: the measure `μ_i` is the projection of `μ_j` for
  `i ≤ j`.
* `TAE μ P f`: the property `P` of the values of finitely many functions holds almost everywhere.
* `tae_los`: Łoś's theorem.
* `tEmb`: the inclusion of `TUlt h I` in `TUlt h I'` for `I ⊆ I'` is elementary.
* `jEmb`: the elementary embedding of `V` in `TUlt h I`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {Z μ i j k σ A : V}

theorem funcs_rst (hσ : σ ∈ funcs j Z) (h : i ⊆ j) : rst σ i ∈ funcs i Z :=
  mem_funcs.2 ((mem_funcs.1 hσ).rst h)

/-- The only function on the empty set is the empty set. -/
theorem funcs_empty_eq (Z : V) : funcs ∅ Z = upair ∅ ∅ := ext fun f => by
  rw [mem_funcs, mem_upair, or_self]
  refine ⟨fun hf => eq_empty_iff.2 fun p hp => ?_, ?_⟩
  · obtain ⟨a, _, ha, -⟩ := mem_prod.1 (hf.1 p hp)
    exact notMem_empty a ha
  · rintro rfl
    exact ⟨fun p hp => (notMem_empty p hp).elim, fun a ha => (notMem_empty a ha).elim⟩

theorem omega_union_mem (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : i ∪ j ∈ (omega : V) :=
  isOrd_omega.union_mem hi hj

theorem left_subset_union (i j : V) : i ⊆ i ∪ j := fun _ hz => mem_union.2 (.inl hz)

theorem right_subset_union (i j : V) : j ⊆ i ∪ j := fun _ hz => mem_union.2 (.inr hz)

/-- The union of two natural numbers is one of them. -/
theorem omega_union_eq (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : i ∪ j = i ∨ i ∪ j = j := by
  rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj) with h | h
  · have h' := (isOrd_of_mem_omega hj).1 _ h
    exact .inr (Subset.antisymm (fun z hz => (mem_union.1 hz).elim (h' z) id)
      (right_subset_union i j))
  · exact .inl (Subset.antisymm (fun z hz => (mem_union.1 hz).elim id (h z))
      (left_subset_union i j))

namespace IsMeasTower

variable (h : IsMeasTower Z μ)

include h

theorem uf (hi : i ∈ (omega : V)) : IsComplUF (app μ i) omega (funcs i Z) := h.1 i hi

/-- The measure `μ_i` is the projection of `μ_j`, for `i ≤ j`. -/
theorem pull (hj : j ∈ (omega : V)) (hij : i ⊆ j) (hi : i ∈ (omega : V)) (hA : A ⊆ funcs i Z) :
    A ∈ app μ i ↔ sep (funcs j Z) (fun σ => rst σ i ∈ A) ∈ app μ j := by
  rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hj)).1 hij with h1 | rfl
  · exact h.2 i j hj h1 A hA
  · rw [show sep (funcs i Z) (fun σ => rst σ i ∈ A) = A from ext fun σ => by
      rw [mem_sep]
      constructor
      · rintro ⟨h1, h2⟩; rwa [(mem_funcs.1 h1).rst_self] at h2
      · intro h1; exact ⟨hA σ h1, by rwa [(mem_funcs.1 (hA σ h1)).rst_self]⟩]

theorem pull_sep {P : V → Prop} (hj : j ∈ (omega : V)) (hij : i ⊆ j) (hi : i ∈ (omega : V))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (funcs i Z) P ∈ app μ i ↔ sep (funcs j Z) (fun σ => P (rst σ i)) ∈ app μ j := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => hP.comp₁ hf
  rw [h.pull hj hij hi fun s hs => ((mem_sep hP).1 hs).1]
  refine iff_of_eq (congrArg (· ∈ app μ j) (ext fun σ => ?_))
  refine (mem_sep).trans (Iff.trans (and_congr_right fun hσ => ?_) (mem_sep).symm)
  exact (mem_sep hP).trans (and_iff_right (funcs_rst hσ hij))

end IsMeasTower

/-! ### Functions on the powers of `Z` -/

/-- The functions `f : Z^i → V` with `i ∈ I`, as pairs `(i, f)`. -/
def TFn (Z : V) (I : V → Prop) : Type u :=
  {p : V × V // I p.1 ∧ p.1 ∈ (omega : V) ∧ IsFn p.2 (funcs p.1 Z)}

variable {I I' : V → Prop}

/-- The index of a function. -/
def TFn.ix (f : TFn Z I) : V := f.val.1

/-- The value at `σ ∈ Z^k` of a function `f : Z^i → V` with `i ≤ k` is `f(σ ↾ i)`. -/
noncomputable def TFn.ev (f : TFn Z I) (σ : V) : V := app f.val.2 (rst σ f.ix)

theorem TFn.ix_mem (f : TFn Z I) : f.ix ∈ (omega : V) := f.property.2.1

theorem TFn.ev_def {n : ℕ} (f : TFn Z I) {g : (Fin n → V) → V} (hg : DT g) :
    DT fun c => f.ev (g c) := by unfold TFn.ev; prove_def

theorem TFn.ev_rst (f : TFn Z I) (h : f.ix ⊆ k) : f.ev (rst σ k) = f.ev σ := by
  rw [TFn.ev, rst_rst h]; rfl

/-- The property `P` of the values of finitely many functions holds almost everywhere. -/
def TAE (μ : V) {n : ℕ} (P : (Fin n → V) → Prop) (f : Fin n → TFn Z I) : Prop :=
  ∃ k, k ∈ (omega : V) ∧ (∀ m, (f m).ix ⊆ k) ∧
    sep (funcs k Z) (fun σ => P fun m => (f m).ev σ) ∈ app μ k

theorem dp_ev {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) (f : Fin n → TFn Z I) {m : ℕ}
    {g : (Fin m → V) → V} (hg : DT g) : DP fun d => P fun i => (f i).ev (g d) :=
  hP.subst (t := fun i d => (f i).ev (g d)) fun i => (f i).ev_def hg

/-- A natural number above the indices of finitely many functions, which belongs to `I`. -/
theorem exists_common_ix {n : ℕ} (hI : ∃ i, I i ∧ i ∈ (omega : V)) (f : Fin n → TFn Z I) :
    ∃ k, I k ∧ k ∈ (omega : V) ∧ ∀ m, (f m).ix ⊆ k := by
  induction n with
  | zero => obtain ⟨i, h1, h2⟩ := hI; exact ⟨i, h1, h2, fun m => m.elim0⟩
  | succ n ih =>
    obtain ⟨k, h1, h2, h3⟩ := ih fun m => f m.castSucc
    have h4 := left_subset_union k (f (Fin.last n)).ix
    refine ⟨k ∪ (f (Fin.last n)).ix, ?_, omega_union_mem h2 (f _).ix_mem,
      Fin.lastCases (right_subset_union _ _) fun m => Subset.trans (h3 m) h4⟩
    rcases omega_union_eq h2 (f (Fin.last n)).ix_mem with h5 | h5
    · rw [h5]; exact h1
    · rw [h5]; exact (f _).property.1

section Tower

variable (h : IsMeasTower Z μ)

include h

/-- The definition of `TAE` does not depend on the index. -/
theorem tae_iff {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) {f : Fin n → TFn Z I}
    (hk : k ∈ (omega : V)) (hf : ∀ m, (f m).ix ⊆ k) :
    TAE μ P f ↔ sep (funcs k Z) (fun σ => P fun m => (f m).ev σ) ∈ app μ k := by
  have key : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → (∀ m, (f m).ix ⊆ i) →
      (sep (funcs i Z) (fun σ => P fun m => (f m).ev σ) ∈ app μ i ↔
        sep (funcs j Z) (fun σ => P fun m => (f m).ev σ) ∈ app μ j) := fun i j hi hj hij hf => by
    rw [h.pull_sep hj hij hi (dp_ev hP f (.var 0))]
    simp only [fun m σ => (f m).ev_rst (σ := σ) (hf m)]
  refine ⟨fun ⟨l, hl, h1, h2⟩ => ?_, fun h1 => ⟨k, hk, hf, h1⟩⟩
  rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hl) with h3 | h3
  · exact (key k l hk hl ((isOrd_of_mem_omega hl).1 _ h3) hf).2 h2
  · exact (key l k hl hk h3 h1).1 h2

theorem tae_and {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : DP P) (hQ : DP Q) {f : Fin n → TFn Z I}
    (h1 : TAE μ P f) (h2 : TAE μ Q f) : TAE μ (fun v => P v ∧ Q v) f := by
  obtain ⟨k, hk, h3, h4⟩ := h1
  exact ⟨k, hk, h3, (h.uf hk).ae_and (Subset.refl _) h4 ((tae_iff h hQ hk h3).1 h2)
    (dp_ev hP f (.var 0)) (dp_ev hQ f (.var 0))⟩

theorem tae_mono {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : DP P) (hQ : DP Q) {f : Fin n → TFn Z I}
    (h1 : TAE μ P f) (h2 : ∀ v, P v → Q v) : TAE μ Q f := by
  obtain ⟨k, hk, h3, h4⟩ := h1
  exact ⟨k, hk, h3, (h.uf hk).ae_mono h4 (fun _ _ => h2 _) (dp_ev hP f (.var 0))
    (dp_ev hQ f (.var 0))⟩

theorem tae_or_not {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) (f : Fin n → TFn Z I) :
    TAE μ P f ∨ TAE μ (fun v => ¬ P v) f := by
  obtain ⟨k, -, hk, h1⟩ := exists_common_ix (I := fun _ => True) ⟨∅, trivial, empty_mem_omega⟩
    fun m => (⟨(f m).val, trivial, (f m).property.2⟩ : TFn Z fun _ => True)
  exact ((h.uf hk).ae_or_not _ (dp_ev hP f (.var 0))).imp (fun h2 => ⟨k, hk, h1, h2⟩)
    fun h2 => ⟨k, hk, h1, h2⟩

theorem not_tae_false {n : ℕ} {f : Fin n → TFn Z I} : ¬ TAE μ (fun _ => False) f := by
  rintro ⟨k, hk, -, h1⟩
  obtain ⟨-, -, h2⟩ := (h.uf hk).exists_of_ae h1 (DP.const False)
  exact h2

end Tower

/-- The property `P` of the values of two functions, at a common index. -/
theorem tae_pair (h : IsMeasTower Z μ) {P : V → V → Prop}
    (hP : DP fun v : Fin 2 → V => P (v 0) (v 1)) {f g : TFn Z I} (hk : k ∈ (omega : V))
    (hf : f.ix ⊆ k) (hg : g.ix ⊆ k) : TAE μ (fun v => P (v 0) (v 1)) ![f, g] ↔
      sep (funcs k Z) (fun σ => P (f.ev σ) (g.ev σ)) ∈ app μ k :=
  tae_iff h hP hk fun m => by fin_cases m; exacts [hf, hg]

/-! ### The ultrapower -/

/-- Equality almost everywhere. -/
def towSetoid (h : IsMeasTower Z μ) (I : V → Prop) : Setoid (TFn Z I) where
  r f g := TAE μ (fun v => v 0 = v 1) ![f, g]
  iseqv := by
    have hP : DP fun v : Fin 2 → V => v 0 = v 1 := by prove_def
    have hd : ∀ f g : TFn Z I, DP fun c : Fin 1 → V => f.ev (c 0) = g.ev (c 0) := fun f g =>
      DP.eq (f.ev_def (.var 0)) (g.ev_def (.var 0))
    refine ⟨fun f => ?_, fun {f g} h2 => ?_, fun {f g l} h2 h3 => ?_⟩
    · rw [tae_pair h (P := fun x y => x = y) hP f.ix_mem (Subset.refl _) (Subset.refl _)]
      exact (h.uf f.ix_mem).ae_of_forall (fun _ _ => rfl) (hd f f)
    · have hk := omega_union_mem f.ix_mem g.ix_mem
      have h4 := left_subset_union f.ix g.ix
      have h5 := right_subset_union f.ix g.ix
      rw [tae_pair h (P := fun x y => x = y) hP hk h4 h5] at h2
      rw [tae_pair h (P := fun x y => x = y) hP hk h5 h4]
      exact (h.uf hk).ae_mono h2 (fun _ _ h => h.symm) (hd f g) (hd g f)
    · have hk := omega_union_mem (omega_union_mem f.ix_mem g.ix_mem) l.ix_mem
      have h4 := left_subset_union (f.ix ∪ g.ix) l.ix
      have h5 := Subset.trans (left_subset_union f.ix g.ix) h4
      have h6 := Subset.trans (right_subset_union f.ix g.ix) h4
      have h7 := right_subset_union (f.ix ∪ g.ix) l.ix
      rw [tae_pair h (P := fun x y => x = y) hP hk h5 h6] at h2
      rw [tae_pair h (P := fun x y => x = y) hP hk h6 h7] at h3
      rw [tae_pair h (P := fun x y => x = y) hP hk h5 h7]
      exact (h.uf hk).ae_mono ((h.uf hk).ae_and (Subset.refl _) h2 h3 (hd f g) (hd g l))
        (fun _ _ h => h.1.trans h.2) ((hd f g).and (hd g l)) (hd f l)

/-- The ultrapower that consists of the classes of the functions `f : Z^i → V` with `i ∈ I`. -/
def TUlt (h : IsMeasTower Z μ) (I : V → Prop) : Type u := Quotient (towSetoid h I)

variable (h : IsMeasTower Z μ)

/-- The class of a function. -/
def tcls (I : V → Prop) (f : TFn Z I) : TUlt h I := Quotient.mk (towSetoid h I) f

theorem tcls_surjective : Function.Surjective (tcls h I) := Quotient.mk_surjective

theorem tcls_eq {f g : TFn Z I} :
    tcls h I f = tcls h I g ↔ TAE μ (fun v => v 0 = v 1) ![f, g] :=
  ⟨fun h1 => Quotient.exact h1, fun h1 => Quotient.sound h1⟩

/-- Membership almost everywhere respects equality almost everywhere. -/
theorem tae_mem_congr {f g f' g' : TFn Z I} (h1 : (towSetoid h I).r f f')
    (h2 : (towSetoid h I).r g g') (h3 : TAE μ (fun v => v 0 ∈ v 1) ![f, g]) :
    TAE μ (fun v => v 0 ∈ v 1) ![f', g'] := by
  have hP : DP fun v : Fin 2 → V => v 0 = v 1 := by prove_def
  have hQ : DP fun v : Fin 2 → V => v 0 ∈ v 1 := by prove_def
  have hd : ∀ f g : TFn Z I, DP fun c : Fin 1 → V => f.ev (c 0) = g.ev (c 0) := fun f g =>
    DP.eq (f.ev_def (.var 0)) (g.ev_def (.var 0))
  have hm : ∀ f g : TFn Z I, DP fun c : Fin 1 → V => f.ev (c 0) ∈ g.ev (c 0) := fun f g =>
    DP.mem (f.ev_def (.var 0)) (g.ev_def (.var 0))
  have hk := omega_union_mem (omega_union_mem f.ix_mem g.ix_mem)
    (omega_union_mem f'.ix_mem g'.ix_mem)
  have h4 := left_subset_union (f.ix ∪ g.ix) (f'.ix ∪ g'.ix)
  have h5 := right_subset_union (f.ix ∪ g.ix) (f'.ix ∪ g'.ix)
  have h6 := Subset.trans (left_subset_union f.ix g.ix) h4
  have h7 := Subset.trans (right_subset_union f.ix g.ix) h4
  have h8 := Subset.trans (left_subset_union f'.ix g'.ix) h5
  have h9 := Subset.trans (right_subset_union f'.ix g'.ix) h5
  have h1' := (tae_pair h (P := fun x y => x = y) hP hk h6 h8).1 h1
  have h2' := (tae_pair h (P := fun x y => x = y) hP hk h7 h9).1 h2
  rw [tae_pair h (P := fun x y => x ∈ y) hQ hk h6 h7] at h3
  rw [tae_pair h (P := fun x y => x ∈ y) hQ hk h8 h9]
  refine (h.uf hk).ae_mono ((h.uf hk).ae_and (Subset.refl _) ((h.uf hk).ae_and (Subset.refl _)
    h1' h2' (hd f f') (hd g g')) h3 ((hd f f').and (hd g g')) (hm f g)) (fun σ _ h => ?_)
    (((hd f f').and (hd g g')).and (hm f g)) (hm f' g')
  rw [← h.1.1, ← h.1.2]; exact h.2

/-- Membership in the ultrapower. -/
def memTUlt (I : V → Prop) : TUlt h I → TUlt h I → Prop :=
  Quotient.lift₂ (fun f g => TAE μ (fun v => v 0 ∈ v 1) ![f, g]) fun _ _ _ _ h1 h2 =>
    propext ⟨tae_mem_congr h h1 h2,
      tae_mem_congr h ((towSetoid h I).symm h1) ((towSetoid h I).symm h2)⟩

instance : L.Structure (TUlt h I) where
  funMap f := f.elim
  RelMap | .mem => fun w => memTUlt h I (w 0) (w 1)

theorem tcls_mem {f g : TFn Z I} :
    tcls h I f ∈ tcls h I g ↔ TAE μ (fun v => v 0 ∈ v 1) ![f, g] := Iff.rfl

include h in
/-- A property of two of the functions in a list. -/
theorem tae_two {n : ℕ} {P : V → V → Prop} (hP : DP fun v : Fin 2 → V => P (v 0) (v 1))
    (f : Fin n → TFn Z I) (i j : Fin n) :
    TAE μ (fun v => P (v 0) (v 1)) ![f i, f j] ↔ TAE μ (fun v => P (v i) (v j)) f := by
  obtain ⟨k, -, hk, h1⟩ := exists_common_ix ⟨_, (f i).property.1, (f i).ix_mem⟩ f
  exact (tae_pair h hP hk (h1 i) (h1 j)).trans
    (tae_iff h (DP.comp₂ hP (.var i) (.var j)) hk h1).symm

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ i j k σ A : V} {I I' : V → Prop}
  (h : IsMeasTower Z μ)

/-- **Łoś's theorem** for the ultrapower of a tower of measures. -/
theorem tae_los (hI : ∃ i, I i ∧ i ∈ (omega : V)) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (f : Fin n → TFn Z I) : φ.Realize Empty.elim (fun i => tcls h I (f i)) ↔
      TAE μ (fun v => φ.Realize Empty.elim v) f := by
  have hterm : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), ∃ i, t = Term.var (Sum.inr i) := by
    intro n t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact ⟨fun h => h.elim, fun h1 => not_tae_false h h1⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hterm t₁
    obtain ⟨j, rfl⟩ := hterm t₂
    exact (tcls_eq h).trans (tae_two h (P := fun x y => x = y) (by prove_def) f i j)
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := hterm (ts 0)
    obtain ⟨j, hj⟩ := hterm (ts 1)
    have h1 : ∀ {W : Type u} [L.Structure W] (w : Fin _ → W),
        (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔
          w i ∈ w j := by
      intro W _ w
      change Structure.RelMap (L := L) (M := W) Rel.mem _ ↔
        Structure.RelMap (L := L) (M := W) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    rw [h1]
    simp only [h1]
    exact (tcls_mem h).trans (tae_two h (P := fun x y => x ∈ y) (by prove_def) f i j)
  | imp φ ψ ih₁ ih₂ =>
    have h1 := DP.of_formula (V := V) φ
    have h2 := DP.of_formula (V := V) ψ
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ f) (ih₂ f))).trans ?_
    constructor
    · intro h3
      rcases tae_or_not h h1 f with h4 | h4
      · exact tae_mono h h2 (h1.imp h2) (h3 h4) fun v h _ => h
      · exact tae_mono h h1.not (h1.imp h2) h4 fun v h h' => (h h').elim
    · intro h3 h4
      exact tae_mono h ((h1.imp h2).and h1) h2 (tae_and h (h1.imp h2) h1 h3 h4) fun v h => h.1 h.2
  | @all n φ ih =>
    have hsnoc : ∀ g : TFn Z I, (Fin.snoc (fun i => tcls h I (f i)) (tcls h I g) :
        Fin (n + 1) → TUlt h I) = fun i => tcls h I ((Fin.snoc f g : Fin (n + 1) → TFn Z I) i) :=
        fun g => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsnoc' : ∀ (g : TFn Z I) (x : V),
        (fun i => ((Fin.snoc f g : Fin (n + 1) → TFn Z I) i).ev x) =
          Fin.snoc (fun i => (f i).ev x) (g.ev x) := fun g x => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have h1 := DP.of_formula (V := V) φ
    rw [BoundedFormula.realize_all, (tcls_surjective h).forall]
    simp only [hsnoc, ih]
    obtain ⟨k, hkI, hk, h2⟩ := exists_common_ix hI f
    rw [tae_iff h (DP.of_formula φ.all) hk h2]
    constructor
    · intro h3
      -- choose counterexamples
      have hd : DP fun d : Fin 2 → V =>
          ¬ φ.Realize Empty.elim (Fin.snoc (fun i => (f i).ev (d 0)) (d 1) : Fin (n + 1) → V) := by
        refine DP.not ((h1.subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
          (fun i d => (f i).ev (d 0)) fun d => d 1) ?_).congr fun d => iff_of_eq (congrArg _ ?_))
        · refine Fin.lastCases ?_ fun i => ?_
          · simpa using DT.var (V := V) (1 : Fin 2)
          · simpa using (f i).ev_def (DT.var (V := V) (0 : Fin 2))
        · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      refine ((h.uf hk).ae_or_not _ (dp_ev (DP.of_formula φ.all) f (.var 0))).resolve_right
        fun h4 => ?_
      obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x y => (∃ y, ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => (f i).ev x) y : Fin (n + 1) → V)) → ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => (f i).ev x) y : Fin (n + 1) → V)) (funcs k Z) (fun x _ => by
          by_cases h5 : ∃ y, ¬ φ.Realize Empty.elim
            (Fin.snoc (fun i => (f i).ev x) y : Fin (n + 1) → V)
          · obtain ⟨y, hy⟩ := h5; exact ⟨y, fun _ => hy⟩
          · exact ⟨∅, fun h6 => (h5 h6).elim⟩)
        (DP.imp (DP.ex (P := fun c y => ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => (f i).ev (c 0)) y : Fin (n + 1) → V))
          (DP.comp₂ (P := fun x y => ¬ φ.Realize Empty.elim
            (Fin.snoc (fun i => (f i).ev x) y : Fin (n + 1) → V)) hd
            (DT.init_var (V := V) (0 : Fin 2)) (.var _))) hd)
      let g' : TFn Z I := ⟨(k, g), hkI, hk, hg⟩
      have h5 : ∀ m, ((Fin.snoc f g' : Fin (n + 1) → TFn Z I) m).ix ⊆ k :=
        Fin.lastCases (by rw [Fin.snoc_last]; exact Subset.refl k) fun m => by simpa using h2 m
      have h6 := (tae_iff h h1 hk h5).1 (h3 g')
      obtain ⟨σ, hσ, h7, h8⟩ := (h.uf hk).exists_of_ae ((h.uf hk).ae_and (Subset.refl _) h4 h6
        (dp_ev (DP.of_formula φ.all) f (.var 0)).not (dp_ev h1 _ (.var 0)))
        ((dp_ev (DP.of_formula φ.all) f (.var 0)).not.and (dp_ev h1 _ (.var 0)))
      rw [BoundedFormula.realize_all] at h7
      push Not at h7
      have h9 := hg' σ hσ h7
      have h10 : g'.ev σ = app g σ := by
        change app g (rst σ k) = _; rw [(mem_funcs.1 hσ).rst_self]
      rw [hsnoc', h10] at h8
      exact h9 h8
    · intro h3 g
      obtain ⟨l, -, hl, h4⟩ := exists_common_ix hI (Fin.snoc f g : Fin (n + 1) → TFn Z I)
      refine ⟨l, hl, h4, ?_⟩
      have h5 := (tae_iff h (DP.of_formula φ.all) (f := f) hl
        fun m => by simpa using h4 m.castSucc).1 ⟨k, hk, h2, h3⟩
      refine (h.uf hl).ae_mono h5 (fun σ _ h6 => ?_) (dp_ev (DP.of_formula φ.all) f (.var 0))
        (dp_ev h1 _ (.var 0))
      rw [hsnoc']
      exact BoundedFormula.realize_all.1 h6 _

/-! ### The embeddings -/

/-- A function `f : Z^i → V` with `i ∈ I`, as a function with `i ∈ I'`, for `I ⊆ I'`. -/
def TFn.inc (hII : ∀ i, I i → I' i) (f : TFn Z I) : TFn Z I' :=
  ⟨f.val, hII _ f.property.1, f.property.2⟩

theorem tcls_inc (hII : ∀ i, I i → I' i) {f g : TFn Z I} (h1 : tcls h I f = tcls h I g) :
    tcls h I' (f.inc hII) = tcls h I' (g.inc hII) := by
  have hP : DP fun v : Fin 2 → V => v 0 = v 1 := by prove_def
  have hk := omega_union_mem f.ix_mem g.ix_mem
  have h2 := left_subset_union f.ix g.ix
  have h3 := right_subset_union f.ix g.ix
  rw [tcls_eq, tae_pair h (P := fun x y => x = y) hP hk h2 h3] at h1
  exact (tcls_eq h).2 ((tae_pair h (P := fun x y => x = y) (f := f.inc hII) (g := g.inc hII)
    hP hk h2 h3).2 h1)

/-- The inclusion of `TUlt h I` in `TUlt h I'`, for `I ⊆ I'`, is an elementary embedding. -/
noncomputable def tEmb (hI : ∃ i, I i ∧ i ∈ (omega : V)) (hII : ∀ i, I i → I' i) :
    TUlt h I ↪ₑ[L] TUlt h I' :=
  elemOf (fun u => tcls h I' ((tcls_surjective h u).choose.inc hII)) fun n φ x => by
    have h1 := tae_los h (hI.imp fun i h => ⟨hII i h.1, h.2⟩) φ
      fun i => ((tcls_surjective h (x i)).choose.inc hII)
    refine h1.trans ((tae_los h hI φ fun i => (tcls_surjective h (x i)).choose).symm.trans ?_)
    simp only [fun i => (tcls_surjective h (x i)).choose_spec]

theorem tEmb_tcls (hI : ∃ i, I i ∧ i ∈ (omega : V)) (hII : ∀ i, I i → I' i) (f : TFn Z I) :
    tEmb h hI hII (tcls h I f) = tcls h I' (f.inc hII) :=
  tcls_inc h hII (tcls_surjective h (tcls h I f)).choose_spec

/-- The constant function on `Z^i` with the value `x`. -/
noncomputable def tcst (hi : I i) (hi' : i ∈ (omega : V)) (x : V) : TFn Z I :=
  ⟨(i, lam (funcs i Z) fun _ => x), hi, hi', isFn_lam _⟩

theorem tcst_ev {hi : I i} {hi' : i ∈ (omega : V)} {x : V} (hij : i ⊆ j) (hσ : σ ∈ funcs j Z) :
    (tcst hi hi' x : TFn Z I).ev σ = x := app_lam (funcs_rst hσ hij)

/-- The elementary embedding of `V` in the ultrapower. -/
noncomputable def jEmb (hi : I i) (hi' : i ∈ (omega : V)) : V ↪ₑ[L] TUlt h I :=
  elemOf (fun x => tcls h I (tcst hi hi' x)) fun n φ x => by
    rw [tae_los h ⟨i, hi, hi'⟩, tae_iff h (DP.of_formula φ) hi' fun _ => Subset.refl _]
    have hd := dp_ev (DP.of_formula φ) (fun m => (tcst hi hi' (x m) : TFn Z I)) (.var (0 : Fin 1))
    have h1 : ∀ σ, σ ∈ funcs i Z → (fun m => (tcst hi hi' (x m) : TFn Z I).ev σ) = x :=
      fun σ hσ => funext fun m => tcst_ev (Subset.refl _) hσ
    constructor
    · intro h2
      obtain ⟨σ, hσ, h3⟩ := (h.uf hi').exists_of_ae h2 hd
      rwa [h1 σ hσ] at h3
    · exact fun h2 => (h.uf hi').ae_of_forall (fun σ hσ => by rwa [h1 σ hσ]) hd

theorem jEmb_apply (hi : I i) (hi' : i ∈ (omega : V)) (x : V) :
    jEmb h hi hi' x = tcls h I (tcst hi hi' x) := rfl

/-! ### Classes of functions with their index -/

open Classical in
/-- The class of the function `f : Z^i → V`, for `i ∈ I`. -/
noncomputable def tcl (hI : ∃ i, I i ∧ i ∈ (omega : V)) (i f : V) : TUlt h I :=
  if hf : I i ∧ i ∈ (omega : V) ∧ IsFn f (funcs i Z) then tcls h I ⟨(i, f), hf⟩
  else tcls h I (tcst hI.choose_spec.1 hI.choose_spec.2 ∅)

section tcl

variable {h} {f g : V} {hI : ∃ i, I i ∧ i ∈ (omega : V)}

theorem tcl_eq (hi : I i) (hi' : i ∈ (omega : V)) (hf : IsFn f (funcs i Z)) :
    tcl h hI i f = tcls h I ⟨(i, f), hi, hi', hf⟩ := by
  classical exact dite_eq_left ⟨hi, hi', hf⟩

theorem exists_tcl (hI : ∃ i, I i ∧ i ∈ (omega : V)) (u : TUlt h I) :
    ∃ i f, I i ∧ i ∈ (omega : V) ∧ IsFn f (funcs i Z) ∧ u = tcl h hI i f := by
  obtain ⟨⟨⟨i, f⟩, hi, hi', hf⟩, rfl⟩ := tcls_surjective h u
  exact ⟨i, f, hi, hi', hf, (tcl_eq hi hi' hf).symm⟩

/-- The relations of the ultrapower, at a common index. -/
theorem tcl_iff (hi : I i) (hi' : i ∈ (omega : V)) (hf : IsFn f (funcs i Z)) (hj : I j)
    (hj' : j ∈ (omega : V)) (hg : IsFn g (funcs j Z)) (hk : k ∈ (omega : V)) (hik : i ⊆ k)
    (hjk : j ⊆ k) :
    (tcl h hI i f ∈ tcl h hI j g ↔
      sep (funcs k Z) (fun σ => app f (rst σ i) ∈ app g (rst σ j)) ∈ app μ k) ∧
    (tcl h hI i f = tcl h hI j g ↔
      sep (funcs k Z) (fun σ => app f (rst σ i) = app g (rst σ j)) ∈ app μ k) := by
  rw [tcl_eq hi hi' hf, tcl_eq hj hj' hg]
  exact ⟨(tcls_mem h).trans (tae_pair h (P := fun x y => x ∈ y) (by prove_def) hk hik hjk),
    (tcls_eq h).trans (tae_pair h (P := fun x y => x = y) (by prove_def) hk hik hjk)⟩

theorem tEmb_tcl (hII : ∀ i, I i → I' i) {hI' : ∃ i, I' i ∧ i ∈ (omega : V)} (hi : I i)
    (hi' : i ∈ (omega : V)) (hf : IsFn f (funcs i Z)) :
    tEmb h hI hII (tcl h hI i f) = tcl h hI' i f := by
  rw [tcl_eq hi hi' hf, tcl_eq (hII i hi) hi' hf]
  exact tEmb_tcls h hI hII _

theorem jEmb_eq_tcl (hi : I i) (hi' : i ∈ (omega : V)) (x : V) :
    jEmb h hi hi' x = tcl h hI i (lam (funcs i Z) fun _ => x) :=
  (tcl_eq hi hi' (isFn_lam _)).symm

/-- A function on `Z^i` and the function that it induces on `Z^j` have the same class. -/
theorem tcl_lift (hi : I i) (hi' : i ∈ (omega : V)) (hf : IsFn f (funcs i Z)) (hj : I j)
    (hj' : j ∈ (omega : V)) (hij : i ⊆ j) :
    tcl h hI j (lam (funcs j Z) fun σ => app f (rst σ i)) = tcl h hI i f := by
  refine (tcl_iff hj hj' (isFn_lam _) hi hi' hf hj' (Subset.refl _) hij).2.2 ?_
  refine (h.uf hj').ae_of_forall fun σ hσ => ?_
  rw [(mem_funcs.1 hσ).rst_self, app_lam hσ]

end tcl

end ZFC

end Larson2012
