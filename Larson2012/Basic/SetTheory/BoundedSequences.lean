module

public import Larson2012.Basic.SetTheory.BoundedByHF

/-!
# Finite sequences in predicates with quantifiers over the hereditarily finite sets

The parameters of a predicate `HP G P` need not be elements of `V_ω`. Here some of them are
functions, such as finite sequences of real numbers, and their values are used only through
equations and memberships.

* `HP.compM`: substitution of functions with values in `V_ω` for some parameters, and of variables
  for the other ones.
* `HP.appEq`, `HP.domEq`, `HP.appMemHF`, `HP.memAppV`, `HP.appLt`, `HP.opairMemV`: the basic
  relations between functions that are parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n k l : ℕ} {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

/-- The first parameter is `V_ω`, the next `k` parameters are elements of `V_ω`, and the last `l`
parameters are arbitrary. -/
@[reducible] def CxM (k l : ℕ) : ∀ A : ZModel.{u}, (Fin (k + 1 + l) → A) → Prop := fun A c =>
  CxA k A fun i => c (i.castAdd l)

/-- **Substitution** of functions with values in `V_ω` and of variables. -/
theorem HP.compM [hG : IsCx G] {R : ∀ A : ZModel.{u}, (Fin k → A) → (Fin l → A) → Prop}
    (h : HP (CxM k l) fun A c => R A (fun i => c (i.succ.castAdd l)) fun j => c (j.natAdd (k + 1)))
    {f : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A} {g : Fin l → ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : ∀ i, HT G (f i)) (hg : ∀ j, Vr (g j)) :
    HP G fun A c => R A (fun i => f i A c) fun j => g j A c := by
  obtain ⟨i₀, hi₀⟩ := hG.1
  obtain ⟨Q, h1, h2⟩ := h
  choose S h3 h4 using fun i => (hf i).2
  choose e he using hg
  let v' : ∀ A : ZModel.{u}, (Fin n → A) → (Fin k → A) → Fin (k + 1 + l) → A := fun A c v =>
    Fin.append (Fin.cons (c i₀) v) fun j => c (e j)
  refine ⟨fun A c => ∃ v : Fin k → A, (∀ i, v i ∈ c i₀) ∧ (∀ i, S i A (Fin.snoc c (v i))) ∧
    Q A (v' A c v), .bexFin ⟨i₀, fun _ _ => rfl⟩ (.and (.allFin fun i => ?_) ?_), ?_⟩
  · refine (D0.rename (h3 i) (Fin.snoc (α := fun _ => Fin (n + k)) (Fin.castAdd k)
      (i.natAdd n))).congr fun A c => iff_of_eq (congrArg (S i A) (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  · refine (D0.rename h1 (Fin.append (Fin.cons (α := fun _ => Fin (n + k)) (i₀.castAdd k)
      (Fin.natAdd n)) fun j => (e j).castAdd k)).congr fun A c =>
        iff_of_eq (congrArg (Q A) (funext fun j => ?_))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [v']
    · simp [v']
  · intro A c hc
    have h5 : ∀ v : Fin k → A, (∀ i, v i ∈ Vs (omega : A)) →
        (R A v (fun j => g j A c) ↔ Q A (v' A c v)) := fun v hv => by
      have h6 := h2 A (v' A c v) ⟨by simpa [v'] using hi₀ A c hc, by simpa [v'] using hv⟩
      simpa [v', he] using h6
    have h6 : ∀ i x, x ∈ Vs (omega : A) → (x = f i A c ↔ S i A (Fin.snoc c x)) := fun i x hx => by
      have h7 := h4 i A (Fin.snoc c x) (cxH_snoc.2 ⟨hc, hx⟩)
      simpa using h7
    have h7 := fun i => (hf i).1 A c hc
    constructor
    · exact fun h8 => ⟨fun i => f i A c, fun i => by rw [hi₀ A c hc]; exact h7 i,
        fun i => (h6 i _ (h7 i)).1 rfl, (h5 _ h7).1 h8⟩
    · rintro ⟨v, h8, h9, h10⟩
      rw [hi₀ A c hc] at h8
      obtain rfl : v = fun i => f i A c := funext fun i => (h6 i _ (h8 i)).2 (h9 i)
      exact (h5 _ h7).2 h10

/-! ### Values of functions -/

section D0

variable {f g h k' : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-- `z ∈ f(g)` for all elements `z` of `h(k)`. -/
theorem D0.appSubset (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k') :
    D0 fun A c => app (h A c) (k' A c) ⊆ app (f A c) (g A c) := by
  refine (D0.ball (P := fun A c p => ∀ a, a ∈ p → ∀ y, y ∈ a → p = opair (k' A c) y →
    ∀ z, z ∈ y → z ∈ app (f A c) (g A c)) hh (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩
      (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ hk.init.init.init ⟨_, fun _ _ => rfl⟩)
        (.ball ⟨_, fun _ _ => rfl⟩ (.memApp hf.init.init.init.init hg.init.init.init.init
          ⟨_, fun _ _ => rfl⟩)))))).congr fun A c => ⟨fun h1 p hp a _ y _ h2 z hz =>
            h1 z (mem_app.2 ⟨y, h2 ▸ hp, hz⟩), fun h1 z hz => ?_⟩
  obtain ⟨y, hy, hz⟩ := mem_app.1 hz
  exact h1 _ hy (upair (k' A c) y) (by rw [opair]; simp) y (by simp) rfl z hz

/-- Two functions have the same value. -/
theorem D0.appEq (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k') :
    D0 fun A c => app (f A c) (g A c) = app (h A c) (k' A c) :=
  ((D0.appSubset hh hk hf hg).and (D0.appSubset hf hg hh hk)).congr fun _ _ =>
    ⟨fun h1 => ⟨h1 ▸ Subset.refl _, h1 ▸ Subset.refl _⟩, fun h1 => Subset.antisymm h1.1 h1.2⟩

/-- The variable `g` is the domain of `f`. -/
theorem D0.domEq (hf : Vr f) (hg : Vr g) : D0 fun A c => dom (f A c) = g A c := by
  refine (D0.and (.ball (P := fun A c i => ∃ p, p ∈ f A c ∧ ∃ a, a ∈ p ∧ ∃ y, y ∈ a ∧ p = opair i y)
    hg (.bex hf.init (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.isOpair
      ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))
    (.ball (P := fun A c p => ∀ a, a ∈ p → ∀ i, i ∈ a → ∀ b, b ∈ p → ∀ y, y ∈ b → p = opair i y →
      i ∈ g A c) hf (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩
        (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
          ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ hg.init.init.init.init.init)))))))).congr
            fun A c => ⟨fun h1 => ⟨fun i hi => ?_, fun p hp a _ i _ b _ y _ h2 => ?_⟩, fun h1 =>
              ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [← h1, mem_dom] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨_, hy, upair i y, by rw [opair]; simp, y, by simp, rfl⟩
  · rw [← h1, mem_dom]; exact ⟨y, h2 ▸ hp⟩
  · obtain ⟨y, hy⟩ := mem_dom.1 hi
    exact h1.2 _ hy (upair i y) (by rw [opair]; simp) i (by simp) (upair i y)
      (by rw [opair]; simp) y (by simp) rfl
  · obtain ⟨p, hp, -, -, y, -, rfl⟩ := h1.1 i hi
    exact mem_dom.2 ⟨y, hp⟩

end D0

namespace HP

variable [IsCx G] {q s w B a b y K : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem appEq (hq : Vr q) (ha : HT G a) (hs : Vr s) (hb : HT G b) :
    HP G fun A c => app (q A c) (a A c) = app (s A c) (b A c) :=
  HP.compM (k := 2) (l := 2) (R := fun _ x z => app (z 0) (x 0) = app (z 1) (x 1))
    (.of_d0 (.appEq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩))
    (f := ![a, b]) (g := ![q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem domEq (hq : Vr q) (hK : HT G K) : HP G fun A c => dom (q A c) = K A c :=
  HP.compM (k := 1) (l := 1) (R := fun _ x z => dom (z 0) = x 0)
    (.of_d0 (.domEq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (f := ![K]) (g := ![q]) (fun i => by fin_cases i; assumption)
    fun i => by fin_cases i; assumption

/-- The value of the function `q` at `a` is an element of `V_ω`. -/
theorem appMemHF (hq : Vr q) (ha : HT G a) :
    HP G fun A c => app (q A c) (a A c) ∈ Vs (omega : A) :=
  (HP.bex (P := fun A c x => x = app (q A c) (a A c)) (HP.compM (k := 2) (l := 1)
    (R := fun _ x z => x 0 = app (z 0) (x 1))
    (.of_d0 (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (f := ![fun A c => c (Fin.last n), fun A c => a A (Fin.init c)])
    (g := ![fun A c => q A (Fin.init c)]) (fun i => by
      fin_cases i; exacts [.last, ha.weaken]) fun i => by
        fin_cases i; exact hq.init)).congr fun A c _ => by simp

/-- The hereditarily finite set `w` is an element of the value of the function `q` at `a`. -/
theorem memAppV (hw : HT G w) (hq : Vr q) (ha : HT G a) :
    HP G fun A c => w A c ∈ app (q A c) (a A c) :=
  HP.compM (k := 2) (l := 1) (R := fun _ x z => x 0 ∈ app (z 0) (x 1))
    (.of_d0 (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (f := ![w, a]) (g := ![q]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i; assumption

/-- The value of `q` at `a` is hereditarily finite and an element of the value of `s` at `b`. -/
theorem appLt (hq : Vr q) (ha : HT G a) (hs : Vr s) (hb : HT G b) :
    HP G fun A c => app (q A c) (a A c) ∈ Vs (omega : A) ∧
      app (q A c) (a A c) ∈ app (s A c) (b A c) :=
  (HP.bex (P := fun A c x => x = app (q A c) (a A c) ∧ x ∈ app (s A c) (b A c)) (.and
    (HP.compM (k := 2) (l := 1) (R := fun _ x z => x 0 = app (z 0) (x 1))
      (.of_d0 (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
      (f := ![fun A c => c (Fin.last n), fun A c => a A (Fin.init c)])
      (g := ![fun A c => q A (Fin.init c)])
      (fun i => by fin_cases i; exacts [.last, ha.weaken])
      fun i => by fin_cases i; exact hq.init)
    (memAppV .last hs.init hb.weaken))).congr fun A c _ =>
      ⟨fun h => ⟨_, h.1, rfl, h.2⟩, by rintro ⟨_, h1, rfl, h2⟩; exact ⟨h1, h2⟩⟩

theorem opairMemV (hy : HT G y) (hq : Vr q) (hB : Vr B) :
    HP G fun A c => opair (y A c) (q A c) ∈ B A c :=
  HP.compM (k := 1) (l := 2) (R := fun _ x z => opair (x 0) (z 0) ∈ z 1)
    (.of_d0 (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (f := ![y]) (g := ![q, B]) (fun i => by fin_cases i; assumption)
    fun i => by fin_cases i <;> assumption

end HP

/-- Solves the goals `Vr f` and `HT G f` for the arguments of a relation. -/
macro "hp_args" : tactic => `(tactic| first | (exact ⟨_, fun _ _ => rfl⟩) | (prove_ht; done) | fail)

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine HP.opairMemV ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine HP.domEq ?_ ?_) <;> hp_args
    | (with_reducible refine HP.appLt ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine HP.appMemHF ?_ ?_) <;> hp_args
    | (with_reducible refine HP.memAppV ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine HP.appEq ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine HP.ballT ?_ ?_); focus (prove_ht; done)
    | (with_reducible refine HP.bexT ?_ ?_); focus (prove_ht; done)
    | (with_reducible refine HP.ballV ?_ ?_); focus (exact ⟨_, fun _ _ => rfl⟩)
    | (with_reducible refine HP.bexV ?_ ?_); focus (exact ⟨_, fun _ _ => rfl⟩)
    | fail)

end SetModel
