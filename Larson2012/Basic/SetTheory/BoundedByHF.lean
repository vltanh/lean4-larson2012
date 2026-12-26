module

public import Larson2012.Basic.SetTheory.CodeOperations
public import SetModel.HODWoodin.LevelFacts
public import SetModel.SetTheory.LevyLevels

/-!
# Predicates with quantifiers over the hereditarily finite sets

The set `V_ω` is closed under the usual operations on finite sets, and a formula in which all
quantifiers are bounded by `V_ω` is a `Δ₀` formula with the parameter `V_ω`. So the predicates that
are written with these operations and with such quantifiers are given by `Δ₀` formulas.

* `HP G P`: in all models of ZF, one `Δ₀` formula defines the predicate `P` for the sequences `c` of
  parameters with the property `G`. The property `G` says that one entry of `c` is `V_ω` (`IsCx`)
  and which entries belong to it.
* `HT G f`: the value of `f` belongs to `V_ω`, and the predicate `x = f(c)` is given in this way.
* `HP.comp`, `HT.comp`: substitution.
* The tactic `prove_hp` proves goals of both kinds.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n k : ℕ}

/-- The predicate `P` is given by one `Δ₀` formula in all models, for parameters with the property
`G`. -/
def HP (G P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop, D0 Q ∧ ∀ A c, G A c → (P A c ↔ Q A c)

/-- One of the parameters is `V_ω`. -/
class IsCx (G : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop where
  exists_eq : ∃ i, ∀ A c, G A c → c i = Vs omega

/-- The condition `G` on the parameters without the last one, which is an element of `V_ω`. -/
@[reducible] def CxH (G : ∀ A : ZModel.{u}, (Fin n → A) → Prop) :
    ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop := fun A c =>
  G A (Fin.init c) ∧ c (Fin.last n) ∈ Vs (omega : A)

/-- The condition `G` on the parameters without the last one, which is arbitrary. -/
@[reducible] def CxV (G : ∀ A : ZModel.{u}, (Fin n → A) → Prop) :
    ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop := fun A c => G A (Fin.init c)

/-- The only parameter is `V_ω`. -/
@[reducible] def CxB : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop := fun A c => c 0 = Vs (omega : A)

/-- The first parameter is `V_ω`, and the other ones are elements of `V_ω`. -/
@[reducible] def CxA (k : ℕ) : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop := fun A c =>
  c 0 = Vs (omega : A) ∧ ∀ i : Fin k, c i.succ ∈ Vs (omega : A)

variable {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

instance [h : IsCx G] : IsCx (CxH G) :=
  let ⟨i, hi⟩ := h.1; ⟨i.castSucc, fun A _ hc => hi A _ hc.1⟩

instance [h : IsCx G] : IsCx (CxV G) :=
  let ⟨i, hi⟩ := h.1; ⟨i.castSucc, fun A _ hc => hi A _ hc⟩

instance : IsCx CxB.{u} := ⟨0, fun _ _ h => h⟩

instance : IsCx (CxA.{u} k) := ⟨0, fun _ _ h => h.1⟩

/-- The value of the function belongs to `V_ω`, and its graph is given by one `Δ₀` formula in all
models, for parameters with the property `G`. -/
def HT (G : ∀ A : ZModel.{u}, (Fin n → A) → Prop) (f : ∀ A : ZModel.{u}, (Fin n → A) → A) : Prop :=
  (∀ A c, G A c → f A c ∈ Vs (omega : A)) ∧
    HP (CxH G) fun A c => c (Fin.last n) = f A (Fin.init c)

theorem cxH_snoc {A : ZModel.{u}} {c : Fin n → A} {x : A} :
    CxH G A (Fin.snoc c x) ↔ G A c ∧ x ∈ Vs (omega : A) := by simp [CxH]

theorem cxV_snoc {A : ZModel.{u}} {c : Fin n → A} {x : A} : CxV G A (Fin.snoc c x) ↔ G A c := by
  simp [CxV]

namespace HP

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem of_d0 (h : D0 P) : HP G P := ⟨P, h, fun _ _ _ => Iff.rfl⟩

theorem congr (h : HP G P) (h1 : ∀ A c, G A c → (Q A c ↔ P A c)) : HP G Q :=
  let ⟨P', h2, h3⟩ := h; ⟨P', h2, fun A c hc => (h1 A c hc).trans (h3 A c hc)⟩

/-- Renaming of the parameters. -/
theorem rename (h : HP G P) {G' : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (g : Fin n → Fin k)
    (hg : ∀ A c, G' A c → G A (c ∘ g)) : HP G' fun A c => P A (c ∘ g) :=
  let ⟨_, h2, h3⟩ := h; ⟨_, D0.rename h2 g, fun A c hc => h3 A _ (hg A c hc)⟩

theorem mono {G' : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : HP G P)
    (h' : ∀ A c, G' A c → G A c) : HP G' P := h.rename id h'

theorem imp (h : HP G P) (h' : HP G Q) : HP G fun A c => P A c → Q A c :=
  let ⟨_, h1, h2⟩ := h; let ⟨_, h3, h4⟩ := h'
  ⟨_, h1.imp h3, fun A c hc => imp_congr (h2 A c hc) (h4 A c hc)⟩

theorem and (h : HP G P) (h' : HP G Q) : HP G fun A c => P A c ∧ Q A c :=
  let ⟨_, h1, h2⟩ := h; let ⟨_, h3, h4⟩ := h'
  ⟨_, h1.and h3, fun A c hc => and_congr (h2 A c hc) (h4 A c hc)⟩

theorem or (h : HP G P) (h' : HP G Q) : HP G fun A c => P A c ∨ Q A c :=
  let ⟨_, h1, h2⟩ := h; let ⟨_, h3, h4⟩ := h'
  ⟨_, h1.or h3, fun A c hc => or_congr (h2 A c hc) (h4 A c hc)⟩

theorem iff (h : HP G P) (h' : HP G Q) : HP G fun A c => P A c ↔ Q A c :=
  let ⟨_, h1, h2⟩ := h; let ⟨_, h3, h4⟩ := h'
  ⟨_, h1.iff h3, fun A c hc => iff_congr (h2 A c hc) (h4 A c hc)⟩

theorem not (h : HP G P) : HP G fun A c => ¬ P A c :=
  let ⟨_, h1, h2⟩ := h; ⟨_, h1.not, fun A c hc => not_congr (h2 A c hc)⟩

theorem ball [hG : IsCx G] {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : HP (CxH G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∀ x : A, x ∈ Vs (omega : A) → P A c x := by
  obtain ⟨i, hi⟩ := hG.1
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun A c => ∀ x, x ∈ c i → Q A (Fin.snoc c x), .ball ⟨i, fun _ _ => rfl⟩ (by simpa), ?_⟩
  intro A c hc
  beta_reduce
  rw [hi A c hc]
  refine forall₂_congr fun x hx => ?_
  have h3 := h2 A (Fin.snoc c x) (cxH_snoc.2 ⟨hc, hx⟩)
  simpa using h3

theorem bex [IsCx G] {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : HP (CxH G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∃ x : A, x ∈ Vs (omega : A) ∧ P A c x :=
  (HP.ball (P := fun A c x => ¬ P A c x) h.not).not.congr fun _ _ _ => by simp

/-- Quantifiers over the elements of a variable. -/
theorem ballV {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : Vr f)
    (h : HP (CxV G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∀ x, x ∈ f A c → P A c x := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun A c => ∀ x, x ∈ f A c → Q A (Fin.snoc c x), .ball hf (by simpa), fun A c hc => ?_⟩
  refine forall₂_congr fun x _ => ?_
  have h3 := h2 A (Fin.snoc c x) (cxV_snoc.2 hc)
  simpa using h3

theorem bexV {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : Vr f)
    (h : HP (CxV G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∃ x, x ∈ f A c ∧ P A c x :=
  (HP.ballV (P := fun A c x => ¬ P A c x) hf h.not).not.congr fun _ _ _ => by simp

end HP

/-- An existential quantifier over the finite sequences of a fixed length. -/
theorem D0.bexFin {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) :
    ∀ {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → (Fin k → A) → Prop},
      D0 (fun A (c : Fin (n + k) → A) => P A (fun i => c (i.castAdd k)) fun i => c (i.natAdd n)) →
        D0 fun A c => ∃ v : Fin k → A, (∀ i, v i ∈ f A c) ∧ P A c v
  | 0, P, h => h.congr fun A c =>
      ⟨fun ⟨v, _, h1⟩ => by rwa [show (fun i : Fin 0 => c (i.natAdd n)) = v from
        funext fun i => i.elim0], fun h1 => ⟨_, fun i => i.elim0, h1⟩⟩
  | k + 1, P, h => by
    obtain ⟨i, hi⟩ := hf
    refine (D0.bexFin (P := fun A c v => ∃ x, x ∈ f A c ∧ P A c (Fin.snoc v x)) ⟨i, hi⟩
      (.bex (P := fun A c x => P A _ (Fin.snoc _ x)) ⟨i.castAdd k, fun A c => hi A _⟩
        (h.congr fun A c => ?_))).congr fun A c => ⟨fun ⟨v, h1, h2⟩ => ?_, fun ⟨v, h1, x, h2, h3⟩ =>
          ⟨Fin.snoc v x, Fin.lastCases (by simpa) fun i => by simpa using h1 i, h3⟩⟩
    · refine iff_of_eq (congrArg (P A _) (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.init]
    · exact ⟨fun i => v i.castSucc, fun i => h1 _, v (Fin.last k), h1 _, by
        rwa [show (Fin.snoc (fun i : Fin k => v i.castSucc) (v (Fin.last k)) :
          Fin (k + 1) → A) = v from Fin.snoc_init_self v]⟩

/-- **Substitution.** -/
theorem HP.comp [hG : IsCx G] {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop}
    (h : HP (CxA k) fun A c => P A (Fin.tail c)) {f : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : ∀ i, HT G (f i)) : HP G fun A c => P A fun i => f i A c := by
  obtain ⟨i₀, hi₀⟩ := hG.1
  obtain ⟨Q, h1, h2⟩ := h
  choose R h3 h4 using fun i => (hf i).2
  refine ⟨fun A c => ∃ v : Fin k → A, (∀ i, v i ∈ c i₀) ∧ (∀ i, R i A (Fin.snoc c (v i))) ∧
    Q A (Fin.cons (c i₀) v), .bexFin ⟨i₀, fun _ _ => rfl⟩ (.and (.allFin fun i => ?_) ?_), ?_⟩
  · refine (D0.rename (h3 i) (Fin.snoc (α := fun _ => Fin (n + k)) (Fin.castAdd k)
      (i.natAdd n))).congr fun A c => iff_of_eq (congrArg (R i A) (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  · refine (D0.rename h1 (Fin.cons (α := fun _ => Fin (n + k)) (i₀.castAdd k)
      (Fin.natAdd n))).congr fun A c => iff_of_eq (congrArg (Q A) (funext fun j => ?_))
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  · intro A c hc
    have h5 : ∀ v : Fin k → A, (∀ i, v i ∈ Vs (omega : A)) → (P A v ↔ Q A (Fin.cons (c i₀) v)) :=
      fun v hv => by
        have h6 := h2 A (Fin.cons (c i₀) v) ⟨by simpa using hi₀ A c hc, by simpa using hv⟩
        simpa using h6
    have h6 : ∀ i x, x ∈ Vs (omega : A) → (x = f i A c ↔ R i A (Fin.snoc c x)) := fun i x hx => by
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

namespace HT

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem var (hf : Vr f) (h : ∀ A c, G A c → f A c ∈ Vs (omega : A)) : HT G f :=
  ⟨h, .of_d0 (.eq ⟨_, fun _ _ => rfl⟩ hf.init)⟩

theorem weaken (hf : HT G f) : HT (CxH G) fun A c => f A (Fin.init c) := by
  refine ⟨fun A c hc => hf.1 A _ hc.1, (hf.2.rename (G' := CxH (CxH G)) (Fin.snoc
    (α := fun _ => Fin (n + 2)) (fun i => i.castSucc.castSucc) (Fin.last _)) ?_).congr ?_⟩
  all_goals
    intro A c hc
    have h1 : (c ∘ Fin.snoc (α := fun _ => Fin (n + 2)) (fun i : Fin n => i.castSucc.castSucc)
        (Fin.last _) : Fin (n + 1) → A) = Fin.snoc (Fin.init (Fin.init c)) (c (Fin.last _)) :=
      funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    rw [h1]
  · exact cxH_snoc.2 ⟨hc.1.1, hc.2⟩
  · simp

/-- A function with values in `V_ω` is given by its elements. -/
theorem of_mem [IsCx G] (h : ∀ A c, G A c → f A c ∈ Vs (omega : A))
    (h1 : HP (CxH G) fun A c => c (Fin.last n) ∈ f A (Fin.init c)) : HT G f := by
  refine ⟨h, (HP.ball (P := fun A c z => z ∈ c (Fin.last n) ↔ z ∈ f A (Fin.init c))
    (.iff (.of_d0 (.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last n).castSucc, fun _ _ => rfl⟩)) ?_)).congr
      fun A c hc => ⟨fun e z _ => by rw [e], fun e => ext fun z => ?_⟩⟩
  · refine (h1.rename (G' := CxH (CxH G)) (Fin.snoc (α := fun _ => Fin (n + 2))
      (fun i => i.castSucc.castSucc) (Fin.last _)) ?_).congr ?_
    all_goals
      intro A c hc
      have h1 : (c ∘ Fin.snoc (α := fun _ => Fin (n + 2)) (fun i : Fin n => i.castSucc.castSucc)
          (Fin.last _) : Fin (n + 1) → A) = Fin.snoc (Fin.init (Fin.init c)) (c (Fin.last _)) :=
        funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
      rw [h1]
    · exact cxH_snoc.2 ⟨hc.1.1, hc.2⟩
    · simp
  · have hT := isTrans_Vs (isOrd_omega (V := A))
    exact ⟨fun hz => (e z (hT _ hc.2 _ hz)).1 hz,
      fun hz => (e z (hT _ (h A _ hc.1) _ hz)).2 hz⟩

theorem comp [IsCx G] {g : ∀ A : ZModel.{u}, (Fin k → A) → A}
    (h : HT (CxA k) fun A c => g A (Fin.tail c)) {f : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : ∀ i, HT G (f i)) : HT G fun A c => g A fun i => f i A c := by
  refine ⟨fun A c hc => ?_, ?_⟩
  · have h1 := h.1 A (Fin.cons (Vs omega) fun i => f i A c) ⟨rfl, fun i => by
      simpa using (hf i).1 A c hc⟩
    simpa using h1
  · have h1 : HP (CxA (k + 1)) fun A c => (Fin.tail c) (Fin.last k) = g A (Fin.init (Fin.tail c)) :=
      (h.2.rename (G' := CxA (k + 1)) id fun A c hc => ⟨⟨hc.1, fun i => hc.2 i.castSucc⟩,
        hc.2 (Fin.last k)⟩).congr fun A c _ => Iff.rfl
    have h2 : ∀ i, HT (CxH G) ((Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A)
        (fun i A c => f i A (Fin.init c)) fun A c => c (Fin.last n)) i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]
        exact var ⟨_, fun _ _ => rfl⟩ fun _ _ h => h.2
      · rw [Fin.snoc_castSucc]
        exact (hf i).weaken
    refine (h1.comp (P := fun A v => v (Fin.last k) = g A (Fin.init v)) h2).congr fun A c _ => ?_
    have h3 : (Fin.init fun i => (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A)
        (fun i A c => f i A (Fin.init c)) (fun A c => c (Fin.last n)) : Fin (k + 1) → _) i A c) =
          fun i => f i A (Fin.init c) := funext fun i =>
      congrFun (congrFun (Fin.snoc_castSucc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A)
        (fun A c => c (Fin.last n)) (fun i A c => f i A (Fin.init c)) i) A) c
    beta_reduce
    rw [h3, Fin.snoc_last]

end HT

/-! ### Operations on hereditarily finite sets -/

section Ops

variable [IsCx G] {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

namespace HP

/-- Substitution of one function. -/
theorem subst {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : HT G f)
    (h : HP (CxH G) fun A c => P A (Fin.init c) (c (Fin.last n))) : HP G fun A c => P A c (f A c) :=
  (HP.bex (P := fun A c x => x = f A c ∧ P A c x) (hf.2.and h)).congr fun A c hc =>
    ⟨fun h1 => ⟨_, hf.1 A c hc, rfl, h1⟩, by rintro ⟨_, _, rfl, h1⟩; exact h1⟩

/-! Substitution in relations between elements of `V_ω`. -/

theorem comp₁ {f₁ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A → Prop} (h : HP
    (CxH CxB) fun A c => R A (c 1)) (h₁ : HT G f₁) : HP G fun A c => R A (f₁ A c) :=
  HP.comp (P := fun A v => R A (v 0)) (h.mono fun _ _ h => ⟨h.1, h.2 0⟩) (f := ![f₁]) fun i => by
    fin_cases i <;> [exact h₁]

theorem comp₂ {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A → A → Prop}
    (h : HP (CxH (CxH CxB)) fun A c => R A (c 1) (c 2)) (h₁ : HT G f₁) (h₂ : HT G f₂) : HP G fun A c
    => R A (f₁ A c) (f₂ A c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1)) (h.mono fun _ _ h => ⟨⟨h.1, h.2 0⟩, h.2 1⟩) (f :=
    ![f₁, f₂]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂]

theorem comp₃ {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A → A → A →
    Prop} (h : HP (CxH (CxH (CxH CxB))) fun A c => R A (c 1) (c 2) (c 3)) (h₁ : HT G f₁) (h₂ : HT G
    f₂) (h₃ : HT G f₃) : HP G fun A c => R A (f₁ A c) (f₂ A c) (f₃ A c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1) (v 2)) (h.mono fun _ _ h => ⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2
    2⟩) (f := ![f₁, f₂, f₃]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃]

theorem comp₄ {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A → A → A
    → A → Prop} (h : HP (CxH (CxH (CxH (CxH CxB)))) fun A c => R A (c 1) (c 2) (c 3) (c 4)) (h₁ : HT
    G f₁) (h₂ : HT G f₂) (h₃ : HT G f₃) (h₄ : HT G f₄) : HP G fun A c => R A (f₁ A c) (f₂ A c) (f₃ A
    c) (f₄ A c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1) (v 2) (v 3)) (h.mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2
    1⟩, h.2 2⟩, h.2 3⟩) (f := ![f₁, f₂, f₃, f₄]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃; exact h₄]

theorem comp₅ {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A → A
    → A → A → A → Prop} (h : HP (CxH (CxH (CxH (CxH (CxH CxB))))) fun A c => R A (c 1) (c 2) (c 3)
    (c 4) (c 5)) (h₁ : HT G f₁) (h₂ : HT G f₂) (h₃ : HT G f₃) (h₄ : HT G f₄) (h₅ : HT G f₅) : HP G
    fun A c => R A (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1) (v 2) (v 3) (v 4)) (h.mono fun _ _ h => ⟨⟨⟨⟨⟨h.1, h.2
    0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩, h.2 4⟩) (f := ![f₁, f₂, f₃, f₄, f₅]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃; exact h₄; exact h₅]

theorem comp₆ {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u}, A →
    A → A → A → A → A → Prop} (h : HP (CxH (CxH (CxH (CxH (CxH (CxH CxB)))))) fun A c => R A (c 1)
    (c 2) (c 3) (c 4) (c 5) (c 6)) (h₁ : HT G f₁) (h₂ : HT G f₂) (h₃ : HT G f₃) (h₄ : HT G f₄) (h₅ :
    HT G f₅) (h₆ : HT G f₆) : HP G fun A c => R A (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A
    c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (h.mono fun _ _ h =>
    ⟨⟨⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩, h.2 4⟩, h.2 5⟩) (f := ![f₁, f₂, f₃, f₄, f₅, f₆]) fun
    i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃; exact h₄; exact h₅; exact h₆]

theorem comp₇ {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} {R : ∀ A : ZModel.{u},
    A → A → A → A → A → A → A → Prop} (h : HP (CxH (CxH (CxH (CxH (CxH (CxH (CxH CxB))))))) fun A c
    => R A (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (h₁ : HT G f₁) (h₂ : HT G f₂) (h₃ : HT G f₃)
    (h₄ : HT G f₄) (h₅ : HT G f₅) (h₆ : HT G f₆) (h₇ : HT G f₇) : HP G fun A c => R A (f₁ A c) (f₂ A
    c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) :=
  HP.comp (P := fun A v => R A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (h.mono fun _ _ h =>
    ⟨⟨⟨⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩, h.2 4⟩, h.2 5⟩, h.2 6⟩) (f := ![f₁, f₂, f₃, f₄, f₅,
    f₆, f₇]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃; exact h₄; exact h₅; exact h₆; exact h₇]

theorem mem (hf : HT G f) (hg : HT G g) : HP G fun A c => f A c ∈ g A c :=
  comp₂ (R := fun _ x y => x ∈ y) (.of_d0 (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hf hg

theorem eq (hf : HT G f) (hg : HT G g) : HP G fun A c => f A c = g A c :=
  comp₂ (R := fun _ x y => x = y) (.of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hf hg

theorem memV (hf : HT G f) (hg : Vr g) : HP G fun A c => f A c ∈ g A c :=
  HP.subst (P := fun A c x => x ∈ g A c) hf (.of_d0 (.mem ⟨_, fun _ _ => rfl⟩ hg.init))

theorem mem_omega (hf : HT G f) : HP G fun A c => f A c ∈ (omega : A) :=
  (HP.subst (P := fun _ _ x => IsOrd x) hf (.of_d0 (.isOrd ⟨_, fun _ _ => rfl⟩))).congr
    fun A c hc => ⟨isOrd_of_mem_omega, fun h1 => by
      have h2 := (mem_Vs isOrd_omega).1 (hf.1 A c hc)
      rwa [rk_ord h1] at h2⟩

theorem isFunc (hf : HT G f) (hg : HT G g) (hh : HT G h) :
    HP G fun A c => IsFunc (f A c) (g A c) (h A c) :=
  comp₃ (R := fun _ x y z => IsFunc x y z)
    (.of_d0 (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hf hg hh

/-- Quantifiers over the elements of a term. -/
theorem ballT {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : HT G f)
    (h : HP (CxH G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∀ x, x ∈ f A c → P A c x :=
  (HP.ball (P := fun A c x => x ∈ f A c → P A c x) (.imp (.mem (.var ⟨_, fun _ _ => rfl⟩
    fun _ _ h => h.2) hf.weaken) h)).congr fun A c hc => ⟨fun h1 x _ => h1 x, fun h1 x hx =>
      h1 x (isTrans_Vs isOrd_omega _ (hf.1 A c hc) x hx) hx⟩

theorem bexT {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : HT G f)
    (h : HP (CxH G) fun A c => P A (Fin.init c) (c (Fin.last n))) :
    HP G fun A c => ∃ x, x ∈ f A c ∧ P A c x :=
  (HP.ballT (P := fun A c x => ¬ P A c x) hf h.not).not.congr fun _ _ _ => by simp

end HP

namespace HT

/-- The last variable. -/
theorem last {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} :
    HT (CxH G) fun _ c => c (Fin.last n) := .var ⟨_, fun _ _ => rfl⟩ fun _ _ h => h.2

theorem empty : HT G fun _ _ => ∅ :=
  .of_mem (fun _ _ _ => mem_Vs_omega_of_mem_omega empty_mem_omega)
    ((HP.of_d0 ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩).congr (P := fun _ _ => False) fun _ _ _ =>
      iff_of_false (notMem_empty _) id)

theorem upair (hf : HT G f) (hg : HT G g) : HT G fun A c => upair (f A c) (g A c) :=
  .of_mem (fun A c hc => upair_mem_Vs isLim_omega (hf.1 A c hc) (hg.1 A c hc))
    (((HP.eq last hf.weaken).or (.eq last hg.weaken)).congr fun _ _ _ => mem_upair)

theorem opair (hf : HT G f) (hg : HT G g) : HT G fun A c => opair (f A c) (g A c) :=
  .upair (.upair hf hf) (.upair hf hg)

theorem union (hf : HT G f) (hg : HT G g) : HT G fun A c => f A c ∪ g A c :=
  .of_mem (fun A c hc => union_mem_Vs isLim_omega (hf.1 A c hc) (hg.1 A c hc))
    (((HP.mem last hf.weaken).or (.mem last hg.weaken)).congr fun _ _ _ => mem_union)

theorem succ (hf : HT G f) : HT G fun A c => succ (f A c) :=
  .of_mem (fun A c hc => (by
    rw [show SetModel.succ (f A c) = f A c ∪ SetModel.upair (f A c) (f A c) from ext fun z => by
      rw [mem_succ, mem_union, mem_upair, or_self] ]
    exact union_mem_Vs isLim_omega (hf.1 A c hc) (upair_mem_Vs isLim_omega (hf.1 A c hc)
      (hf.1 A c hc))))
    (((HP.mem last hf.weaken).or (.eq last hf.weaken)).congr fun _ _ _ => mem_succ)

theorem num : ∀ j : ℕ, HT G fun _ _ => num j
  | 0 => .empty
  | j + 1 => .succ (num j)

theorem dom (hf : HT G f) : HT G fun A c => dom (f A c) := by
  have h1 : ∀ A c, G A c → SetModel.dom (f A c) ∈ Vs (omega : A) := fun A c hc =>
    isTrans_mem_Vs isLim_omega (fun z hz => by rw [SetModel.dom, mem_sep] at hz; exact hz.1)
      (sUnion_mem_Vs isLim_omega (sUnion_mem_Vs isLim_omega (hf.1 A c hc)))
  refine .of_mem h1 ((HP.bex (P := fun A c y => SetModel.opair (c (Fin.last n)) y ∈
    f A (Fin.init c)) (.mem (.opair last.weaken last) hf.weaken.weaken)).congr fun A c hc => ?_)
  rw [mem_dom]
  refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
  have hT := isTrans_Vs (isOrd_omega (V := A))
  exact hT _ (hT _ (hT _ (hf.1 A _ hc.1) _ hy) (SetModel.upair (c (Fin.last n)) y)
    (mem_upair.2 (.inr rfl))) y (mem_upair.2 (.inr rfl))

theorem app (hf : HT G f) (hg : HT G g) : HT G fun A c => app (f A c) (g A c) := by
  have hT : ∀ A : ZModel.{u}, IsTrans (Vs (omega : A)) := fun A => isTrans_Vs isOrd_omega
  have h1 : ∀ (A : ZModel.{u}) (c : Fin n → A), G A c → ∀ i y : A, SetModel.opair i y ∈ f A c →
      y ∈ Vs (omega : A) := fun A c hc i y hy => hT A _ (hT A _ (hT A _ (hf.1 A _ hc) _ hy)
    (SetModel.upair i y) (mem_upair.2 (.inr rfl))) y (mem_upair.2 (.inr rfl))
  refine .of_mem (fun A c hc => ?_) ((HP.bex (P := fun A c y => SetModel.opair (g A (Fin.init c)) y
    ∈ f A (Fin.init c) ∧ c (Fin.last n) ∈ y) (.and (.mem (.opair hg.weaken.weaken last)
      hf.weaken.weaken) (.mem last.weaken last))).congr fun A c hc => ?_)
  · refine isTrans_mem_Vs isLim_omega (fun z hz => ?_) (sUnion_mem_Vs isLim_omega (sUnion_mem_Vs
      isLim_omega (sUnion_mem_Vs isLim_omega (hf.1 A c hc))))
    obtain ⟨y, hy, hz⟩ := SetModel.mem_app.1 hz
    exact mem_sUnion.2 ⟨y, mem_sUnion.2 ⟨SetModel.upair (g A c) y, mem_sUnion.2 ⟨_, hy,
      mem_upair.2 (.inr rfl)⟩, mem_upair.2 (.inr rfl)⟩, hz⟩
  · rw [SetModel.mem_app]
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨y, h1 A _ hc.1 _ y hy, hy, hz⟩, fun ⟨y, _, hy, hz⟩ => ⟨y, hy, hz⟩⟩

theorem snoc (hf : HT G f) (hg : HT G g) : HT G fun A c => snoc (f A c) (g A c) :=
  .union hf (.upair (.opair (.dom hf) hg) (.opair (.dom hf) hg))

theorem sq : ∀ {k : ℕ} {f : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A}, (∀ i, HT G (f i)) →
    HT G fun A c => sq fun i => f i A c
  | 0, _, _ => .empty
  | _ + 1, _, h => .snoc (sq fun i => h i.castSucc) (h _)

theorem cImp (hf : HT G f) (hg : HT G g) : HT G fun A c => cImp (f A c) (g A c) :=
  .opair (num 2) (.opair hf hg)

theorem cAll (hf : HT G f) : HT G fun A c => cAll (f A c) := .opair (num 3) hf

theorem cNot (hf : HT G f) : HT G fun A c => cNot (f A c) := .cImp hf .empty

theorem cAnd (hf : HT G f) (hg : HT G g) : HT G fun A c => cAnd (f A c) (g A c) :=
  .cNot (.cImp hf (.cNot hg))

theorem cEx (hf : HT G f) : HT G fun A c => cEx (f A c) := .cNot (.cAll (.cNot hf))

theorem cIff (hf : HT G f) (hg : HT G g) : HT G fun A c => cIff (f A c) (g A c) :=
  .cAnd (.cImp hf hg) (.cImp hg hf)

theorem cEq (hf : HT G f) (hg : HT G g) : HT G fun A c => cEq (f A c) (g A c) :=
  .opair .empty (.opair hf hg)

theorem cMem (hf : HT G f) (hg : HT G g) : HT G fun A c => cMem (f A c) (g A c) :=
  .opair (num 1) (.opair hf hg)

/-- The code of a formula. -/
theorem code {m : ℕ} (φ : L.BoundedFormula Empty m) : HT G fun _ _ => code φ := by
  have ht : ∀ {m : ℕ} (t : L.Term (Empty ⊕ Fin m)), HT G fun _ _ => codeT t := fun t => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact num i
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact .empty
  | equal s t => exact .opair .empty (.opair (ht s) (ht t))
  | rel r ts => cases r; exact .opair (num 1) (.opair (ht _) (ht _))
  | imp φ ψ ih₁ ih₂ => exact .cImp ih₁ ih₂
  | all φ ih => exact .cAll ih

end HT

end Ops

/-! ### Tactics -/

/-- A step of `prove_ht`. -/
syntax "ht_step" : tactic

/-- Proves goals `HT G f`. -/
macro "prove_ht" : tactic => `(tactic| repeat' ht_step)

/-- A step of `prove_hp`. -/
syntax "hp_step" : tactic

/-- Proves goals `HP G P` for predicates with quantifiers over `V_ω`. -/
macro "prove_hp" : tactic => `(tactic| repeat' hp_step)

macro_rules
  | `(tactic| ht_step) => `(tactic| first
    | with_reducible exact HT.last
    | with_reducible exact HT.empty
    | with_reducible refine HT.cImp ?_ ?_
    | with_reducible refine HT.cAll ?_
    | with_reducible refine HT.cNot ?_
    | with_reducible refine HT.cAnd ?_ ?_
    | with_reducible refine HT.cEx ?_
    | with_reducible refine HT.cIff ?_ ?_
    | with_reducible refine HT.cEq ?_ ?_
    | with_reducible refine HT.cMem ?_ ?_
    | with_reducible refine HT.app ?_ ?_
    | with_reducible refine HT.dom ?_
    | with_reducible refine HT.snoc ?_ ?_
    | with_reducible refine HT.opair ?_ ?_
    | with_reducible refine HT.upair ?_ ?_
    | with_reducible refine HT.union ?_ ?_
    | with_reducible refine HT.succ ?_
    | with_reducible exact HT.num _
    | with_reducible exact HT.code _
    | exact .var ⟨_, fun _ _ => rfl⟩ (by
        intro A c h
        first
        | exact h.2
        | exact h.1.2
        | exact h.1.1.2
        | exact h.1.1.1.2
        | exact h.1.1.1.1.2
        | exact h.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        | exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | with_reducible refine HP.ball ?_
    | with_reducible refine HP.bex ?_
    | with_reducible refine HP.and ?_ ?_
    | with_reducible refine HP.or ?_ ?_
    | with_reducible refine HP.not ?_
    | with_reducible refine HP.iff ?_ ?_
    | (with_reducible refine HP.mem_omega ?_); (prove_ht; done)
    | (with_reducible refine HP.mem ?_ ?_) <;> (prove_ht; done)
    | (with_reducible refine HP.eq ?_ ?_) <;> (prove_ht; done)
    | (with_reducible refine HP.isFunc ?_ ?_ ?_) <;> (prove_ht; done)
    | (with_reducible refine HP.memV ?_ ?_); focus (prove_ht; done); exact ⟨_, fun _ _ => rfl⟩
    | (with_reducible refine HP.ballT ?_ ?_); focus (prove_ht; done)
    | (with_reducible refine HP.bexT ?_ ?_); focus (prove_ht; done)
    | with_reducible refine HP.imp ?_ ?_)

end SetModel
